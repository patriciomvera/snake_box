import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s28980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 319523) (lf 8265123208911926280208) (lf 319523) (lf 319523)) (node (lf 12322920488879339946054) (lf 8855355989767643299894) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 129757338239064) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 927848735823216664) (lf 13624254603) (lf 13624254603)) (node (lf 3557187621) (lf 9150485864056349065240) (lf 3557187621) (lf 3557187621)) (node (lf 12691792317210438467608) (lf 7896134315027861192776) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980599003) (lf 8707754992490189996044) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 8389140533) (lf 9150449837458353291292) (lf 8389140533) (lf 8389140533)) (node (lf 140752589668572) (lf 1826824) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018097) (lf 13153894436) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946329101) (lf 1135039058432458864) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745223) (lf 9298167915131978907694) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 12819185706) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 7453376426261984362564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 6641611576436974796824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309215443) (lf 9298059835337991585850) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 1062942977795899400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 864780749122306076) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239992635415) (lf 8265123213309972791320) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 9150666034429723279432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 81370840072212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876933) (lf 918839882200670272) (lf 10268876933) (lf 10268876933)) (node (lf 1581121) (lf 9298077833243826683932) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1004418175020449804) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 720932) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 9297843639466133225488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174317131) (lf 7527136372163099492404) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 1004423675128807474) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 13288276038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 7896017195049270280216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960373522580) (lf 7600959383852160712768) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986896951) (lf 6980042760) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723143) (lf 963877534318641198) (lf 5301723143) (lf 5301723143)) (node (lf 16711688373) (lf 9150368772665060474908) (lf 16711688373) (lf 16711688373)) (node (lf 14832853197) (lf 9150666036628746534988) (lf 14832853197) (lf 14832853197)) (node (lf 909407) (lf 8707745989688981749780) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 9298275991627431346204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1004418175557320724) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 13153894438) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 7527082309176361648144) (lf 1826977) (lf 1826977)) (node (lf 8634058123378647646346) (lf 7600977391653600460852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211047) (lf 1004413780866187334) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 14764802140) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 1134996725959720976) (lf 13745036271623) (lf 13745036271623)) (node (lf 131954281660560) (lf 9297996766251510611992) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 8265105220901695832128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621024345) (lf 1062926485121433612) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10805715085) (lf 1116991674574110772) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 8855256896282189807644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 9298167939321234718810) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 311332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 1008923975214694486) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 7527136368864564609070) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 122606955348006) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 129753781469226) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 7527172381168909221904) (lf 4362346521) (lf 4362346521)) (node (lf 112713566560397) (lf 8855419039062914973748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171752) (lf 14764728412) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539291)))) (node (node (node (node (lf 548869) (lf 3178861) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 6420169582758764707864) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 7379562422871689527354) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 666609712007053320) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 1008895936929988632) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 8043699234030272217112) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978123) (lf 8043744296414825070664) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 120955675049996) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 963872585778118714) (lf 29139004497941) (lf 29139004497941)) (node (lf 434205) (lf 7896107269240841109532) (lf 434205) (lf 434205)) (node (lf 140752589668512) (lf 134155384815624) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248821441) (lf 1062957271447273508) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127537679366701088780) (lf 6420151563962208682000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 7084369478396991160372) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 1004423674591936554) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 111063828348996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 352293) (lf 7527055291976643887128) (lf 352293) (lf 352293)) (node (lf 8929206034056095482002) (lf 9298077849736501100602) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 107758045659144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16577388723) (lf 8855446045267516456984) (lf 16577388723) (lf 16577388723)) (node (lf 53332555816989) (lf 8265069198701746569292) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 1062930883167961108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147990677) (lf 981890282822516800) (lf 12147990677) (lf 12147990677)) (node (lf 1597507) (lf 8265105201110486532124) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 16375513124) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 7379400270195359711248) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 8265006135112823734324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091621) (lf 1004413780731969604) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195211) (lf 108858631192646) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 13221666949) (lf 13221666949)) (node (lf 16040452239) (lf 9297969744653746339864) (lf 16040452239) (lf 16040452239)) (node (lf 134155184144532) (lf 8855337980866691924032) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130791) (lf 666609713080860684) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 819754099167117364) (lf 13892722831) (lf 13892722831)) (node (lf 1581209) (lf 7379508363183486566428) (lf 1581209) (lf 1581209)) (node (lf 139103053766813) (lf 9150566958536455831630) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 8707773011286746021908) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 1135017070347386952) (lf 14429905047) (lf 14429905047)) (node (lf 15369576645) (lf 7600869301964008489006) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 720934) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 8264952072126085890064) (lf 1826971) (lf 1826971)) (node (lf 59928551710789) (lf 8855355988668131672116) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 14966931530) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 16375513192) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205138888510980100) (lf 783709902542848024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878437907) (lf 7896071238244798824472) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 9298140903429819285568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 6567806579146423091212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422724115) (lf 1135006070465912884) (lf 3422724115) (lf 3422724115)) (node (lf 4362559541) (lf 7600896313666168111132) (lf 4362559541) (lf 4362559541)) (node (lf 778319) (lf 9298276029010826690656) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 93464394285092) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 1117010368419266646) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 9298023799943902789678) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 122609103093798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 9002902918560800620594) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 8265042144118633463824) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629957) (lf 9150593965840568942644) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194349) (lf 1826920) (lf 16175194349) (lf 16175194349)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 7379400274593406222360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 81366276538376) (lf 2007157) (lf 2007157))) (node (node (lf 1140957195) (lf 1116999920173121560) (lf 1140957195) (lf 1140957195)) (node (lf 7852171285) (lf 9298077831044803428376) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357961242) (lf 9298122893429356281928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1062926485121859596) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931262867980292) (lf 1080966176089964602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 9150485866255372320796) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1004396184787566604) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 945864778902454308) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 7084234350616960499728) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490503876) (lf 7527109350565335220276) (lf 13490503876) (lf 13490503876)) (node (lf 9224444023324234301610) (lf 1004410480989077554) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 13154189380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 892971) (lf 8855220865286147522584) (lf 892971) (lf 892971)) (node (lf 16443400389) (lf 8265105217603160948794) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 1062958370958917640) (lf 16980549861) (lf 16980549861))) (node (node (lf 918820095354028164) (lf 1134996726765027356) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1581239) (lf 9298239960631389061144) (lf 1581239) (lf 1581239)) (node (lf 68725987057741) (lf 9298122895628379537484) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609204256988) (lf 7748434233061047418900) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3691192343) (lf 1135012670153392192) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 122605478920212) (lf 1925315) (lf 1925315)) (node (lf 3391763) (lf 129749620555812) (lf 3391763) (lf 3391763))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 7527172400960118521908) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007368016167116) (lf 1004418178778546244) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342667) (lf 120959835799626) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1543577607) (lf 878301992559493136) (lf 1543577607) (lf 1543577607)) (node (lf 1433745) (lf 7084387477402337886232) (lf 1433745) (lf 1433745)) (node (lf 48934106488855) (lf 7896125303430559924288) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 76968364376076) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 900827139937992756) (lf 13892706439) (lf 13892706439)) (node (lf 1116998272919437464) (lf 8043591149838238384156) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 139103322218701) (lf 9150566962934502342742) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056431) (lf 129752305074196) (lf 2056431) (lf 2056431))) (node (node (lf 48929945329673) (lf 1008918479804039244) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 9150395804158429397038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1564708) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1062970465587003430) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 7527091316375616405520) (lf 1564815) (lf 1564815)) (node (lf 59928551710733) (lf 8855364995867386429492) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 1062972121162809418) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 1062970465587003480) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 878301993096364056) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 9150449835259330035736) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882121) (lf 9150666030031676768320) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018101) (lf 7748398199865981878284) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 10134659219) (lf 10134659219)) (node (lf 483381) (lf 9297996768450533867548) (lf 483381) (lf 483381)) (node (lf 1827023) (lf 122605478772744) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 909824986230177828) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 8855355985369596788782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 122609640030246) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440943) (lf 129754318340146) (lf 3440943) (lf 3440943))) (node (node (lf 15100813469) (lf 7600977371862391160848) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472097464516) (lf 9298276004821570879540) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 16375513183) (lf 7852679251) (lf 7852679251)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 8264843990133075312664) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 8043681238323460374586) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 294920) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5167620109) (lf 810737553593761820) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 9298086838244058185752) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 9298140907827865796680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389501021) (lf 891794094777729044) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537312403) (lf 900825489529700416) (lf 10537312403) (lf 10537312403)) (node (lf 1581247) (lf 8043699236229295472668) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 1004413776973873164) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 111056580591652) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 8043465042451602014224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1646790) (lf 8855274923874838855732) (lf 1646790) (lf 1646790)) (node (lf 68727060930637) (lf 14966734898) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 107759119564868) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 7315169293) (lf 7084360455804573614104) (lf 7315169293) (lf 7315169293)) (node (lf 14832672917) (lf 8855446063959214129210) (lf 14832672917) (lf 14832672917)) (node (lf 9298276040563618513076) (lf 851976) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140973575) (lf 837765199141748782) (lf 1140973575) (lf 1140973575)) (node (lf 2039991) (lf 7084333436405832597532) (lf 2039991) (lf 2039991)) (node (lf 12839366271999406604316) (lf 9298140910026889052236) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056863) (lf 7453367392674450538516) (lf 1056863) (lf 1056863))) (node (node (lf 10268893331) (lf 963880284506996808) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004410478975811604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 129749620686884) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 6715425569931664982032) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 8265042163909842763828) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135037413930598604) (lf 1062957277017636932) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440975) (lf 14764703832) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 8043618169236979400728) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215052822) (lf 9150503900445091135552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 9395535884) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 981883685752750132) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109995) (lf 9297969746852769595420) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832738461) (lf 9298167937122211463254) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 1098959680724205588) (lf 2023647) (lf 2023647))) (node (node (lf 10268893333) (lf 963883583041880142) (lf 10268893333) (lf 10268893333)) (node (lf 98531217785703672605851654) (lf 7084387489496965791790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 14965997604) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 8707773023381373927466) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 7527136352371890192400) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 8855401024664405458996) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 14966997074) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 900809545872900120) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287234073) (lf 8265060189303468556360) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 7453367388276404027404) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1080971125167358006) (lf 12013723795) (lf 12013723795)) (node (lf 1024059) (lf 7896071240443822080028) (lf 1024059) (lf 1024059)) (node (lf 12986944728738600517664) (lf 107764957872136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050873) (lf 990889780730806308) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1117015863829921888) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 9298122879135705120814) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 134155384815654) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 990889780731117618) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 9150503874056812068880) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255332403) (lf 1062972121699680338) (lf 8255332403) (lf 8255332403)) (lf 3228003))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 12322848423038629232654) (lf 9150503894947532996662) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 134155384815704) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 963859940656201752) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 9298059816646293913624) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 8265069196502723313736) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 111060070252556) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 900827140340645946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532509) (lf 9298023790048298139676) (lf 532509) (lf 532509)) (node (lf 123709958095008) (lf 122609640030216) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018081) (lf 945863679390810148) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 1135043456478969976) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964745) (lf 9150666020136072118318) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 11409285162) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 6715398552731947221016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 8265060181606887161914) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 1062947375842476040) (lf 16712114419) (lf 16712114419))) (node (node (lf 112709673787525) (lf 900827138327379996) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578646) (lf 8855419023669752184856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1062930883167944724) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12147957909) (lf 918841539252813888) (lf 12147957909) (lf 12147957909)) (node (lf 1441222253865320480) (lf 8265069172313467502620) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876163) (lf 122604942458892) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 14764703780) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 6420169578360718196752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979623499) (lf 7600923348458071916596) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104396091627) (lf 105015306682418) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 120959567364166) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 8264952076524132401176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134155184259220) (lf 7896107289032050409536) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986667575) (lf 129749620555784) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 1008913530592428078) (lf 5301985295) (lf 5301985295)) (node (lf 1482905) (lf 9297942725255005323292) (lf 1482905) (lf 1482905)) (node (lf 16980353243) (lf 9298239989218691383372) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 8707754996888236507156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 1080973874818842696) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 7084360467899201519662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 105013293416468) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1062957271447273510) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 7600869285471334072336) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 7896125296833490157620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 14966898758) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 129757136912476) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271621) (lf 1135014318145765392) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 8855401031261475225664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943320) (lf 1098955282677268492) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87970662170764) (lf 1116999922052169780) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004372998078618) (lf 7084387479601361141788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 9298276025712291807322) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 129749620146212) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 8043645202929371578414) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 122607492284454) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1062942977796276266) (lf 3211559) (lf 3211559))) (node (node (lf 6509830169) (lf 7600959357463881646096) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629963) (lf 9150566944242804670516) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200723052) (lf 14967079004) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 6641530511643681980440) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 7527136375461634375738) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 76968229961736) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 8265060162915189489688) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 8265105225299742343240) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 9396092940) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 963877535123947578) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1024053) (lf 8043681221830785957916) (lf 1024053) (lf 1024053)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 9482761497348356702400) (lf 1098986069003108388) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 86322065875085) (lf 6641512492847125954576) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 9150404814656219037748) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 1062972119015325738) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7748542345840383574084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 2885984269) (lf 7895990173451506008088) (lf 2885984269) (lf 2885984269)) (node (lf 14832787653) (lf 9150512904345811009594) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 1062957271447273480) (lf 16980582645) (lf 16980582645))) (node (node (lf 7526974222789667537028) (lf 1008913529384468508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220161174) (lf 9150593950447406153752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605901) (lf 8043744298613848326220) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975708) (lf 93468420816916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147925125) (lf 1008911880586788928) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 8855401011470265925660) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1099000914021089292) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 115454627168292) (lf 3457297) (lf 3457297))) (node (node (lf 516129) (lf 7526974222785304559632) (lf 516129) (lf 516129)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823949) (lf 13154902084) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244363) (lf 1062958370959065158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 107762072780933) (lf 810727101253836816) (lf 107762072780933) (lf 107762072780933)) (node (lf 131403384971407) (lf 7084369463003828371480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 9150485886046581620800) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6567707499954620760076) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 837768497676632116) (lf 11745222795) (lf 11745222795)) (node (lf 2040001) (lf 7527082315773431414812) (lf 2040001) (lf 2040001)) (node (lf 15101305037) (lf 8855446074954330406990) (lf 15101305037) (lf 15101305037)) (node (lf 2105567) (lf 9932832788) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 927853686511222860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490495621) (lf 7896017207143898185774) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 122607492284452) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 14764703782) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 8855247882485865283600) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 9150503893848021368884) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1004418179181199434) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 134156257230956) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 878297595049787416) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92487031319405306755432466) (lf 8043645190834743672856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 8855446067257749012544) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259417176) (lf 7231889365801174908940) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5570207763) (lf 1135014320561684532) (lf 5570207763) (lf 5570207763)) (node (lf 532539) (lf 8264979100320919928860) (lf 532539) (lf 532539)) (node (lf 1843423) (lf 9298276037806919712880) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 990885382684229668) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 1135024766928781398) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 8855337970971087274030) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 516134) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 9002920932959310135346) (lf 3326251) (lf 3326251))) (node (node (lf 10805813401) (lf 8855337954478412857360) (lf 10805813401) (lf 10805813401)) (node (lf 121509793800333) (lf 9298167918430513791028) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952557) (lf 15838576735) (lf 17248952557) (lf 17248952557)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7526974227183351070744) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 801722100888010760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946296333) (lf 1134996726496591896) (lf 1946296333) (lf 1946296333)) (node (lf 64324987297813) (lf 8043708241229526974488) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 8265123239698251857992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 8707854071681992327180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931263069331460) (lf 1116994973108994106) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 532543) (lf 9298059818845317169180) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1004400582834143244) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 1098987168514752548) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 7379382255796850196496) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490503876) (lf 7600896326860307644468) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 1004411580500721714) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 129755526299716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 7315218445) (lf 9150368770466037219352) (lf 7315218445) (lf 7315218445)) (node (lf 14161584277) (lf 9150548933142830039098) (lf 14161584277) (lf 14161584277)) (node (lf 139104664461493) (lf 13556596744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918820095555379332) (lf 1135014318951071772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953510041) (lf 9298275989428408090648) (lf 12953510041) (lf 12953510041)) (node (lf 53332555702301) (lf 8265123241897275113548) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 801722103438393364) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 918844288233209928) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 9150566931048665137180) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 860285395295158292) (lf 1925283) (lf 1925283)) (node (lf 3522835) (lf 134148203937828) (lf 3522835) (lf 3522835))) (node (node (lf 188431) (lf 6641611572038928285712) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 7600959377255090946100) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135039063399416036) (lf 107764958036036) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391821) (lf 129755928952906) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 1974447) (lf 7379535382582227583000) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151174) (lf 8043699256020504772672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 882782497342259212) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 918841538447507508) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 8264952078723155656732) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 9298140915524447191126) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 134150351650836) (lf 2056415) (lf 2056415))) (node (node (lf 48930482233353) (lf 1080976073842098252) (lf 48930482233353) (lf 48930482233353)) (node (lf 1630279) (lf 9297969756748374245422) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 778276) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 129749620686886) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 7379535378184181071888) (lf 1826959) (lf 1826959)) (node (lf 59929625468997) (lf 9150512901047276126260) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055)) (node (lf 3178841) (lf 129749620686936) (lf 3178841) (lf 3178841)))) (node (node (node (lf 5033271307) (lf 837759151089598488) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 9298023787849274884120) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106505241) (lf 9298239982621621616704) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754200477940) (lf 765688908372852748) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10403094675) (lf 918841538581725238) (lf 10403094675) (lf 10403094675)) (node (lf 3959857181) (lf 7379562406379015110684) (lf 3959857181) (lf 3959857181)) (node (lf 1843297) (lf 14965571592) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 11945787428) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1135026963804553306) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 8043744282121173909550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 14965997606) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522863) (lf 134152364916786) (lf 3522863) (lf 3522863))) (node (node (lf 10805780625) (lf 8043699229632225706000) (lf 10805780625) (lf 10805780625)) (node (lf 990904631520952460) (lf 8264979114614571089974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 16376389748) (lf 7852679219) (lf 7852679219)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 8855139800492854706200) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 8265042167208377647162) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 129749620129800) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321394720907) (lf 878300893853155356) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443154581) (lf 8265105198911463276568) (lf 16443154581) (lf 16443154581)) (node (lf 8191345281055680184474) (lf 8855446071655795523656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 9932406804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147925139) (lf 900827140743299136) (lf 12147925139) (lf 12147925139)) (node (lf 1564859) (lf 8265060165114212745244) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 990902974870536228) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 8264825971336519286800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646788) (lf 9150422829054728552500) (lf 1646788) (lf 1646788)) (node (lf 8389533805) (lf 1004418177570586674) (lf 8389533805) (lf 8389533805)) (node (lf 3162439) (lf 1062957271447568452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 892941) (lf 7379508360984463310872) (lf 892941) (lf 892941)) (node (lf 16443482261) (lf 9150593969139103825978) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 15838576648) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 864786796906020910) (lf 3154255887) (lf 3154255887)) (node (lf 16711606425) (lf 7527055294175667142684) (lf 16711606425) (lf 16711606425)) (node (lf 12839492372788972978204) (lf 8855446073854818779212) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007735) (lf 107762072190996) (lf 1007735) (lf 1007735))) (node (node (lf 10268893319) (lf 981894680869027912) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 12819005460) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 134148204068900) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 6862999522521609830416) (lf 1319063) (lf 1319063)) (node (lf 8634058124478226456770) (lf 8855337974269622157364) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399366860) (lf 1062972120760156228) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3457359) (lf 852056) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 1974465) (lf 8264979098121896673304) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 9298077853035035983936) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 945832893064970252) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971784712) (lf 1008905283517022260) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260109979) (lf 7379517370382741323804) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 9150666042126304673878) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 8707854076080038838292) (lf 2023615) (lf 2023615))) (node (node (lf 10805780629) (lf 1008919579315667022) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 122610311200804) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 11409227818) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 8265006115321614434320) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285601153036) (lf 9150548929844295155764) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1974385) (lf 1564760) (lf 1974385) (lf 1974385)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 8043681219631762702360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769369) (lf 8855355999663247949896) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 107761535320076) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 1116999922186387510) (lf 14161207443) (lf 14161207443)) (node (lf 8389091357) (lf 8043645193033766928412) (lf 8389091357) (lf 8389091357)) (node (lf 106390194929471084095537184) (lf 122608700391432) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 97863514603556) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237069845) (lf 1117015865977405536) (lf 51129237069845) (lf 51129237069845)) (node (lf 48933166964805) (lf 9150566940944269787182) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 97863514914866) (lf 3359031) (lf 3359031))) (node (node (lf 15101075617) (lf 9298077826646756917264) (lf 15101075617) (lf 15101075617)) (node (lf 1062970472097415308) (lf 8855301946572114755638) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7718199347) (lf 1098993765584617535) (lf 7718199347) (lf 7718199347)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 417827) (lf 9298167898639304491024) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 8855401025763917086774) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 134153237332072) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 963877532842246168) (lf 13624270987) (lf 13624270987)) (node (lf 7852171315) (lf 7600977376260437671960) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 8855365006862502707272) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7748542315054057996300) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 918836589504331834) (lf 1220629) (lf 1220629)) (node (lf 1024065) (lf 7527172387765978988572) (lf 1024065) (lf 1024065)) (node (lf 1153045214564941984) (lf 14965997576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 990899676335603748) (lf 17249018049) (lf 17249018049))) (node (node (lf 6241361941) (lf 1135043458626453624) (lf 6241361941) (lf 6241361941)) (node (lf 57729259986953) (lf 9298239972726016966702) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 14966669354) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 891820484265033796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 7084333434206809341976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309248211) (lf 8855355991966666555450) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 891820483057057800) (lf 16980549875) (lf 16980549875))) (node (node (lf 112710479126669) (lf 918823944650850332) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503480342) (lf 9150566928849641881624) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332555817037) (lf 9298276015816687157320) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 801722100888158228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626117) (lf 927847087293972544) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581217) (lf 9150512887853136592924) (lf 1581217) (lf 1581217)) (node (lf 1876131) (lf 1004423672578670604) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 852004) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 6641530507245635469328) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 7896071253637961613364) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057873101) (lf 1062972119552196658) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457353) (lf 13288407110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 8855247886883911794712) (lf 11745452175) (lf 11745452175)) (node (lf 134154513055892) (lf 8043681241621995257920) (lf 134154513055892) (lf 134154513055892)) (node (lf 113038991888536552793096246) (lf 1062970465587003400) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9731956875) (lf 1116999921649516590) (lf 9731956875) (lf 9731956875)) (node (lf 2039989) (lf 6862999529118679597084) (lf 2039989) (lf 2039989)) (node (lf 14832853149) (lf 9298276018015710412876) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 111060607123476) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 1117002669690388552) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512599404548) (lf 7379508373079091216430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 1099000914557960212) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 13556596774) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 7896017190651223769104) (lf 1269903) (lf 1269903)) (node (lf 1679437) (lf 8043699249423435006004) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 122608834773062) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 134155183489116) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 878287699444989976) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 7527136356769936703512) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 765688905285812236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 1135006070465789987) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 7379535384781250838556) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778331) (lf 9150666047623862812768) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 882798990016725028) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 135255904018630) (lf 122608700391462) (lf 135255904018630) (lf 135255904018630)) (node (lf 3309863) (lf 8707854088174666743850) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 7896107262643771342864) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849485) (lf 9298140896832749518900) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657395039200723048) (lf 1564776) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 6862891440528599253016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1071978770998050958) (lf 7600923351756606799930) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 9395339272) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 1080971123154092056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 8855355973274968883224) (lf 3557072917) (lf 3557072917)) (node (lf 67626072694811) (lf 8855401035659521736776) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 129751768203276) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331474) (lf 1008908582051905594) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8389042205) (lf 8265042150715703230492) (lf 8389042205) (lf 8389042205)) (node (lf 876645) (lf 122604942032908) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 909835981346619428) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 6715299469142098378768) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 7084387492795500675124) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 1099000916034355242) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 13154058308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218469) (lf 8043564126041450856472) (lf 7315218469) (lf 7315218469)) (node (lf 16443482323) (lf 9298086856935755857978) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 13288128520) (lf 16712114405) (lf 16712114405))) (node (node (lf 918813498284261508) (lf 1080953531236483100) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953510069) (lf 9298167903037351002136) (lf 12953510069) (lf 12953510069)) (node (lf 51133398229021) (lf 8265105227498765598796) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606910172) (lf 7305712375291212873748) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6641530511650192507012) (lf 1080969474624847936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 581699) (lf 9150548916650155622428) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 105013292859412) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 120952453791780) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 8264843985735028801552) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 9150449850652492824628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091597) (lf 13154115652) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260747) (lf 1062958370959196230) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 7527091320773662916632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 9298059838636526469184) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 81373255860236) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 878304193998700596) (lf 13892706443) (lf 13892706443)) (node (lf 16711688345) (lf 7600869292068403839004) (lf 16711688345) (lf 16711688345)) (node (lf 16980386013) (lf 9150666037728258162766) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 120956211920916) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 963882483530252364) (lf 1253401) (lf 1253401)) (node (lf 15369609413) (lf 8264952088618760306734) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 15838576678) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 9150395787665754980368) (lf 1564823) (lf 1564823)) (node (lf 59929625469003) (lf 9298077846437966217268) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 122609103208522) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 990907372917162066) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 810737553325326360) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816619602099) (lf 8265006119719660945432) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 9150593972437638709312) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710125199448) (lf 7305676342096147333132) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5570453523) (lf 837769597188259894) (lf 5570453523) (lf 5570453523)) (node (lf 4362559517) (lf 8855274910680699322396) (lf 4362559517) (lf 4362559517)) (node (lf 1827035) (lf 122604941836296) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 93465468026916) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044231) (lf 9150485876150976970798) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820872) (lf 1564710) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391789) (lf 11946098738) (lf 3391789) (lf 3391789))) (node (node (lf 10805813393) (lf 9150485859658302554128) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 9150666023434607001652) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663541484) (lf 15839518828) (lf 140753663541484) (lf 140753663541484)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 7895909108658213191704) (lf 3959808043) (lf 3959808043)) (node (lf 63228026183699) (lf 9298023806540972556346) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 9932275720) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42333143965709) (lf 1135014318682636312) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170901) (lf 8855364980474223640600) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 8855419050058031251528) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389566573) (lf 9003074034455920082956) (lf 8389566573) (lf 8389566573))) (node (node (lf 10268876947) (lf 1116999922454822970) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 7600977378459460927516) (lf 516151) (lf 516151)) (node (lf 843811) (lf 882810539720867852) (lf 843811) (lf 843811)) (node (lf 3260675) (lf 13556596772) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 7526956208386795044880) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490503876) (lf 8043618184630142189620) (lf 13490503876) (lf 13490503876)) (node (lf 7584194667) (lf 1004413779524010034) (lf 7584194667) (lf 7584194667)) (node (lf 3260741) (lf 134153572876356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 303117) (lf 9297942723055982067736) (lf 303117) (lf 303117)) (node (lf 16443400341) (lf 8265123232001670463546) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 720904) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 16711688375) (lf 6641611578635998052380) (lf 16711688375) (lf 16711688375)) (node (lf 68725987057693) (lf 8855419052257054507084) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 801722104512135188) (lf 1056887) (lf 1056887))) (node (node (lf 3691175955) (lf 927851487487967304) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1004400583371014164) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1062970465587003428) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 9150368766067990708240) (lf 778255) (lf 778255)) (node (lf 113813212455051) (lf 7896107282434980642868) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080994218402152652) (lf 122608700555332) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359055) (lf 8707809069770579001418) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 864780748316999696) (lf 4764803079) (lf 4764803079)) (node (lf 16174817455) (lf 7527109335172172431384) (lf 16174817455) (lf 16174817455)) (node (lf 103366625961301253300994070) (lf 8265060184905422045248) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 891789696731217932) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 963869287243235380) (lf 1187857) (lf 1187857)) (node (lf 3959840811) (lf 8855247889082935050268) (lf 3959840811) (lf 3959840811)) (node (lf 139103322218653) (lf 8855446079352376918102) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 990873288056700948) (lf 2056383) (lf 2056383))) (node (node (lf 10330573015638421454868) (lf 1117004870861127756) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 47834058006599) (lf 7527091332868290822190) (lf 47834058006599) (lf 47834058006599)) (node (lf 134156258156740) (lf 1826852) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178789) (lf 107763548586026) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 9150422809263519252496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 9298086853637220974644) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 14094426194) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 1062970465587101788) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033287691) (lf 878304192119652376) (lf 5033287691) (lf 5033287691)) (node (lf 6863008549520194945170) (lf 7527172385566955733016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 9298276011418640646208) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 8707664920497642422284) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 963877534855512118) (lf 12013707411) (lf 12013707411)) (node (lf 8389091381) (lf 7527136358968959959068) (lf 8389091381) (lf 8389091381)) (node (lf 53332555800609) (lf 14965587976) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657969217) (lf 945853783786012708) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 122610311200806) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 945853784188928050) (lf 3162419) (lf 3162419))) (node (node (lf 12953329817) (lf 8265060158517142978576) (lf 12953329817) (lf 12953329817)) (node (lf 1062962225558880396) (lf 7379562420672666271798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896979) (lf 122609640079442) (lf 7986896979) (lf 7986896979)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 129205167022219) (lf 9150287705672744402968) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512453668770955282) (lf 8855337977568157040698) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 311304) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112709673787531) (lf 878301993364799516) (lf 112709673787531) (lf 112709673787531)) (node (lf 134152566751380) (lf 9150548914451132366872) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 945837291111481364) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339658901) (lf 918839882200645667) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564855) (lf 8855355975473992138780) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1062960569982205988) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084564) (lf 8855121781696298680336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 105015306551346) (lf 7584194637) (lf 7584194637)) (node (lf 3211591) (lf 1098986069003403332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 1351139264657915916) (lf 7527082313574408159256) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 16443285653) (lf 9298167921729048674362) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 16375513096) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 900827139535339566) (lf 5301739535) (lf 5301739535)) (node (lf 1581237) (lf 7600842270470639566876) (lf 1581237) (lf 1581237)) (node (lf 15101305051) (lf 9150593979034708475980) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 882786896731209748) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 981894683016511560) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512800755778) (lf 9150666010240467468316) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 9932890132) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1099008059235991588) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 7084360451406527102992) (lf 1319055) (lf 1319055)) (node (lf 8043708269824413548682) (lf 9150485879449511854132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1098986074036666436) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 15838576728) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 1008913528579162128) (lf 13355901063) (lf 13355901063)) (node (lf 1974417) (lf 8855274908481676066840) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 9150512907644345892928) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122649) (lf 76971719819276) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1224996691971768328) (lf 1008913530995081268) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260044443) (lf 7527091322972686172188) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053652125) (lf 9298276023513268551766) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 1062930883168501780) (lf 1958111) (lf 1958111))) (node (node (lf 87971199107220) (lf 1117005970372755534) (lf 87971199107220) (lf 87971199107220)) (node (lf 118211393167559) (lf 9150422825756193669166) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798663) (lf 129757338239012) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 120957688315946) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 9150449830861283524624) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285601103884) (lf 9298122882434240004148) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856946281) (lf 778328) (lf 62129856946281) (lf 62129856946281)) (lf 3473755))) (node (node (node (lf 10403029131) (lf 918823944382414872) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 8265042148516679974936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426767385) (lf 9150503904843137646664) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599027) (lf 7748515293456293724172) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 8265006121918684200988) (lf 532533) (lf 532533)) (node (lf 12987084341976450695200) (lf 1564680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 891820483057057828) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378253) (lf 1135030264486920288) (lf 1946378253) (lf 1946378253)) (node (lf 57729259987013) (lf 8855446057362144362542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 8707854092572713254962) (lf 3424567) (lf 3424567))) (node (node (lf 8265006124671490523280) (lf 8043708236831480463376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695823) (lf 8855337975369133785142) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 1099000918718709842) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 9298275985030361579536) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 9150666024534118629430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 1099008066416705644) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 981891931351760920) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 7896125281440327368728) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978131) (lf 9298086864632337252424) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 9395961868) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029715) (lf 927843788759089210) (lf 29138736029715) (lf 29138736029715)) (node (lf 8389140509) (lf 7600959364060951412764) (lf 8389140509) (lf 8389140509)) (node (lf 1153045214564941984) (lf 12818645000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 107759119400996) (lf 17248952545) (lf 17248952545))) (node (node (lf 6241361933) (lf 5756068777307456864272) (lf 6241361933) (lf 6241361933)) (node (lf 57730333745221) (lf 9298276001523035996206) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 1004418177033715754) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 8707755023276515573828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 7379481339386699038744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 13153894408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388631) (lf 9298140881439586730008) (lf 12282388631) (lf 12282388631)) (node (lf 68725987057755) (lf 8043708269816829296716) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 9932423188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312389) (lf 963875884313002048) (lf 10537312389) (lf 10537312389)) (node (lf 2105537) (lf 8043744272225569259548) (lf 2105537) (lf 2105537)) (node (lf 1925351) (lf 122604942589964) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 15838576676) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 7084252365015470014480) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 8043645206227906461748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104127639757) (lf 1099000916571226162) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 9150395792063801491480) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269451923604) (lf 8265042170506912530496) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130803) (lf 129749620686856) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 1135002774548742190) (lf 9731956871) (lf 9731956871)) (node (lf 16711590041) (lf 7084360458003596869660) (lf 16711590041) (lf 16711590041)) (node (lf 139103053766861) (lf 8855419053356566134862) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 8117477200926966628372) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 1117002671837872200) (lf 14429642887) (lf 14429642887)) (node (lf 13758963909) (lf 7527082325669036064814) (lf 13758963909) (lf 13758963909)) (node (lf 7315693605) (lf 14965588004) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 14093533222) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 8043591143241168617488) (lf 1564827) (lf 1564827)) (node (lf 51132458688581) (lf 8265060178308352278580) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 13556768842) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 15838576744) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79791760533807327459983364) (lf 783709901133471768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30240126951443) (lf 7600923333064909127704) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553853078) (lf 9150566950839874437184) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515480) (lf 1062926485121449996) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1812111379) (lf 1135006073083625524) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 7527109337371195686940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 9298240000213807661152) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 11408850980) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1117010366271782998) (lf 10537361547) (lf 10537361547)) (node (lf 127007083520135) (lf 9150449847353957941294) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642343) (lf 122608834625574) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 1062942977796407338) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 8043681215233716191248) (lf 6509830161) (lf 6509830161)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200706664) (lf 852063) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7084252369413516525592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998018190) (lf 8265006138411358617658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1062926485121237000) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 1116982327987077144) (lf 1155085) (lf 1155085)) (node (lf 7852171301) (lf 9150503878454858579992) (lf 7852171301) (lf 7852171301)) (node (lf 104575551798932480008470554) (lf 9150548940839411433544) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 8707809035685718540300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836929063844724740) (lf 1008913531397734458) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1024029) (lf 8855337961075482624028) (lf 1024029) (lf 1024029)) (node (lf 942181) (lf 122604942049292) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 13288128548) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 6862873421732043227152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532535098123534344) (lf 7379535397975390371892) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 120959433146436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 352269) (lf 8264925054926368129048) (lf 352269) (lf 352269)) (node (lf 14832787605) (lf 8043744288718243676218) (lf 14832787605) (lf 14832787605)) (node (lf 16712114357) (lf 108857557303304) (lf 16712114357) (lf 16712114357))) (node (node (lf 918820095555379338) (lf 1116999920441557020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499317) (lf 9150666008041444212760) (lf 1499317) (lf 1499317)) (node (lf 68725718605853) (lf 9150548943038434689100) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 97866467393556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 122605478903828) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 6980042788) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 9150287701274697891856) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 9298023803242437673012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127590605) (lf 14966882372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293515) (lf 13556711498) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006706695) (lf 810727102260609040) (lf 1006706695) (lf 1006706695)) (node (lf 1581231) (lf 8264961083723387158552) (lf 1581231) (lf 1581231)) (node (lf 48934106587159) (lf 7600977398250670227520) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 864790095440904244) (lf 11745222791) (lf 11745222791)) (node (lf 2039961) (lf 7896017197248293535772) (lf 2039961) (lf 2039961)) (node (lf 15101304989) (lf 8265123247394833252438) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 9932963860) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 981896882039767116) (lf 18143619751945) (lf 18143619751945)) (node (lf 13758931077) (lf 8855247898978539700270) (lf 13758931077) (lf 13758931077)) (node (lf 16443613413) (lf 122609103093796) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 16375513126) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 9297969740255699828752) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 8043708256622689763380) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 111063493050442) (lf 16040943823) (lf 16040943823)) (node (lf 3473751) (lf 120953259130968) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205143287027277828) (lf 878300893584719896) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816485367955) (lf 8855301930079440338968) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348761) (lf 9298167925027583557696) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130805) (lf 93467883945996) (lf 16712130805) (lf 16712130805))) (node (node (lf 82814444134824463330082835) (lf 864791194952532022) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389140539) (lf 9150422815860589019164) (lf 8389140539) (lf 8389140539)) (node (lf 1827031) (lf 105013292728328) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 891810587452260388) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 1080983768276009050) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 9298059828740921819182) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 1826854) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359023) (lf 120958225186866) (lf 3359023) (lf 3359023))) (node (node (lf 12953329821) (lf 9298059812248247402512) (lf 12953329821) (lf 12953329821)) (node (lf 130306960629901) (lf 9298239976024551850036) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 16376127604) (lf 1990771) (lf 1990771)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8043483061248158040088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512453668972421186) (lf 7527172404258653405242) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 1062930883167813640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5167521805) (lf 783715955829489692) (lf 5167521805) (lf 5167521805)) (node (lf 16443154611) (lf 9150512885654113337368) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439131) (lf 9150566955237920948296) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566557) (lf 801722100888141844) (lf 8389566557) (lf 8389566557))) (node (node (lf 99516339626131) (lf 1135009371618508858) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 7896125283639350624284) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 945866977925742628) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 7600743184681767469072) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490503876) (lf 8264979113515059462196) (lf 13490503876) (lf 13490503876)) (node (lf 7584194661) (lf 12819251250) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 8707809066472044118084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 892965) (lf 6862999526919656341528) (lf 892965) (lf 892965)) (node (lf 16443482309) (lf 9150566947541339553850) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 14764703752) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973579) (lf 878301994572759086) (lf 1140973579) (lf 1140973579)) (node (lf 1499289) (lf 6715398554930970476572) (lf 1499289) (lf 1499289)) (node (lf 68725718491165) (lf 9150566957436944203852) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 8707664924895688933396) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 963880282359513160) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 882810540257738772) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 1098999263142838308) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614215221262) (lf 9297942718657935556624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 8043681235024925491252) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135039063399416012) (lf 1004423676336767044) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3408207) (lf 14093582418) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 900827137522073616) (lf 4764917767) (lf 4764917767)) (node (lf 16174669969) (lf 7896044216647034552344) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215151126) (lf 8855355995265201438784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 909804095509135372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 963877534721294388) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 9150395794262824747036) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 9150593984532266614870) (lf 16980353229) (lf 16980353229)) (node (lf 2023663) (lf 81370840498196) (lf 2023663) (lf 2023663))) (node (node (lf 10330573015638421454856) (lf 1135019269370642508) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 47834057990151) (lf 9297978763947629002798) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 122609640030244) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8707746001783609655338) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 7379562399781945344016) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 8265105214304626065460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 14093639762) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 1099008059235991656) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885902347) (lf 864780748853870616) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273753084066) (lf 7600959361861928157208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769417) (lf 7896125307828606435400) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615707) (lf 7305793435686459179020) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 14161191059) (lf 14161191059)) (node (lf 483357) (lf 7600923335263932383260) (lf 483357) (lf 483357)) (node (lf 12987084341976450695256) (lf 122607492284424) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657838145) (lf 97862440861732) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 9150548926545760272430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 129757338239014) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 9002956961756329164850) (lf 3309875) (lf 3309875))) (node (node (lf 15100813465) (lf 8855355968876922372112) (lf 15100813465) (lf 15100813465)) (node (lf 1062970472097464460) (lf 7527136373262611120182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332435) (lf 1004423677276291154) (lf 8255332435) (lf 8255332435)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 9297861658262689251352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 9150485882748046737466) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 11408850952) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112710479093899) (lf 837759151358033948) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 9298122867041077215256) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 9298167929425630068808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 81369766330388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537345173) (lf 918839888039215168) (lf 10537345173) (lf 10537345173)) (node (lf 1564847) (lf 9150503880653881835548) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 14966423564) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 14093533220) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 9150269686876188377104) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 50033081294923) (lf 7379562419573154644020) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 122607492595762) (lf 8389501005) (lf 8389501005)) (node (lf 3260743) (lf 8707773038774536716358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7600869289869380583448) (lf 1433647) (lf 1433647)) (node (lf 134155184259268) (lf 7527172407557188288576) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147447) (lf 120952453791752) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 918841538044854318) (lf 5301723147) (lf 5301723147)) (node (lf 12953493657) (lf 8264925057125391384604) (lf 12953493657) (lf 12953493657)) (node (lf 123709890977949) (lf 9298167931624653324364) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 8117450179329202356244) (lf 974959) (lf 974959))) (node (node (lf 14429659287) (lf 1008916278633300040) (lf 14429659287) (lf 14429659287)) (node (lf 11953832472922519257092) (lf 9298239962830412316700) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 14966489108) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 1062942977795899430) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 7379508356586416799760) (lf 1564833) (lf 1564833)) (node (lf 8634004080183119200394) (lf 9298059832039456702516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 1099000917779185732) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 16375513176) (lf 3539279) (lf 3539279)))) (node (node (node (lf 108861718642823) (lf 1116999919636250640) (lf 108861718642823) (lf 108861718642823)) (node (lf 16174817425) (lf 9150422813661565763608) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 9298086860234290741312) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 76972793561100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 1080962877555081268) (lf 9731956877) (lf 9731956877)) (node (lf 855786745484361882) (lf 8264961085922410414108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9298167940976811278492) (lf 9150593986731289870426) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 93461307244580) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 7379562416274619760686) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 134155384815652) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 11409358890) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 9298023783451228373008) (lf 2214797329) (lf 2214797329)) (node (lf 130305886871749) (lf 8265123228703135580212) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242088) (lf 1826904) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139))) (node (node (node (lf 11476770955) (lf 918841536568459288) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8855337958876459368472) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498056) (lf 9298077857433082495048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980599019) (lf 7453376395475658784780) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 4362510365) (lf 8855301932278463594524) (lf 4362510365) (lf 4362510365)) (node (lf 12987084341976450662432) (lf 778248) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050817) (lf 909834881834975268) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129505521685) (lf 1117024662070427760) (lf 51129505521685) (lf 51129505521685)) (node (lf 40136939708425) (lf 9150593962542034059310) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1004413778987139114) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 9003001997752602951730) (lf 3506487) (lf 3506487))) (node (node (lf 303139) (lf 8265069165716397735952) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 8265060179407863906358) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 122610311200856) (lf 16577896691) (lf 16577896691)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p28980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ee27184fa89ef138c27b44f989c613e2851c2072145426e0f4909aa1270c6c849476389da1d8a284c4eb0a1142062759080a0d313bc8345085840e421283ec31b20f941de0529076a173079c82c50618dee40a2067c0cf20c1410619b9040a0870cdc821504b8c1e412a817c337205d40261959008a16f07c48115037866e40da80dc32d2035408619990209ff70ccc7fd442589da1092078c31b01e13f9e2648fe6849b0c7c126441189e2104210fc207043d088e10382228443081c110435186660d4224cc4ed09310f0e19b83c2877b0cdc1de43bb866e0eea7f0c2091fc13f7e1048fde881713c4205440989e21022207c4f1081d0aae18e82aa85cf0c6c17342e186360b8216fc31b05bd0896103822484eb082413a4279841209e2214c33908510dd619a837488d313bc234446789de119a232c4ef08c909f6104827c84ef082413b427b841209ea113c207044d0dde19a837686e70cd41b9436f866a0dba1b8c33506e10efe19b83be87830cdc1e0446189de1182231c4ef08c53f8e2e68fe2894313b4250449d89da127224dc4ed0935127e276849e9fb30cdc7ec450389d6140a280c4eb0a01141e2758506a0e3081c838500589de40120d1c209034542d63f6873f905e1cfa859c11f02b91d2e3a581b6a16301041a150afa0c60d0a856c0eb21151f463f987d08efb20bc3be50ab89b22f2a854c1690331429e30d83430f2e208a852c0e92115428e12280830445428639d8822a13f168c2d48538a13b0824341867d04f9032e06780cb00590d0e1958342a137138c37b84fa8a0b13342825099a12217b284bc68109921aaa84ac13f2111424e34182e089ff138c27f50918b96172429c508f8fda20b6417882ca11b1b1c36786a6a1170cac020810f20c60d0a83fc33906661112577d07f16020bac577508989de19441b18466a10f29c41758a5ea10b0cdc2c785388ec301143b0508389d607dc37e850485c70c6c171508183ee14123b5c7810ed541fe17b8303182541f634182e2a04b1bec812507b8ae241e60359001900a1c963f387248edf40043b7507783da137483942e586360b9283ac31b0d060b92839c169033d41c62c7808b04493ea629f85709f3317542e885388a131c1c28449e193c2024c5824f859f523e641c28f849f530e2c1bf8fa8a0df11f4645506d88ea11bc2398c9ca0d70e2c29f8342998732d466184a7197541a609f8464a0cf06e40e1815ca0cb0c6c300860505c10d162a283448f2f1f9c3cb473b8fce1cea831c7990e7b1e0439e50618daa1b44126505f8e12141a82ec6ff0d59416e2e283170176090282cc4e30de613f282bc33509e213bc1bb50518e12414282ac151021d1dd641a8774a0a7166c2ce8cbea0a313ac0fd8508a09f07cc826c0c901c5412e080842885470c5415150498e461e42814c3132051411e01b8340a08b0cd402d80d306ed410e04083bca08305ac0b383bca07f1e0c81ec83f0edd40ee0df81d101c51d1627184fd03121fac41c8744a07340043da40b38cfe19f429c40af815e004c059503781020efa818d0371f2640c47c45037a06e0f2c1e48e8ca06f3ecc1eb8e829c6738ec1e48e32a06b1a0426486aca0670584249503187a20f2473d440d89e2034c206502f81020f02212c685084a1272816c4e303d240a427e902b8f121fc63f987f0a05307a4191502786361a2c812c5c90dc1408e27584cf0a0940860248350a03f18ac35541a38c1e040413c41a1834206e40d1501d8a82082a80dc55f00b20d6a80cc069202f1d5c391c8370e4540560a6806aa0271a0c370433d86560cf2808c6930c39403e1958344a01b1e4c406c8271019402e34a861c8ed3402c3b447178e2e208430e47a78f4e402e41a878ea01315240208344a00f03ac08850058caa05242324fff83ba06dc27d8749107e1fa27fec1110e731d6c40787389ff7011c1a84ff5826618f40ab866b0f531d043f988308ec71a0424e476180fe02a2389c4eb0a1103ce19b858f01160efa078c68b05c100c6096802300120384054400981e603c40ea4003816a035405e80630176000c0188ffb006a3ff4019802f1d3602b4040807d0166065c219811f1aaa3c547918f1f09361214549840d1459001e7ff8760800702ec05e80d500623fd47fd80350012000c80283c507c23c542bc83ab0f521c4c3b180071dc110362eb840ca00b00bc056807f04623b9a775c4f10bae1042358c2311dd51abe35786c50d61400e10482991fbd1d9e278840c8e3f1c7c3b347a18fce1e82800c83f10211e6e41a87a68e1f1c3c3cd4007800e00042ad820e9fff20d44004ffd87da3c9a7fdc037006a3c027fcc13f03a91f1638b87c49fef15641ac48038e26200a7fac0351e491e76389879c9fe71eac41387c28f5f20dc3b14031806a00c472c471b8e361eba7f8c8350ec13fbe2ad85709fdb03747f5c7ef0e57205c39545bb83da02840cd41438286051c01645b78b76147c2db4145828a05040164fe9827604e40164fe78d0205ac24e4fe58b3e025c1ed4fe389da0ec42064fe1852a03d413c4fdf81ea181413c4fdd8376070c0cf4fdb951e32f42378cae9fb3059c0b583c09c5f06f40e2819e9c230df41c583871c5d382636686c502d20b8a19fc32b067d00e601c8e09006200d47244e098072384401d8e08807300cc01c803f1c15) (ReplayFast.packedGroup 6 0x1ecc2cd91490bc62d442e18bd305f210345cd839d20e63f948554b8b95ae46645c5919b84b62fb25c5cad7171646661818bac89a313442834b8b849e46645f889cd15ae024c0ec8b51062e02ec88780d917361ca481e905b042641d40af817517c60b2415884e5148e2e2c0988730a3330c3c56b51979fd644f28cac6af087a0fea8c9c7db0fd51c1e0f88707204545860f59160a32302f406c518fa22a0d0a8c6c3e7081a2f4c8c5c5c3017a40428c4c5992281461e3e587e909fd18263048656a30b1fc427e51838ede178a8c0c145034545fe0b28167005945f620383810bc945ee0b5819e8e9b1cac3a651798fb61eda8bbc8110bc545d60f380bb01b21ca4395903d0fde13f435b86e904822fc41098215173645ce0b49074a2e302f40f384fd09fe128c23c8a4703d6047c0d0819d011e05a406c8b9b0e52085481e9156a2df06740ea81451fbd45b68308baca2d7059408c819c8f4f1e9c1a151498de6079c8a984ff2172166c8a4808f2281454e2e280bb0fd21fbc81e872b101e416c8a980d8a2d31b1c36786aca12f425c21a819ca1d702d406990eb2021459e37d82eb173605a434190750d5a01fc2d18222a2cb1bec8b285ad0d59459626e830517e1458e32686e0a2c3047c0cc515f873e45762e38404a2b71a1c17191598c121b828abc5c704813ea62ce86f321721fac3f7876d0f66203c11e83dd0bc617842a685c10416453c7d4515583de41ca8a9c2330bc545462b8914f90061d5a8a6c7890fe213fa8a5c68b05c945262518fdd2066129c0dc81eb17c6291c2378bdb228f107c24e86cf08c940ce25184a72066067a8a2c4cd0d59450e37e8504a28302ec2e29010a27f42f406c513d8176036289dc6e909f944e6109905aa26f1c1c28351358b0a08827fcc4ef1ff11e963d287eea2672ef47f1c3470735109e7f183b101a2033424d8427005944c63e6845889ab1bf426a512f89a644b60f88502a257019406d512981a60932876c68102d643b2893c11f224b419c874512383da029482650c5a18a178a890c24f16a142d627f90b502ad447e05381270335447637e84d10a01446e1ce8404a233024c88751178dfa134486451158ebe1e62889c06508f20374888cfeb09fd443e05d821501b2416c81e8728a21b19ec1cf8492a217030c20351098b364042883c68d0941434e2e190d2a20b02f420383850bc9440e1ce83f6a1fb08e473745bb83d616ec87e51018c4a1a9a87fc347072543f67f4815ca1f70d1c1fa50f9837a072c0ae50f782d6127a87ac5c3080943ce0e280e2a1e319dc24950ef83e2133c28150ed8762127a875c5c317a543a60f5811f0335439e1d8840ca1cb02f42e185e310321ef420383530725438e0f884d30a0d43862658506a1bf0ec42f3c1750d1a127a2f0c5e70d6e178286ec1dd09f9436e0fc8712a1b30d1c1fd50d78e5a1e2286ac4ef083e3f9a26ac4d52185434e05e8404a1a31cac06d50cf901e1792866c0810161432e3c5881aa19307e428350c783f21412862d0bf09fd430e0f885068e831d043c450c189fa42fe3f88818a17b1ed439442438b8e090a7ffcfff0bc942ee33b8490a0d70f2c780505fa17241567f580daa08f07dc389503382d62f8a816c7310fd14096041808b0ecd3fb60f380971fda13f280fc7190e9d40760db87fca02303642f18fff8e5e206a7fbc549214d3fd60f590b2908f027c01648458b9a17b2421c35d08cd210625a84fa907f0404307827a80630114018483d89c63ffa3a2c1dd0e8920e623a8ff4906f00cc82a48358a864042417c313205914162758504905300dc83548278cfe4092410c4eb20bd0d161958344902f0cac823481589ca40ca3f9c32d1fed1f9e0ff901c8fbf1924339478d8df2407a191c3130645090618b8240842f080c10b43af865e0eba27ec4e309f90d6e196835a854b0c54152421184020842106c2010419083e100820e84870c5c12143ab865e0eaa105c1ff041509ae102826a86830cac1a0441b8662106a1acc32d06b1105e198841688330cc420c448f89ca123a249c4e50925101627484048e931e343a440ef8f1a03ba3c5c78d0f151dce3c687728e871e343a1472f8f1a1cba0dbc7f3036d1d1e3f987468f7b1fcc3de47818fe61f7a396c7f30e591d063f98740801f1e04007475f8f021d7a393c7810e4d1de63c087788e331f9c38c47c78fce1f1a407c81710291eee40b87ba8f4b205c3d245fd905e17f23e6c82f0f991c7641c871c8fb720e43ed47b390721eca3b6c8390ed91fe641f87f88e6320fc39847d9907e1f623e5c83f0f951ed641f87b48ef720fc3bd4645901e191240ec80f10411f9640787e48faf203c3eb47e3904e1f8a3d5c8270f551f5641b87d48ea720d43a9470d906a1c323e0c8350f811b0e42386c28fff210436147fd908a1b0a3fdc8430d851fe641e86c28c8b20a432245fd903a17f228dc7fb0a351fde3fc851a8ea71fdc28d47518ffe146a3a7c7fd0a3506de3a881b68e9b1d3c0db47498ea606da399c74d036d1cc63a481b681df1ccc077471d8e6203ba007c71d001d1c6638c800e8e2b1c5400747118e22003a386c70d001d1246272849088a7139c229445789ce115a22ac4e708a911662738458880713a4201440189d21002203c4e9080d0ea619783a8875b0cbc1d643a7865e0e9a20ec3310839)) (q (ReplayFast.packedGroup 6 0x1c0c86144d18dfa13428e7d0d7064520860fd8820a39b194c15551cb8dd2129c27e51c9894a0e7c7d851c78f1641828e2c7030e25470e0f39190a383079c27f51bf826618f422b51bd84c6184414e51bb8a9a0d0a8dac4a7196d41be23d846f19b9414e0b08a5899cf414c673859f197541b666b8aab14fa11c454d4cd7a0da41bc66b4a79a36a29e23e8c47908ee28720d3c63d236620c43f887d109fe069c22b51b588f246d2234c14908d146e62538a1e94f346dc647847b14f146de236846f150146d623b846b153946ce31e8666a36304c485a51af82ca066207fc47b1fb503ee07f80fb03a946b62368a14966b12c425984a5166946ae2ce8ab0a353107c23051a7a34e12c425a8a12a34f2a442598a1ea34b04a40cc50b58dde078c23d90b4a3470c6c0b481d4a34305a4172519f89b2029c1a783faa16707ac42390b2a1db136488f90ed0059238611185cf11c146762eb80d3081d2fb609b8beca33701fc8ccc585044546560b4907ca31b079482d86f5207a1e0c191518b838a428c172518183b21b9c04a9188a2ef1fe48bb517d9fd603628bac6f303ce462a8b8c1370c8606dc3bf82a2a2df0454090802c8e9b1d3406c5167883e11928b2c54f0c71456e0298210a293072c155513f80ca055a89bd137167212dc65e5137896a12c458f5131880a44863dd87eea1db059408c819aa1d703d413a50e58292119a1dcc3b9083e4386367849c9fbf0ce419b849a9f53085482d4bf182d20672423c4d9038604ec09c90e9223e211a5f6c64305450ee620f849b08ca0ee40a14be9877205cc24f4be38b861ca439687b5103245f25dec3b117792f6e04990108f7344c43dc4bd38e921efa5e5d0bd01b52ef636286c9093e2eb60e28766973701140544b8b827e210a5a8c8030f2127360f8913691c70c6c8ad48e18b1e1d9a269c4130889109e0fd870921c100be017842704ba2fb2213c9cd09a613545f4802f16a202945e580df0142026c2138bad03da238c470859d17160bac5cd831b02d241f483a8bbd094a2f8c2768fe7230207525decfc30b0a09441114b8b805e27345a880a5179616742138bad09a613545f486f703d2037c04784a3099213f45f187eb0fde1ecc40783db0bc60e741cf85bd0ece2f4a5a8c427175a00bc4e681ed22e22d44269cbf1084e134a5a8c4db13992b5e1148e58948f07e48a149cd805e2b5c18182591759109e12c802e84ab09742db402f97162d445d6802f02d24522017d121005e094c5f6402fa1da2f2c8908b8b084e13545f48b51175a1bdc7ef8255011e27340f3859d21d60bac5cd868305ca084c03f8247015a00bc0238045033a07040f58a4722262ef47d490e5094a2f4c5f1840f1fce0d4c1ae841317b611bc09984ff08aa44ce3e687eca1db2d445d68b8b084e0bac5cd868322ca2fb40b491211716109c26a8be916a22eb437b8255011e27340f390ed231a43b45a89121084e2eb41758b9b0d060b94123821b048a0b8c12a8b8b013e029c18f84d517d21bdc7ef808f139a079c47188e10d5e37b4356860522de1b1c0f58631148e14e48898bbd068e43942b2835f17a543b68768b512242109c5d682eb17361a0c17282470436091417182551716027c053831f09aa2fa437b8fdf011e27340f388e311c2164c35786ad0c0a1b1c365916f03d6291c8898bbd0c620d1c29c83f10aca0d7c1e150ed884e2d445d682eb17361a0c7ef8255011e27345c584d517d2079c876849f17a60e742e180bd227e1012890cb8b084e2d445d68fdf04aa459c1304b51849e2d427f2c2371e452d465a88fe5233542ae77382371ec13f964e68b8b084e13545f481e704aa023c05d80d90e5240f4887905b1736084c8b94fdf84aa023c4e68b8b084e13545f484a31fca45d48908bac84ab27345c5842709aa2fa40f388e311c209545d686f71fca06847ee8e2f2156347c68d8e8905d62e6c0b4868320e60b9417181eb01ea291c8898bbd1fbe098410d821922662f2c2528be3024e127c01683bf22db0d8402f5133971609545d690ab05d62e6c2138fe5139a13545f481e70dee41cc0f58a47222644ca7efc6fb0d561ab43028fdf0bd2427c32986e0a15709545d68fe51716109c26a8be90dee27340f38097179642ac5f6919503d6291c8b687890fe213fc237847917b62ef41a383fb0b2643945e9835d072146565c58255175a3f948b8d07322930bac5cd50ab971609545d68fe50342109c2d691949fcb2e2c21384d517d21bdc4e681e70946137426484fd17960bac3f7809717361cac8ba81690d060b9406c8b510436086405e83c1081a2f4a12acb8b03de3f94839819f1736059c8a48bed04aa2d448558215043e39ba8a4cb8b03de3f940cf816720e62e6c21389cd09aa2fa40f3824f16a2443c855cb9b16a2087c10a9033846a3b9a811ce89046a3c8a7f2c9cd1716109c26a8be9094613745e5809722ea4482213cbf1084e134e1828bac884f2e2c0f7842717d21c24811442789a6023c5c58bf1139a238c47081e70dd23f945f6825516a202ec8ba80d9094612c425387290e562f2c5f187b50fde029c0b5842717a6171c203917106a643fc5de4fe597e227345c591492241134e5c581ef17e227347f28be90e12141c2698bcb012e167c746825b0b6d3f968cd86e9139a079c5c581ef206613f43f7880f0fd6) (ReplayFast.packedGroup 6 0x8ac6c552a181ea04b294fc0ed04d534de1798d36a53b10ec69f529b8716205a94cc2351aa94a5e2c28224a52b0e1c6ef52938afa1d4a948c55b1a8d429e1c390a6a36f07a437b83232056426a20ac70d082a1d4a7edcb1f095232f2681cb110952327266fc4eb09de13b466f8cd1196e11ac1a38c96991f10cc27584ef236e12146818c8f068e3f6c65e811f09522c7a681c38d1a0546de27584ef09da337c65b8cd1068e11ac647c4eb09de13b464b8c9d191e46dc254811f16214a3e2ad8d6897a72f4c2024d658ab63592245c48b09124072946c0f504f54a2e2ad8d74a5134a1427c52878b0a16ca942d0bf0bc549262429248a507181407a829904f5496641687faa00f17c492c90068e2b1f1438a5281a11e19aa93fc1e302aa1cfc3f684fea4fb1cf408543a78af20f3424283a68e2f1c5c3ca52238a3a488a93dcbc7159612a45e252798796403a93bc43b0d5149d627684f124e7022c2c783c2a4e3006c054526f89de13b4825526d89de13b4278836f06e2149c00d83c2a4cf0aac168526387aa403a92ec6350d55496e0879259a1421872552c1c1039213b455284a922ae2872550c1c10392455a50bca1724b22a8425a8aa6a4b312a42578aaca2af04a40ce50cf8186455a658c4ef09da32ac2538cb0a03f418c08547d589021f543c84d2781d617c480f4cd799ae0c8a689c6f32172342e85f85e499af433c3c346618cb213ac277847b19ad054e693853f24b6348c68592630686164c3cc879110061c9c3c78ff119da349c3308d0f0ab6014c107856f00d601a405d85c502a64042685cd0b1a26349c92d853f24ba20143cb833d078a498492c843b1a49344e6918d271a56197c195925d100a1e5c4148cec9a17348c693925b0a7e342c02083430f22200c6898d2b0cbe4972689cd271a16010492d853f06861e44401925d1a16010492d853f1a460d0c3cc873d1a261b4c27584ef0392499c13f8297021e0444171847b08ea49ae17b8c30a4cf348c6858d1324ce13ac277810f08f649a623a8bd6a4cf342c1468d0c9a2713bc27680e501d603a46908d130c1e10a2825c33920954996149820aa4c7010c686526189da13c492fc5830775497629f8d0f0ab615c492dc38b19d949661e383d51a31495e346817505c9495618382fb14a146e68478666942f285c8dc8a18a0271bec8094b5196a215ba879c1b921e5480629e92008f8f07e48e2441b8e761f1c08784750835494e02c820ea4a314bc11247778f8e1dda927c7010ce6493636b85eca49716142dc52198b0a16d21dfc583077d48362c783c0a2b7156c029820e9b731a0c3544db38ab6456a3d7c7af0e213676906841888d319542344d338f5e1d5a67ccd51062233e469982810a9a010c105875d0f2e0d0c6c7cddb070e3792699c54d008634cc146820b0eba1e5c6ce8342967311f459c4d7b8dee13f269bc2fb0c3934562a68043041533e66a883111a2a363c69b8287007e33e410585471b7248641148d7a99f3363c69b80e9050e00fc3ae873b021e36cc0a88cf8a49303b42fd841ca48f05440354d9d9b3a0e1c6d152458a9e0f9c921c5830b7149063c58832a47f20cc3c58322a47b1bc41915233890a107290dc71f0f310c461888d509b7b1c3439a431184c60c442a6854b24360a5c6de4dd5802a008c0564d3b803602b241cc015004602c2188cdab246a48cc02191ff1a7620e46ea829304161d543e080eb062217c4273841a907320e46f7431185260c4241cc31b063a181414b82768623082c2f880eb066235b410083110eaa1d743ad87c10e76207420d841d200e043c30d861d08ea18f40998677095e05840eb86e50cd620e441880530f0206dc38680750925402e2f8900aa46b0c6c18e9234a40b4814412523b8a4214bc2dc52398b32404291bc05300d548ce18d831d246648d614a90eaa46734ec6d5828d00861f9c3ae8797065620a467e520787ce481a90cc31b063e161490c5231863e0c641304d2d80d240042b74cef807e34b4677522f81d6043a916c20b222a0d02915d049068548a601b8343209201a2913c7a10e9d48963c78342a447149c2dc47cf8f761f3a910c51d0a4e16d23d4c13323661ea40aa521f8a5e18e290ec043231f463c105521b86360c746de91f51b1d486603f8226a42f00d414487e6a29f453c2b740ffa42632b407f8a86a42b15f41d54d2d806a00cc696521388963f6c2368475151548461cc9020a41f428441b52098a7a0a2c904520d8f8a1e7a8a8c54122a21f9a905c4e9018606da3cec79d0e211ce607482870e7148262f99200950305445404e058a963812903c583205d48163af820aa40701e42be83aca403197c30d51ff86360c748fec1010c1e09f28fdc3ed06a147e618d831f23d947de18d831f226947d63028276a3e70e241a151f1958e2b141778ad8a3df197c01751ed80fe087a39cc10f0e721f9a8f5c3850ab201541ad51e9807e043c39c820aa3cf17ec076841aa3cb17142f151bf88ea46fa8f1d1e3173e0bbc5c751e385ea0c0460451598c1a45628f0c5531ff5477e3638466a3bb07e4284515d8186457241dc13f02b91a6e34d9185107506963f8878109fa0694249513183ce02f489884fea3b702940f6819ea3b301ac80b820aa3af014c01b806b20920cfa8eac1750d1a12728e9c0c5018e00b28e8c4cf2187))) (q (q (ReplayFast.packedGroup 6 0xdf6712837d06fe0e147c8437d86fa389a712cf8306fa38927c1c37f1f05461e0748aa4a29f453c14382931ee5453e76982891d5d0dfe1c5837f1f490df671c837d1c5944160e481c7214f456413d488583c20552441c883110a14e283dc659242632b423d8a869b1311b46c447c3878e121492484bb0fc61f0a831c2e905da2b4a803c58f0116137426483c09ffb170c05e87890f0e1cb43de880f220a036a6ffc5cf0a7137f605d917d217120be37b882e9bef166c37385e29ba702f42e184069b9701fc1124db78d921b443534da98df219ca6c6c4a52171344e2e18d129b131bbc8d94c9989d613b46498b0b096a32626bbc6ef03c6461c8df4d7585260a2c6a54d7389de13b42598d69895232aa6b3c4eb09de13b458b8b27094a2ca26b2c4a7152135866ec84851b91351e07592329a4b11348f34d11852e09e2687c0eb01d2366a67bc4ef09da33d6301842899c7150407591e8991f181431c4aa5807e3ff41054837a0c60442415c28719ed1f2e3e5882a8afb008c00a80a88ab30d1c0564515852214522abd14f0415144e01f9264874b156c67a83a50a260a3494843a5a5560e341d29291046e35da289c55b0a2635ca28ac1850d2e401a289c55b0ab235e42898d650a2a4a42289c5570ab615646bc865f0a261b6436586730afa34fc0918439106d15f62ab855b0ab235e432f85130db21b2c339857d058610ac41bc4eb15562a94945457d8ab615646bc865f0a16144430d88230e7635c4075883719e9155e2be855b0aae35c436c86cb0ab219cc6bc865f0a261b4c27692991a7e343c94881290a2a359421c92b325161aac9478485191e2ccc25b8ce28a2b197c28585110a29155e2ad85591af2197c28585110afa34fc94884330aad15f62ad857c8ab3156c2ac8d110afa4ae2688c5591a224a4239bc7230e6d34462ad8cf5071a142c01a820b0eba1cec392806b00164ae4087c03f021d15f60a88cf48ab335942858559252115b640685a08ab3010c1c3918e8aaf359428ac043214d144e308855b0d961b6433991ef1ae50e9610681531a7e4a646f484ed0aae1454289850b0ab615649488d791a1e481c9478d671ac6415c026801b19ea00d490b87550eba1e5c1d28d6100f21c340768d7108660d0c6b243a58da607242c282e30449083694c8de9041a156c6878de9041a156c0a9856d1a7e0e941148d60874b01146f4855b0ab235e428985570a8201fc6b39057009a33d4147803504161d74392879700d2035405683ed10523592106cde90ada150469f829501ea054c94c86d30d960e9469580451af215f409681970d5634442c2919b047e34947f0829f041a1d947f88797100215bc2ed85b30b6e15441e2833d1b7d349629092ac9a2308a46c6457d89da481c6e9926f1bfa0cc42a081ff029a342401a805300d61c847f8820f1b6608fc14f8fe1233617bc9498d8c874b15b469f829502a64a646f486cb0db20e940a686731a4a351c8cd823f1a2215f401a805300d6083c6adcff10e4115f62be8d049a8f0adc14a86d303920b948754d258a82343c6918ced0cbe41ea688cd730afb0a3c8f743a58ada34fc14a857d24de34fc07a8de90a82054c94c8d25045207fc36986cb09da34446c380450be204b40cb8d890d560a3c34b9207074a35fa692cd3f01ea4a640e081c90b0a466c11192b100264a922bec56d1a7e0a5407a926f02a64a6436e86d303a61b2c276824d24ea15f46878d711ad2011409681971aea1aac242828f0d2e2f922bec23f1bd215b42a08d3f052a054c36586d90afa197c339857110023fc4106829f049e0b422bec56d1a7e054c94c8de91a460a5407a926f0da61b2c022812d032e1aac2be85f11be915f62a0857d0d2e37fa2becdcd03fe0a3c1d2c32f09da13c430e8be517aa207c1d287528adb054c94c8de91a1a357c948856d233608fc6a392910a7a3564679865f00a615c4003820e8adb13b49038d4f1a9215f4101853d24de355c2f883310ea61e3c400881f1ab233cc32f88290ada185c6a685db0d220fb42db41539a7e4a646f484ed086a054c6ab8d0d240e10f421d8d4f1a9a356c29f83c7067a1e3c7f887c12492352c9418d470ab6349436981c923360b926d0c07f044534968018d47053e49a20a9cd3f1bd237dc0a98d25087a10ec6db80430a820d0c3c78ff108764a2c36981c905023684941900305ca0a7c2c2807f044649a46ba4d259a7e4a649588d2482a737dc6f485411a7e4a6427692b902a6481c6e591d7251e36a402183430f1e3fc46b482811b2a08a48018d7f053e161403f92690445372e2769207094637a42a084351b62372c02183410f1e3fc46f484350da607241408d9b2506400c172829f0b0a01fc6b882230ab649a611f820ca0f700d4029907aa3af121495c84eb09de13b41cd8c931912377c2378daf1ade34041e391d69bef34fc6fb843d1b5d476601a805323b12906520926914852906236847b14814aee2268cd09bef37a42a0921c9b9737dc1e38dca82a7054c68b52b9887a34fa8fdc551008e47ea95bc25701594ad627684f101020f0a959c4ed09e20f848214d419a82412c69a4d199a2249d468c52b182a610e468b4dd19ba212146fc52af825202ba956c2530b654aae2ad8d72a55317c430d4d778ab635da953c02302594a960cf812ca54709341304d8b8472) (ReplayFast.packedGroup 6 0x4e761758a5a9f0b16f456dc26306064e5c56d8f8514321c8c56f539b8f4a0a72863c6c9218d4e661818b3c95b728443918adaa72f286c3918ae0a72b0cd41998392a7273dec0f081db143130f661e82ef060e2baa61ecc3d05da2cea9c8c47b08fa306a9c7c10108894e3633b8161095e12423d2c7a504f94e2e13e829c9c531bbc7145389896213f2956c6ef08da4ab46c45387896e27d29c2c05904214e0e09481a0a70304a498b48418dca11ec420537f897a20829bec4cd0d554dee17982f5160543de25f90f6a6f31ad453c5377861a30f2920d24123654dd61468ed2a5af4b5c38953738dd244821b5c36b00bd4c0e36b93031bfd2dde2378b7696eb11ec23a8b7481ef03dc21f529f8be64a7a880c6d10d92440296fc2f318111e9636f86dd01f24b7a1c7c7a5071d4dc623d847d127d223e4a2897908f2223a75ec043007e3af29b7cafd181e0bec637536d8952314a9b5cf7305023ca29b4c6d10d92130c92e53678c0a09e29b2c0c908152e665cc8bab18220bcc57f53638dde1bc463553618952319a9afc0c700bd3e8671a8fa1070a3eea598c4b3094a2cc2602c63d0c7e30127bdc1e903ba078c5074f2f9ef63cba9aece351f1a0e2c7dd535ba1ca29e29acc56106dd4d3628e934ca2f3007c00d8011028a017a666cccd01862e0a3d4c6f103c21ea2836d179151529e653c906c8d6b4c3435a535785d20bfc1808af0a6ab29b40eb8afca66318149985353a6a64d469a8935508da24e29a9d35312f54d5623b9350965b11ac596535392d211ac4a3535192c611c44a0534981ea4d229a7c47708da310a5fccc6b188e15ac5fc534d8a3e17629a4d34923a54d2e25b84af196536de3188db6a69314d413c4b99a6922b541768b98a6930bfc1748aeca68f0bfc1808ac2a68b246c45182ff11a14d0e36f86dd268301f403d81d4a67f011c054533d8b12088a99dc08703a932366468cdb08d63282646c47708da323299cc18b01614cde13d82aaa66b0ce4199843ea667004400d80b0a6634c2c222532f8982126241ec4b1094e2f12409c4a902c220f2334c8130cd14cb62cd859d17994cae36886c90d520fbc355532989661d12962c1310c7e4b12993c20905554c96294852f0bb11ffe274910d0cf61ffa93cc2e124f20b8a991c17104454c8636886c90b5a135c35344218842119298fc1c30ec54c761ae8460a637011409653198afe16ca136c16904da0b8a98bc4d903414c562c48da0a6271b4436486a88fff1f6c3ff53118afe16d2981c35d260537fe2e98dfea61f006401380b09e3715ac78d530d86720cd4230530b84120ce43078538a613063c058530785223cca35ac14308cd19b621090688cd319b435a8668a60b128c21f530388421182980c1f70a11269e0ee89a6a5ff131c24f52fd827e459a97dc083044545e663c847d19791ee6886917922bd04de061813706aa190c3dc52f989ba1ab297bc4c921ed3d5637784fe89a33d7c1c58f5483f707ec26845df88ee177a97ac6c90dae19ca8a7d14f1e523a6c1458ef28bbf15ac2ef4e0d9c1a3a2c1c58e7aa5e71e8492947b98f72101a964d2c9193611f467252f189b61aaa977c4cd08914bb626585008e4704c490947118e461c42975c4b319814ba631e8458a5371bcc27f44f78de613da7c2c56b253538467c28e10a5cf3864780838b1e494a6e23b929aa01f010c8074bf998da177c5fc52e58dbe1b7436b82ab05ae0752971c47908f6312a94dc6f3253613fa2aac3490c6e1552970c637069a155296fc0fd03a94b761c08f86a5b719ec3fc4fa79c763f1c1c28fa6a5b311e48e052538abe494a96bc1bb08cd4b560dd87129f4b0e0c7d24f7b9dae0a1c7bd52d39ab6456a968c4a307f53c7679c8e1b07163c22730cf091cc20f2c78e52818dde4a02967c59b18b531fe2cd859d18fd4b3626386a69e0b3c1478e8f09078e3cd2965d04900dd46e653f8ca108f6326a720c55b22b6001e003856e9c5318548dc84fe9c2339047088e28a59311e423d8ca0a58f078c23d863f02621bbc27f87ed258b1cfc3be882d242605541458666a03b18fc098901ca5871bbc0f1847b09fd49c60089270a5830f2440b47a18eca1e8480d47a58f4a13fa2efc6ed0bbd4afe07a8278a57b135c26d80ae80d3400403440fb81f610a2940c477250213fa78dc63f0cd53c1678d8f05079a3bfa78dc3c907a63c6a95cc03700d24ac68248816a55b423c27f52ab82d20b8a952c3e5206d177e31f85df0cd6204e4168812a5371fbc40785de9ca74a6c77f83d11ca54a6e1eb83c91cad36f603f80ac822336f4088529385ca46840b880b0a523356c034528f83da0662945c0e904d52d465a88340a4f3021c11147a988ea1ea28b8c4e722e1069e23681a6a227077c889500b8522402a39cc03f0e71211e0dd8846a20b03f48824dfd83ce37f26bbc46d1aed49a601e9278a0270c6c8095263807a498a905c3172415457e061915ea21b058c886511f89b2447a924c54d24914996265850290530cac4144fe789da3f9a924c043068148ce29f929aa19b011c1f090cca42f15248f94495892a0f02872c65521c947be26291eea42718fc151512189fa448420351ef883e475e0b5849ca31f01741b845878b0e0f0a7c1c05b03a93ace05e84029c4b389475982811d3d389614682831ded0dfe0f680c703a9)) (q (ReplayFast.packedGroup 6 0x4baaa13c0bb0e9950963258460a84718b43118538a8430c7c2ea86e0897f16b42f64173897e44b20b7c17302dd507e09f81eb02b91e4e3c984b8a83b132ca0dc1f90a0550662a785b0a82f0ec41f8541182ea1a3417145d38ba60da4207532f866e153ca0848438d921b1c421416f82de00b21dbc3b7265d41360f6904ca79f4f3c29c53db8dfa4f6aa0ac35f0ba6103a883c175220d1a1634286890a71504e064840ea823160c29c540f8bd21b82a06c4c30781502e52385b6a8131c042f654078e024f62a02c08128070114056540187ce4ffe04080aca7fb0a4c97b53f989d213949fc47d38be2139427384168903139c271815109024fdc3e087d2a7f701ec0408766a7f301cc1d44ff39fe64fde27284e701d610629fac3ed015d44ce2bc83ac88b34a6c8998458a1031c0c84050258b9a40948cc520d811648329f9c1f70a054fc600b802501594fbe32884669d93456413b4ec19db63b041e38ec88c17182c30386e0a48318042ff86e0a05f0794378924106451a2e817868b0b1e0b925edc1d917b54fb608c81270195090e06182428e8f1bdc3a351c18f121fc48e053eb8d7e19aa9f4c6f50e8f07a43a353e78c92191c29c53e5864606cc3c2873f227d4f8e1a9919ca7c316146e553df8b86178a8e7c1e5239d4f7631e84750cd54f6e2668500a7b3192c33953d78c96210e1ae88430396103a8e7d1cf01b5099e13382a2a5d304cc23a92e8a797098406985d72796103289fc1df227d1d063a092eaa7ab1bcc8e0523f8dde48fc6c453d38df21a9a9e8c35d2339198e37691c10fda1fbc416880f0cc6123635f85e488af171c18b84e50f0a1e243c187cd24161fe42468456a79f00941e0406f8c4236a2036c64b08cd0006037800100d94f362b186e0a793478c9e453cba0e2093267ac44919ea11029e4cc4d05d23082529c6ed14a54f1e8e780d8a78b4f145cf8305177d4f1617e830b18994f0e08f819ca783147429385b280b70dbc1ba805b0ecd4efe2c085b2a77b136c35753bb8da21b142f652f18dda4bc29dcc4cd10414eae26d91c58c6a1aba8a6c62b1b51044e37881e920c211dc8a6410d83ee4712002c113000a04329b7c1b1080930f661e936ea3e700cc8f9500b8a86402a326c54d275510863268420a6c71bb49b1450583ee1412885c5c72215485e01b9216a5ef00d43f34fdf8d024bda336c64d0cd9122e272848a882b0cc420a4bd389d22f4a20dc0eb08350ee67ef83b8a76f4edc660500d8b42403419e53b7997611ec5464fdb9fb632da9b4d0fd26d14ed67438faf07963e32872c35d21c94ece2548c448fc7070c24e47938fc61e4a741c3c71d0548b62a6804324594ec6728822f1dbd39ae11482351cd54ebe0fc904ca50b1bcc94284f6a72729942378c50a5134a2463650c18de643042f15215a42a4baa87ed393045a43f29c9ce5904663b9a80cc541070a015480c4f1b9e364e4a9d6c1f301c548568658ada80f301e490a4e65846a08a4732529180a64a4279dc5491e754eae2a2853f1e713e6e2a085470a9a3e6a9d4cf2707923c529d3c00b211518762f8861ca74b048c0ae4adf95be31f2268c4d11c3d4e8e0299018a743014c2a39019806a4064105539f9e1208a47ab52cb902e00dc965539b8a8e082a9c9d39b15f94e469c88af305ee30227bdd3931ef54e6e17b8c0ea7230c0c1758ae4a6871bcc9a152db89ca4b6a9aac1e125d53dee7bd9354a6d33a341178f60a69b0bdc6054aed86060bac57653438b3a4312991c215219d4bc694d856b1a15294e2b585e4831318d40c4931292df4e44529493b895224ea456c8ad095225ba3ffc8f712b622ac4a8890f12da18fc25687fea5d71bd4191528998c211d453650c788ce29e285fc4f71f0b42fc2f04747a29a41822efc551073506260c4825d04b215fc16282af0586177c7c285b5014a137487991da8bbf1d1c2ef4bf983c6292e37990c48bbf15fc36886c90b6a18cc2a890c70d56164c2de839b0946177c5388c71160231b437981d725c64a222efc4a30bbe414c5fc81e309f21bbc3f7880f0bc64d7462445df94de298c52585df14d9414e23d847d188d06260c49053014a13749c1505384ba06242bf85b50c661b4436492f09f0b1b4436486330d56094412e934d019214840f682af209a36840cb917327353c6e18182eb15d530e61f6844897e7424c991907c831306243a3c4d70e8d2cf60dd81cb01c51d1e36886c924b90626161825d058a431c12c85930b7a4e4c0c487470f0e203c61c8bf30dee178c9758b3c8e8f4e4c3a34c398f121e1c3f8880f1af62fce6728adb8dea178a3a3c3230dea4e620c4c25d0afe16d42a8839b0312431c12e857f0b6a164c319825104ba4d3406482c5055e1bc412c939306461e1c40786d10d921aac251825d0b7a2b6c3a3830327411d1e3c487f10f0a20b43a34adb8de209649c983230f0a1df412e85bd01c606e456d907c95bf11ec53a418981c215fc1288da104b2431c9c9825d0b6a154431982c50b2606223a3c6f109f61d1c1768bf318363c6c61c47478de22b7c5868f1b166d0626157839b0da21b2435584a30de20c8c3c3880f0f121d1c3f887850efa1cfc04785bd26d23e14849829d020a01140589343025e4e7c9d082ed03124e4482953a18bc64e82508cb0d08f628429d0d2c914354e7e37884fb02aa) (ReplayFast.packedGroup 6 0x10023dbc5350056008429180270a6214ac00c888310fe0e7c227886b28ea1bdc27e94430fd21af43da87d908021134247444f873e0c5c8af85c701861edc5e987db089e123a47bc17900560ccc00c8339029a11bc4b4862b088a04b4181877b8582246a359c4a3066a0cdc19c930d08c6518ca33863b0d9e1b5c09781c303961284208885105461dfc3bd889112e2257447b88af03ae058490588c528ea0c1c4c284d7099a25544bd839f0d6523dea3183350672118c19b930d03861b3c250897128ce224431d812f10a20a8c3bf87f103761b1c44e871312f522760f184db239626123bdc335067211a4a33930d08c606ec0e583370dae10440e186cf094214d40158021004e006447c847b110e22043bd886509b206648d2887f087609e447b886e8ef7519c23d83350672118c0e58337261a1b5c208888103861b3c25088870c7604bc42882a30ef61e0c3bf81dd02c2482c44e886a91f322dc986863b066a0ce4234946708c606ec097885105461dec3c1877f03960cdc36b841103861b3c250888b12da256c47c88ab03ae058444e920b118523e629a802b066e13640cc91a512a210ec13c88dd11ef0e7c7b5828f1de123ce26584cf114d22de98686c7066a0ce496a8462913b48f4a3a4851866a0ce423181bb261a1b1ca33946308d221c447d847b11ee142486d90b70996133447c8851113a23cc47f8307230251d445b46b38fe21e04359549786660ce431c84449eef0b2c48d4f69916625ac0848eac9deb0c044b54eef866a0ce47bb844d1ed13ac619a83391dea11347774ead866a0ce4758844d1d595256828891aa92700ac00c812d28ce235aa43c1c90dc149a63cd878f24d151be0918444a70b05a416f5083a8de4f5278cc00f0f620eba76cc28f051a3b62708d083210218e2481c2cd123523c615c827891a351d411147a986660cd470887a9055e4e5447887a9058a0af41618947123621ec31f81e10de204c419187850e7e20b44428667020a521a3d4d39511a214d4015833706724e1478c8f2b0f5223c413c8ef704ca240c2428f2d1dee0a14712843b1e651ea69ca833906661ea43089493087d1ea63d483390666041422094938946524c158891aa92723441908301236e4d144a484d512814e169ca88d1270a096ca4a5385a72a23449c282fd28e94e169ca938511a2524c42b8259292b0bf448d5493a72a22f44a180d504c20acc43d81df287241444a053858a6a00ac13c8f6d050223423d4c335067211a415c82b1056e24e44a3891b0f5221ea960c545258122fe2e285c3117e51844a552b1a56201aa2afc55f2709524636786a8a68717149a1548f894a1ee2a46c335066e4d92359c8150d66514aa45c1e701b152260f3917da2fa13f2a43c61120fd52162e290c0a907079c860548189964fcaa2fc335066e517aa3fc4d707e151f623d846f12ba518c4ac547b866a0ce427384e9110251944ac4903866e0ce44819107127951e6a3c897b0de625faa3cc6ed0dde25daa35c5350a460ccc19c844128d610faa3bc3c91f6151d6127891aa8e700ac19980190672110421f862f025925d62e190c1096a12a44ba54718b86292a816c2fb121d13e681684f8a8df1fbc39591c2a8db08ec8e1546b825218e2978c47725e1246e1998335272a0df448d5469866a0e5aa33c3350672519609f8462a8c7192c98645058dfa141299ac62b266951862eb8335066e034c2084f65838606ec0ce46b19eca1ac479a4f65845208dc7b2545f8b9a1022775c0d31dd551760b2811703393bfe0f7819c9cf316648604e6183d6468a729ce531cc1395e2a785b48d471a8c34f86e0871f0e3c23e847714850e3e5dc847b1475010e379856b08ee0e3a01dc03b1cae00f477f403b8076010c73c43b989820ee290fc57f0b021b8224ac69d0d3e11221f1c49507c61122896c19722593e6e28f921e8c9b3e6c3268f090a763c1aa2dc6210c5214e2a2cc6ff1b71515e2c682e29df71b1c1554ea19d420a0c77d545598aa11b46284b518a7e156c5a8521d8a9a48728c9c1612325514e0ee84a909f951462ce84b3218142bea1193d89eab079c7aa474ba15e0012045c08b0b1e088a38ec71d0e95435e86b80d6a89f076404a9140a6f702a49b452f98dfe4be28c9c1dd095241648c98490a6af10dc0ce51f1a3e24d5c9bd8ae2a89b09746ea51ffa3fe111288dc7890f7a170c05e911b017a1e243c3872d101e03649ef808f0b260fda8b1c4ef22c5512e8ac827ca4731b9c91c449588921254222445f8292195415541a988be0dda06ec1ed0339035e06b81a901b9123637687850f0e20b4407848d0cd5512618a81310e91511e0df81cd02b95116252839f28852f2e05e8bcb1ba5510e27e919309255106341905ca87f023c8ba4f859f0a42e28c2c6f3230950f60b58fdf099240d40ce819f280b0f9ca02533b89ba1aba041c21f01064ceaa1dc47909fd342e3798d0b27a950e6379915327a944660ec9118a86f133c41049239246247c016487f90fe21f401654358b6240c2835d06b1e2950ce2c183c098530c141758c289e7714fc79d54318b3a167c67545b18a62148c2d8542f8a3a0dd23d7c2070499083e3d7820ea85b156c2b7542b83c207944cd51c188f61bbc8e041378b8e04daa14c4ed09e20f7c92f52058a96481430e441d8be21072815d3d52056)))) (q (q (q (ReplayFast.packedGroup 6 0x2fea3184d700af254423d895480770cd40be930d0dae0cdc19c8463039610440e186cf0942214418a812f28ce518c234805709460ca419980c104ae51e40d2849303ae0ea44bd897112ba514c1cf87e900761f6405f43a982f20f1419b83390942098c23d895b12ee170c17187fe84af22dc0be40c1866a05f4986833908c606ec363871300ae05f41d48335261a1b5c19b833908c6072c20881c30d9e12844288315025e519ca3184a306520ccc24981d7018225ec4b8895d073e00ec05f87dd0fb21eec3f4915d09fa231437b9474818304bc199833708f625b44ad839f0076058427281d7062a0ca405f87dd0fc21eec3a4915d017a230c12b885c817f05841028815091e1af407691e717a61f2405f80c1001d124e102832906660cdc4458891110e2204a3d86ef03ba05841cf945300761fa43ec8731091e02fc06080ed0e2a479a1d4c3a9034b0cd498686d7066e0ce423181cb0822070c36784a110a20c5431d946728c6128c249888b10ca2244443888128f61bbc26d839f112a19dc0d287890ffa171c435902928e9124e19a833908c6070c98686cf10a2098c249847b1156143446e826505c6243a286c1bb03864692249c335261a1b5c19b833908c6072c20881c30d9e1284a3184a312f622bc4b8895d113a1fa43ec910d05c62452200d463080211e423e897a8803519ca31888b08ee22421d4c3350672118c0dd8508856b133c451417d82fa0ea44b5417d8802246c15a896902fa22a429a85230a6214ac24982bf110611ec828896289270c3446b440182fa22a43ed83a9856a13341add39526a50ad60be88a909460cd419b86590596246c183896b099a130c26b896312be253420086f712b20d6c42d82ff0192235c0c4841082fb015c13180270a62136c267896b02fa146446b830128ea246c15a88f504ca242c0b4822305bd05f64b185350a4614c4295849280af14d429185310a561acc02b817d1152133c4b183a9092725a423d888308a307ac08f906703310ea626d896b0a32235c1808f7686af220c23c8391127105f602b83a902fa1144286855d08de14d429183571122261408f81eb20fe066431c8169092624521abc45100ae0ea40be851906ae21bc475811f03d60b340cc891b02d20bbc46643578a3214d4015835704f20ad448d8301057622521abceb106ae0a3c21d8eee8abb25ec4be85190616237228cc1290c5e41fa286c5350a46196423a846d111625f408f81eb033241fc0b48639121e124e15f82ef1235114602b83a909b605f61998339115611b423788af10ca0b340be891b116618ac222812305fa226a1d6c335066e0ce41d643a98996133c26683a910ca11cc1ffd39511450eb67da844d1f3d0ea622888a682fb0ccc19c82cd12360c0444d80738c5e51ba02bc3a900ae01cc23a83ad02fa06041ff8095099a124c44a8849060e436c384891a89270f14228c333066e4c04a1a43ff8056008401380190996234c43f812320fe0a5c75643ad85fe52521d4c05700e60ea404c817c875311b44a884d7061e25f2039c0570d6601cc9ca935086b7130c4af816109460ccc19b80950e8a041483f86350d4a235c1468e5280e70c3c266896a80af1acc02b807312d213344b5830d060e1dec46b43579d5a0a34758407380ae05e435984cb099a01cc48d830f0a6a00ac00c8985059a0b0415a889511d604b413c8f6880e70c1c4ab89850e0605f486d809510c5015e35983370672015c039895f220e130c48582fb12d501ce02b835b00e605f60138531067205f42268e5b060608a4a3a82231ce105f60138531066a3954114830311a239b2039c073046a05f219fcf8b089a3e020bec335066e0ce4786844d1e2d01ce0c0846b066a05f42268073087608d474c4073889a0ccc19a8073046a3bf2039c073066a00f41e5833f0f1e1e543cd881d075a143428b8357046a3c4a1abcff7061a185a0bec3350672124c21d817d046a3c420bec18102fa11ac0ee8451061e0ccc19c8357046a3c0a1abc07309ce0ca419c803d07960cfc3c787950f3620741d683a90a1a145c28c835707fe185c3868dfb0e39124e0c08339046a3a721adc337067225b488384c3121e0bec4be40578d66015c4bd896305660b34181891a8567222c23993951281015e02b81610d660c0c0ee947512360d6c237846b11ee2244462895d291a0c5c42f80bb056645c447d444fa72a21ea1adc91b0a6a148c298852b12d20b344418479272a24e202bc16109ca1acc25185350a4614c4295844f09ae124c0ee87b728ea246c47c896912d6230416686770dd2472c18b85c70186220c3f487f5224211e43ec87310ff2512424880570aba17d4322879f06b523e6199833508de11ac47b839126a523de1998335059a0e4443d485f90be0b34424425f92ca097c42d47b78f6e1f6e183896a8f6f11bc18382ff130a2254163c2c711d5124e4bd896312fa0c1c199833512360b34445847307222502227c161090605e435984a309be10044bd896312a20c0ca3a891b11860b3444581d7089d10060b083330672077447b87b70802255431582cd088a246c09182ff11a510060ee81610802246c24982cd089e25a2200c39f03ba058437b84fd0fd21f643ed87b508011f6e0bc8333067225a4315844502460bfca494493a8ea246c16688c48803124c24786bd089a) (ReplayFast.packedGroup 6 0x3682013c169270a0b943068026880307a4199c5c306650ffe00c870121310f5e9ee87cb25d10eb664f8b0d095e324a1d4c55b0a8215c21adc04106b50dee324856486b7407c1a14357977220bc5cf435586022c8219fc93b127d0ce644c88db0952236219bc1dd03b607644ed43358412081c34682e686671bd466b43299ffa4baa17dc1e10e82221200cc0190f510b1e0f3914085771c0433942b58da21aaa159c22305c9097e01b92b084af18fc33341a58d9e1aaa0bec71100d504be73293b08183079c7aa8097232d02fe3e091e680e707a491f40578dfa432201dc73f105a055414886668057079ca1c4027856209e2010c7bd0f020e7c9b790f0803300ac19980190672008401d9467087e110405f833900420ccc01d844128c604a4a35803b066a0ce42348535005609e48ca8057066a0ce401d84630376008498686c70a0e519c36b83370396104401386cf093204bc31d946308d201cc44888fb12e200bc48a81e302c60994151877f24162314174947480e7015c19a83390076118c0dd8021261a1b1c28394670dae0cdc0e58411004e13a43678499025e18ec234847b0dde21c4443886f10ea0c5433d826524261df43fd85c705d251d44354057866a0ce401d84630376008498686c70a0e519c234802b0666006421f84412006015c4be8635025a23748ca82f1121d015e0108339066600ec19a846303764c34363850728c610fc234844120061b3c0e1869128d622ac171902c8077008401d805702fa030484088ab00e6069446e830d12f905f6279835b02fa11ac02b83ff00760cfc166891b05fe0694163803a834b008499a417d80ae00ec0108333067222a421f84410246235c060862b061a25aa060c03b06b60ce401083330882048c21f85350a46384202bc03b00420ccc19c811f088100ee010803b00ae258c06084d5218651aa060c02100560ccc00c8339087e110405fc29b0259015e010805728e602fc23a8473272a251a05fc0c11121015e0108057017e1354a3540578042430c159403b80ae4e5401d40578a6a148c298852b08d611e4441403b927211bc43d402180ae00ec9ca817d004211bc235887a804305f49ca802100ae00ec4458473128105f60108057272a0b3c9a9410da30a206205fc88b08ea25ea013c95b28fa2202010c021017e477401380190996069205fc05700760cd405f83c5021a13342d8825708e225fc4c28599065205f41bd8fac84af4e542668949056a0c1ca4a41a5899e02aa05fc0bf021b133c2658021004e00643e380aa817f02fc2658954817f015c01d8471099602fa02bc3350672118c0dd930d0d8e0ccc38983930802519ca3181a510f500ee01d805704ad00ee02b88a9021a258c0ee803b12360cd419b896b0576035412f82fb09824d944ac859b12e90bee4b588a9066e0ce426f910705f6242a15dc0570042009c00c80a8821b00eca4a4057899e008401d891b0a6a148c298852b12c6015c4b482bb08f60afc44140578a6a148c29883330a560cd416683568077015c01d83550a3204321aac4db007700ec4b582578042135c98740578a6214ac291853500ae220c4b4847b12c61334267803b12d5015e01082c311ae095c02b82bb8a6a148c0cb84db292d095e16188d70a6a00ac08682bb04f20ba417f890b232a22a2086cef511ad015e17f88a880770c1c4544021866651a401d810d00ae0f142918531004216e2039c333067201ca010c2570042250401d84731116112c9a9810d00ae0ccc19c86a509b6111416688ab0246246c17f88dc84af00ec0868057078a00842258333067211bc235939526a621ec12b83550d4a1114166812326890d56451833f1291095e291853109b616e2086c10d004200ec199833504ae0e44225894126a611cc44584d709b225f4455833f860e240a12bc03b08d6008419983350722135c26c89491146112c18388f912350436010803b12a211ac05fd395126500869ca802080af0ccc19a833900ae095c19f83d106aa39f202bc33506720ca41d683cb1d1e113474040218076008402b80bf08e2132c0868954817f132c4994057807602fc02b4355889a39da19fc333066a0cdc19c833e84af0f5c1e4825686530ccc19a83391f2e11347c3417d86660cd41c392dc817f4c040104057899a0f1402b4021866a0cdc05f945f23ba4e5426784cb097a00840be847310ca221c440884906aa0e7c04a8e7e82fb02fc9ca84cb004212f48ee945f127a0ad449a8857073e025412b40bf82fa02fc3819395099e133426584bd0b6200841948473127a25244a182b50b320eb41cf893528c2436c45e918110ad0ca64468865112a221c2cc83ad073e2204a3090db10d646044244021805600840138019126611cc43f4257866a0cdc19c8e7f089a3a120bec475018311c422740bf86660cd444884730722251a02bc333066e50d201dc17d28c6519c01d80bf11e600ac01080270032030402b887e8183030412b84d910c9095e23d84d91155030626c88ae817f519ca3180bf018210042279395034b250423d89468183519c0158021004e006406084cb10fd030642884cb03ae0cd498686d7066e0ce423181cb0822070c36784a1062a06ec363946312aa253c4a5895709ca058437286770a12436c4a98859117e02f480e40bf899a519c0158021004e006405f84d710fd)) (q (ReplayFast.packedGroup 6 0x3f9c264909690c71054912486181a200b242fc4d70d5d21760f581c30332216e04d80a10ef52166262816b02e9215e20f916709864c7a42ac1e720bd214e03f919b256e4862249c081008e0f8405685510b06124a1acd22706b104de5a18b9f17462e2409b8ba490a301f499c484da3aa4a9488340218956170c010484983ba51423d0c09d01c515d62588e788ae71e842af450b8aea142c2b948478066491a2b0c5612799006600c945a9083006485748158032508a342c0190d0905be00c816e8fff00649f647fb803245fa3f0c01927cd1f7600c93028fb700648bc47cb803237fa3e4c01923a51eee00c90b28f6f00648b747af803243b23d4c0191f311e7e00c88468b7700642dd47818032427a3bfc019212102ce00c80b2828b00640a2477b80323fa20a1c019028500b600c802c8a73006429c4771948200ba3a4c749128a24fc23689368e931d2423b846b12cd1d264bc847112c11d1626c90d88cf7071ca4344998a421262322c6e7231118ee0f1943a84cf07a48154135826a099a298c70325d906a62b181a88a5b1a0497f45198a9a3cea27cc1e9285501be323806e8197006411f833501951266294933084cb08249a441a7862a45c20aac6ef034d04be0eb8840807703448b64017825e176c19a85250a66081c00b8215007616d4855403b8076055413240178076099400b8155814a055200bc12f0bb6082410380172126149429985b5120a167410382a19e4e08a47b0412f807609941048207002e424c09780a505420cd42928533040e24442da821521550a8612e803a825f00ec1048207002e424c12e812e82ab081c3228ad71cdd04be19a8207122208543228e6e819303243b3403b80760bac24c81550076005c28c86fb04ca0cd4298892b05e2233c16182c510ee24bc23d812f018224a448f85ad206904be0aa803b0a320bc44678265002e04bc2d684dd238904be00c803b02c6120c19a849902aa146410a85311256079c27180bb062e14dc10485250a6614b4103891f279e1294a47892509f2117c47793f1012e04bc3a682a11cd113e62e681630a62099400b84db09f207ac08f8bad033913e6493892b09c60cd418b88770c7604cc27c4531802e1354132449982aa00ec17588548077146412d8209040e005c849803b1226240417e82c5119500ee1048207002e424c01d887302aa2404161874482ab096c28c403b84ca08241038017212600ec37785308077082410380172126214c28c815511da082410380172126117c484863d026619ec132803b11960ab4480902f0c22126201dc67b03be08241038017212600ec3c2832304b624020aac67b0412081c00b909310a6077c28c825b12020c8c3c292c502aa232a33dc2650412081c00b909308f614c626a890c8a3309941048207002e424c19a85310dfe146442989110176171416582c9122621cc37681df0cf62414871890d08f600aa33dc0970b3a404228cc531057a0bc413280170a621bfc0f7943d066a0c5c42688df11b202ec2e284e502c619ec16582c9056200bc436851911911d1617e88ca858f1bcc16347418c964532388c47b2586185e0aa87ec84cb0824103801721261c441048207002e424c13282bd0c2e228238ec63505a1099617b8209040e005c8498265002e08241039093057a1c422d8c2811d4914c619a823f04c1099613289008a131714379918320b509961048207002e424c30b401784ca005c1048207060a0c3c2d893851141099600b8209040e24c41758303122e4e14458417583d64f0a096c50909bd005e12c82bd002e05d4096830f113104b6104820704c9005e16482bd0596149429b8639041200a41038017229e04b4132d3850a6105d6158886111fa0b240ba825b130105d644981df0596260c19a80bb02ea099448b41758dda0cd42e283170412081c0ba82e105be25cc33a815f09ca4072132c8930596260c19a821520b61dc43be872304ca0af4473471583de45ea388c71105e20c2444f471191960bdc44c45318a62232c17c88e68a630c2c17889168a571bcc2e18fff238510161a383f8866b0cd42028251049e2154175853110a51016388852b066a148c129824f125a2494202892d0a4a14cc10385b312621c549b44405817a170c37981e701aa009410380170e3a164c2ce90fd26f6247c04784dd01b21ca439587b50fde10149ea839d17c60fc41a389188e3b02f42e186f303ce178c8ba90c51032025c39687bd123e036c6e9838306a643fc48c47158b3650fa388c2eb0a560cd4388853104a62442388c5230a62241c103864522ea1ace11882371dcd1916103822f206514ae2958335049e24ac1758531121912fe37d84be8c7724ac43b846f124d0ca60f286f50651185e1758303113d14d60f292ea8a570cd429582070a6a1b2412681bd24c916c649882f9120115762b5848c8a6b4bb429545318412081c16f82e1038a1b443d7452b866a094419a93f104a6149429982070b6a4da2291c0d30bae1eba28cc1df0dda4072286c11f283d12f62e18ada892709742da4335866a22ec17583051172124c4634335866a22e415e82f111691266094829c866b0af41048207270a225c45a9093061a231a0bac1750669124e10482072125055631f81310e7e1df441681550e46199c08291bc891f18ac3678da888d30b8c16f844f8b1a) (ReplayFast.packedGroup 6 0x22a61788c228b8f138427582050356171c801885309da13c492f84eb040a06ac65984ef115e047c15c80fe8b8f171c446c4eb040a06ac429c3091635171e25181c1039206722ddcd4f090a355a270c4ed094613bc2dd84af0576412c2e3811f08850aee2758205035600a427083d90576047c54545c7840a00a40d584eb15160aec27684f124be32cc277904b091513866ac84e11c050aee0a684ef09d61b6415d80fe835713b410281ab0052171c42982fd04b6115a2e3c1ab095e128c4544457a6da2bd20d5c1ab09462a820d5c1ab040a13ac27784ed08ae03fc2e38cb108de0e8a2e3c6d92299115e22b84a30da6171c455878d005d171e01485c709da081422b888d040a128c0e081c909da13c40cf819d208622d41858cb8916b1b6415d88af886a122a2e3c457040a128c36986cb0382072427684f10d5a1aac0ce925f086a1e3465b848b9b9a12146fa44578052096c25181c10392455c10281ab005213b422b848705fa22aa22bc20509da115c62982fd1789115e129820509461b4c36581c1116a115c53282eb14aa45cc839919b0d59115e277820509d641ec37784f103c6115c5e18bc1174218f409988ae88af078c18b84ef040a13ac83d86ef09e2097445b863d0266115c62789d90186171c245913088af04cc31e81e30dde41848e0845713e122de27782fd18a122d65b082fd168d22ce0948efe916327ec25389f2915f115c83048a98da61b2c92e489b84a62aea44bc6250a7106ae0d581cf1fe922368da8cc4890f314c2538c5a835706ac1028029090e096c57a4487895e128c36986cb05fa1aac31a88528357081427684a903560c0c62941ab84b600a601481ab02f2121c091888c890f06ac10284eb090e225c1818c54912f06ac0bc84af09461b4c436888d8612214a243c1ab02f200a4082820509da225c2548cb515121bcc0aa41ab890e06aa2ddc4a30da61b2c35544e18512367a243c029023e13ac10284870052138465f812906162f1a243c5bb090e081427584ed09c2330a2ddc4870052041410284ed0de6138465881550745138610284a30da613ac2778ddf0f1a03fa243c11f00510e8e6b28a88835700a408282051ace2c740d58a130246214c17e8af5059a2c7c2758b1b08da377a0d5c20509d62c6c3798d6702ab11bc099927e8053081425181c1039200a40cd888d0b762c7436984af0d96128c1d185c30de61aac27682051632225c25784e10c2218ac58f846d0c7a055495691b3090e06ac92c45bb805216ec69f488d9a7e128c0e481c10052066c10284eb163616ee0c18d1e895f081427584ed03a632fc65984af1635074e1a28b21094e2c62014cd3f03a6128c27588a90052339c6f6402989d613b410284a303a622344548cc324de00a445184ed040a128c0e988a9068a32c42758cc308de226c0e78b211fea2a42014c205094622ac01484ed040a0d1425185bb0b361a5c70345bb838207240ce8b20868b12a425a8cb8805310c467b862f01ca008c01488391baa16ec0bc83449157081427584ed106f20f45e643459c0236d46ac8ebd106e0d12454c6d30d961ab22ddc4eb09de07242dd80fe9147367c1438d58911b223427684f120863722446c1d31bb208142768485196a223465c889b8b3637b2446c4eb09da081465984ef1956128c36986cb0d4e18443158cb700e641746294853840a13ac276927a83a7128c36986cb0b6e074c35543d987b2351469782891a690f666ba8da7050e357a1d0c52f0a4216d20e9c4ed09e2410c10284a30dba1b4c0e984ef038207242a785b5033a14bc2c2883905ca10a469f824d074235fc0c2885287430f6436981c905ca08141d084850952361c429cae7042a2aea1ecc20509da061458c43a3840a13ac27684f1194e32a42548b14874308142758185163508161ec8dc9078e36bc44d83d91b920f3c42986dd03a6073c27584ef0db213b42788551040a347c6e18ddf2432361412685b70b6a4534293852f06ee0074999842922e63fd46ec84850742085461a8c2f08da22321d0c4ef09da2dec516847516e5081644d83d91b920f3c1978de9074a1b2c36c84ed09e2347c8fd83791bbe22a46f986730a7a197c4518dd9086649bc69f8d99040a17cc904881f0ea60e841d18cc8914713bc27688a2915335bc0a984311bb21214075844d1b3a406a451c48525750f6693083d890a7214c27884ed11460eec6e4489980a635ba429c3c7079e22646d78d1f1aaa011c2a888530452361244cc4f109da228c1dd88989147226c45483cf1a3e0f1c6d780470a4e14bc299878109de13b412e8dd5015a10a400d8dd920ae370c4518dde9153226c2c18dc8914f004469d48a389d613bc2768485089a334c2588cce914314f42a08d5e913f17c42f98db1113b49bc6c8489b87b222666f683cd1b910f6627684f1208637b41ec8d1e912f35cc6b34895a4aa28341778a0e912717aca0745ab8b4a16ac29c48918b4e16bc3f0488d986e0e7c61547178a920f4c34987170689222e92b827c907b20f45e384ab17bd221e3aa939a910b1a049664883a7b21b148f748818596098243fc437073521ee0de871290ef107c2314573826204cc2b948758ef60572439c05d1f0521c637990dc90df12c482c486d8dfe4972435c7fb0335162e90383c10b161ab2432d1c70fe913260f786ff02d6))) (q (q (ReplayFast.packedGroup 6 0x2fc39a43d78da613bc0e483d70c6a0a5c54f82e305f2295a1ebc2051b7e3514222854d211649bc2e343ad8da613bc0e4829502520b8c50a82f714ad09ae0e781c12749054e10280291bc6073c27584ef038200bc520814d02ba10ec21c83ad1abd03b60d5820501da113401740ed82a6048c0a98295020a13b425782050052378c2758439025210bc2788d4b1a9a03b401b92171fee15243c787950cbe19743ba87c1103a09ac69291e71a6e0f5c2368a18885f12bc1028035074b37a41d2865f22a1054e0a984ed040a10bc01a854b04161d6c40e844d0c3510be1028d2f0066054402c873b104648046f44153895e00a46f1842f24de10ac28a85ef02a6352a2f7c2050a96476490e81511a7114560148de3085e10ac25785150bde054e6978d4d02a2054a2f7c5150052378c21785ef02a234c22f7cd310a96081407491e88a2b49bc6b144ed895e08140148de309de13b428785ef0a2a17cc2f885fb0cc205448ec8d71085210ac072908b113d198627784ed1a8117ee0148de3085e0a546cd44f18052378c6ab842f1a5d06ae25786cb0db219cc0d5815109e1157e01a915089e300a46f1842d1bd2081410684371a9a355c0d5853f21591386621846f14c512be1c68de88917081490e420d840a37a46b7820d25ed054e2a48152889b197c6f443ad9b7e34241d68d78883b10746f443ad806a0eb48dd441d870e12ba1d6d04907b1083680b83d8840b08140148de3041a33cc146843b19e1083610280291bc6083421d8d59051a34fa106cde9071a081444c80291bc610ec21b8d3f108e1c9c3cc8829051a3532102c3ad1abe0a3470182051b4e35140148de3087236fc6848389041a08dc70343d9806a48da1d6c28f1aa90ea63b48342867f008c1124205850a0a0c1408d5f035700a494e8de2834f2e9c5d484a7175d054e14590a4829f0e2c90e410f821e010401b8cf0821f34e40198cfa82171cdc08740599aae48bc69740299aaa37a40148ddf071a3402014c3d90216054c44684eb09de13b402c8029192632242378dde8053053421881050052128c27584ef038207246ef8a790c560eb40cd83e11ac101661ec888d02a6042c02c8605052e10c40828611039e13ac27781c109e2069c0a7837124da057400e848b11e229e20d3c4eb09de13b46498c8914f60b3c1648c9700e631120a7c3d9021610c46ef8dd9090a0f644468153021610c4082814f089a3704a1492b309c1053e25184eb09de07040e48c8b095206745844059886200fc0828d6f09d613bc2768d0f00b21ce46cf8d9b029e06ac6c98c891916406c254927d0f45053e0e781c109da49b40ae8d95090a29ea02cc43100520d341a783a50c220164936814f0cc205444158204829f0e9427584ef09da228c682848b040a053c64992ad19110166687803f0a8235bc1d281ff0dba1b642b281a7114637d46cf80590fce2a9419885fb003e1d540bc8753075a15dc44b41a7874a19841d4820510020a1c3878d9b083a364a02ccd0f039e07240828103007e15040ff84eb09da228c6fa8dc50fce2a9419880590eaa0cfc38680710059042e0a981051ade223425184ef09da13c4450889d088233d493780e5003a0dc40858db50cc220d2085c03f0a8200a41e2833d243a1e3c3cc828711461c3c7f8873d1b26198408580590abe494c3f9901b02f605fc06181a69143054c082854100520f142518441095e49bc45583871145054e1ec8d3f087a22d40a944af9b6a0e3467d415387b234fc21e829b0052128c36986cb02a6228432c88b70d5a3e6c25748b7a5a200a2450cd3f087a22846b748af9a06325a44ec029078a0ea4402879724920e942518105040a1104143889c914337a41d28029078a0ea44028797249208dc6dd8153051a0812446cfe300511d2e020874a906b353439c8d90883b113480d43ad89d613b41d68c990952129c589400da266003420e45e388ee11b464845158be217cc2f18d5687b337a44508d55115e00fc1ec8df3106a145411b84ef09da36948258df8906b00fc149820b0eb620742f99209106a38021eccd55115e04146f4888d114200a41e284a307da111c93783d9115622da457cde91aaa223445088ae916b4a546d748af80520f1445783ed116a0a3c4558dae916f1b4c0e482e327c208a46be48b59bd200a41e28dbf11564a54140820d1b4d22be11b8dec9157403c88a8d14911b22346f98de900520d1c1e281cf0d9613ac27786d9253219cc6918a790cbe3fd466f8d03071a33b2446c88d2532345a446c88d1bd2228401483c5201e1e643af8d15051e4a64695488da53234322f1d26f1a95171e0748da68b7734542a69115201d12be95a83f085cf170c37990d32072178a15dc0bd0b864422102c03f22a106ae6cd844d1b2500a60d584eb040a00a45e384a30da61b2c92e81ab09d608140148bc7094607040e49157095d00a627684ef0052412c17384eb040a06ac65984f10b8e1382014c2e70d961b4c25180290d4e0aec25740298052128c0e081c9111a16ec21a8cf7289a066a2ddc2e709d613b410281ab196622ac270c4e10b7649d46c58d5d046635222ddcdd1047216ea455c2e709d613b410281ab196613c42e3d0431ba208dc2dd44e19a523434690822d090a3462173c205035613842a785c7111a22ac36981c9232a492c17348ab89d6) (ReplayFast.packedGroup 6 0x172c40a4aa189a6153c34e85b8897f4c8425f4a9d9b6e44043bf47b7818a031c3db43ffa49e18a41ff4a9b87be490a466c5cb119929ee0fc80e2945f05bc24d4a1592322b1c1828ad893e70bdc56349f185d60c0c57344d1a5ce08a42684985a43a35424c1cb3d02b926065ca8b91172e47245c9497f85d60c0c562416d85ca05b42a182e092fb0c740a2802d038203f4155497b92f639cc1148e5c92f708bc11a8ee88f5f02940f6903b167a43cc071837f0f5d25e61cc935a92ef40948cc801b06ed25ce63b897318f9235e32888d692eb41ac72c497388da31e24b8c31b038125b631593d292d710cc0ae495f846e257a4b3c9671c3525a636686df0bd925264a48ee2800f156c0038db2929b08dc4a64967845238824b2c5412745258e363924c92c3149c1bb495f84623bb24aece8d046a3c9a39cc7391cb9256e11b8e5892b33c3c79083831c31255e1148f6292ab144c7684953868e03fa4a8c047068e02c24a7c365005925361188ede92971514349900c929308a479f49479e42054474d49459c3e08b470c494388de31da4a0d02108720fda498c58d044124ae495893115c60be4581493f978e46dc5d0493d8b1a072239ac7351e6124ee0178a3d08f62f1a49cc4db211924de1038159001201240e0805f010e00b249ace431fa63cc480c8faa926724ac8f8493185d60c14578492f912a287a496cc2918160be462d492b86060c3c17b8c14924f017c3fd491f923e313417c8c08924b1bec354491f860a0bac610491b874a083414e491985fa0c241858b02922f168c2d480b311dd245661f82eb182d244e54882f514a924465328c5925d23142487ca6d20a631b2486cc3f0e8e31e2485c47714e11a3e2c0868e9213193c1554225810e0892483ca2f16ea2dfa335c6ed0cd5214602288508f5f03143d7411b823600b23bbd29f0eee479a482c7e10ce5240e36d81cd218e376a480d2c9155e29fc23b8aa891ff03e42a148fd89a61a3a47dc54f1f3616ca47cc3d7016123de2d785a70c9d23362e488cc9197006c46548f5876a1d9a479c09315a90dd6014837491e335dc4e448ef8c9e0722476c709208d23ae28e815291cf20e498d48e39cb2487473d48df8b021a1c29c48dda2c6194429c48db896a2b2a46cc63f1c51235e1b1856491a7356c03548d183c626421fcc4d707f1233e2cf91aa8ca713bc1b9464f8ca6193c29c449f82de127a2acc0470ab1174611f83350baa1744466c81525e919c633786710391232e011814a919308347f044e189c2311a463c30f14e5231657f82f71821230e0f581988cfb16e433e85389183391c1c08e30917f026404b89a8917b024c57948bb89a6122c2dc48b981e640c245bc07f08d2087a45ac07d015122ae03e930891471be435448a1838a227e0de819c906b227c41a8af2913f0c141818b12913b06540c781c0909b14442b7435b82a247cc1ad879900161c9c423458f80fe163c838884d078522669d98af2912f2c3c1818c48912707ac7fc488d8ef612ba439c6a10749219602383ed015920d61878c4c9057014c2ad8d2c904f0f5c05648238ff60702400c0f500591aee07080df0381114e3f687e90f9a1f6422984550d7606bc24847a3838a072c081421d84e60874016438f871e00ba3bac16f09391da607c814a8d331a6434b8fca8a27152c28947538286118a39ec059005d1b867908fbf05123db22a1c20d04f1146e7de82371e410b7679386991e45089e16e8226890b20fc2f3904a801b150c2bc832f090a17c43fb851b0f561f1400640598dc2016239cc2370e6b08d474846e188ee11c45eb46dd82e205b401643c188d62e92044c08907811b6628185010376477a369c37f26651b2e23c87468d471f240714661863a04f40e0465d90ca4b0a1dbc41f076d186e20f84c123a9182e2a6900e8197032c12645fb838a41047ec85cf081d17be29e8fee828347340a084288b8f152485845618d061aaa28ac1ef215113c663f8c7b0b3e328a014c02910e513be014856089db00a444944eb80523b22269c029243d12be0148e60891700a435140838052020a226c029289510be0149420883b00a485343d780524d021d6c0290c150e96014924086ff00a41bf426b8052404a106c02922b1081601491a283ab00a447141d38052209a0e7c029204d00260148008806300a401841c980521b820e0c02903a903ee014860b01f506ae20688e082a700a44398372821f2cd40e940ed8a7e0d0a05fc33b09a501665dc846d176900a66ef805919e6081405f861101da00a490e8cfa805333cc10280291bc610e4678803f074903b60148de3039e1b2c27584ef03821b641bc80ed19f610e40ae867314f103b619d841c817f00a46f18d09086e33ec20e848b19e5016625781ab01da054c10280291bc6016405f829b0872357c90e8dbe817f12bc0d5815304d61b4c27781c9017e2a740a88d450c6a0a5c66e82e305f230ca05fc4af0356054c6aa86d309d60724106815108de351431a829719d20b8c17c8c3a80b312bc076805908ea08346aa4059895e06ac0a9826b0da613ac27781c900b22a6c0a880bf052a04a4171926b165102fe36984eb09de07246a28635052e336417182f9186101660148de308f6016421b8df280b312bc0d5815304d608140148de3075a043c1eb8d5f085a0a5c6ab80591a96)) (q (ReplayFast.packedGroup 6 0xe2471c4cdb86320c6c4994c07860e2c3a141c2831d351ff62e287fc90c31a5c90247b9905e1ee423d888e819b033443042e985d22b92602c82f12152f0e7e48f95071638f25cccc21251a0a123dbcb3d03e6038c3db815c856b1b2415a4b73987e0bfc5824b598e8e2f9c5e18b4c95732e645b98747149617145a18b5905e62ae20d2c6c70349190e6028c070c86336a0c9cd3308c906360c9818d03812af655e9214981728ec5a28bbb18162e7a6afc0b30d5535768758fe11ab718348d04d5997522d345218c0b17cd0b6e0e082db121d235e0a282aa8a9714642a585411f391b4636888d69a8335049754d4f827e11943638d4e9aaf20f45f54cd982d6126a138c01704e20b7c3d48cd89aab03e42a14d4f8d9e1b5c46e4d4d9fc209e409c815c91ff4afc47f815c9a971ecc1ee4d49862e509a6a2c5c32471350686585e09a7f09dc99284ea9a77197c72f4aeba64a246a17acb3b05ea2baa69cc4450346453a142c28526d52eb65d68f3705023dfa699c6cf0dae1b6c46e4cbd9b1e36aa044c583011125c64b88278995b13bc29c4c2198263ca41488e9a889b0644413433f85ee0c3c61042d98b1a0b6419f844c89431a1425048ab8df622aa4f8c9f1269a2bd263cc0530ab634ca581cb0318de0c3c57e4b03860a0c0c59d4a0f997a11c4656422d845a3aaa0eac1d518f115b62b687588ef7029c04f877a93c30f5c5cd48bf917e27824a2cb03128a283a581c303118d259e53283031425172600b85c8826f1d1c09b48bd917a275a31dc06503ce415431d4945860a287a1b5c94512cd03460a380d106d50c061808b02927b47e449e8dca833706f43ff819a9a6f02140e04d1790e61a742778bd694d30be41828c0c89c304640c58029005911ce270847308f211ac5344a9f953e2ab42368ab294a3345c53982f914a134d662c8c5508f62992699d0790add24be31286310a71133626691c4912b22544978a7305da2982698c4390a0d34be35285b69a5b03e413c4d2b87de02ba694c5df1a45349671a8f211f7a4e847a44d23a4324c441264d219e4208a47ad4d1f9a66456a67dc5d72251255e67d823712ad33ee67d8f3098f3452c29c4adf89b204a4224494195be31e21fac94107e934668fe84429a2f0c141758a609a2b0be45064067806e019a688ca8d0b362a42687d2cf18ad33660e2824c8c3f03e413e461999d211d466c450f8c3e143c30c47378e6e0012686c39d07b504ae9ef90391ba5046e095811a9a13037c0184d0580fe3406123933c821b04342f04cfb84623ba267bc43d073531f62e28a4a921f03e413d490b9216243a242c4850116495a59acb3518f933d679082351d0d33ce3e5840899e34bac191936319c90c061808c4d061a2bca667c0e901d63dd259ac379166932467bc8ed5050e3cb2617c52f185d319e63c91b7187d0c0618082ff162531766268c47094e311239cd1e327922efa39ac73504761ce2609c28f26e9155e2a0855b0aad28965128ccf192125767928e8b04723f1a3dccc5d16ce319c3dc8c1292b7257411d895a99db152c7eb4abd8b8a170c55e435586aa2e8456583071799339e5698ba9060e2faa66fc29509310d561aa8c5b061a2bd21aac2ff06a93376350869d11dd335e906840c99a70a5c2244ccf87aa3a0a664ca6908da29c2661c35f076614e2607c1c3181d125e224849708892e4e0b784a095db1b6c366867281f303e45c948c595da231265ccc230b6d235e46b80b2996f31b440a4cb38a9e134c34e85b2996327244c5846f138932ae5f38a4508de2f62654cbb90e8e2e7a653d3670c0a25c607e80f912e209da24bc49708510e9699283a499331f2ca094c939f365062648ce7b079e3e22142c285051e3bca645c06f0f522b6a63fc30f06062eba63ec94318f131de07a938e98db16342c4867098c31a9447d4c438b6e1be46118672986730cc0454c3b8df21aaa477c31d11dd30de74481811d9930d6376944e966b250c59a8a8a986746740794c318d9e1b143394adb8df22b6a5fcc5c517f130be29085b298574cbc1f94c298f96103a611c54f0d42134c2da4c17998a31641838b1e98230a341408eb4981f06ec0cc435b87120d6a10ec2070439302e0f08bc292ff0bf44bf48ff839a23fa1a2c4b30689095e378825690bb005c42e44998a5e1262138c68704e10ede34483b69813181468845618dfe15822d5c0170b5506a602e81a897af16a42d18bd3802e14e25e2c32f1e31083e100820e90f321e49bc43e38b060f8a5e1c5c5242922e61e288b8978316ec7c64bad851e0a1477c4a6b98b612d457a4a259f623a241e58f8e911f29ac5288a6d144a523c533488996862e345d38ba9291e2e8a43cc88f26e2222423b8878972703f40e0427184e20b825bdc0170f912dce5b98b7b17520bcc6074b7ba0c60bfc5cb4b7395fa418c575447394da11cc6304b3588e632b2592cac122162c92594c14308c9242e971890b14c52c660f18a6496072b245cf8307177d2bc625884b316051a6e374869a9287250c2358479150d250e4a18a748f0316a437d87810166458a46ec8dd03912b9e3f0914c95b71f84482869d03912b5e04d80a1005923f60b588fc924b01bc315914d0d9e19243c08924955f1b443564aa584d64e4247ec1c70cf605a447e48aba7761aa22e5c04707d622aa2e4c5ed0b92) (q (ReplayFast.packedGroup 6 0x11b432c891710e20bfc628491789e623564178c9290e321c43f5859d0132352a42dc85b1ad22c5a42dc4b3094a2c9a085c4f303e6419c0ae883b029a0354712810b1b16190c874885b03d24ab446a410b9daa38fc7968ccf02160002321c13b0272115c874883110b6248c252892888af13cc22b84b3122d13e632c81f321f2419c330883b04ba190c27c846d18c6005c43a883106062caa418c09b21d113e66b888310fe238945d58be11792129484d410389f2040c0ef89da9b4f43ec6abc08b26d112168258485107d040e27c810314d9352637484fe9a77077c6a44c7f87a60f2476344238046108c5944195815e06544134c778dc23f846cd4a2b98ee128250acc7f142923469108657184520de69d8e62890f121c25888368207079c46840a9802e00b408180a88a870c6451544a18942150a226c0af008a1132656c4d3195933a64de91b71391337e26b844899272c0457e846d15f1111622284c319be31dc2144c6997ba11bc5f54b2f8586324a50ecdaf005d12ae2558d56940744dc6748cc493f712d425989fa885f26b44d584b11361006600c87e1085d20f66c58ad2906f121c2528c68895720dc41e84a517c90d166d38ba8821f0d140878b1b167612ac5974a01943246b450e48b1916228046d889f49163280c4584db189562812674d137168212cc6744daf939211b44e244b7896212dc5694a03896212945014afb9ede0a0479147a3849a1e8c0654a2ba88e0b4248bcafd094a2bea400c3bf0119040e3fd81028da70c7448b46518da6229a006c3cd00190aee37382ba868b0d1451543638ca20d8a124c58904910d661048800865b0cb41ac49178df6245a2c5c0810b15254e4a98a78924b005c492494b87a6252a52cc47b0952296216ccd0105b136567f1811491eb175c6be88f497d3179c3408be9252d35f61b08d7e95c71fec0cf497f861225fc1788ae29a6f4afc1424d2d99f60982694c013254d305617e82f10616305266bc127023200b261bc57d2635227e44f8c36986b06740b2816b08512e462c290a296eb169c5f94af186120bf457e4a0ba50e08ba08ac115015e0e6c2a8844693e716145f99134822b27cc094811493e70e6c2a89219022a0abc2db83a1053a08bc6ea80af22e609f216cc2d9039125d666b8cfa892f1bf49be41719b2a098208ac4970592125c0b8826107361544024931124320454065449782e248842db8017092e1bfc1cd85510872357a24bcd2902e20b442db82610736154402484391a464a840d29148888f4864117417182e243e4164839b0aa2348c13042778b0a44d497d8d2d17e505c62db8171277230840b88d290b260e6c2a89219049e02bc223897a81fb09e413b80fd20e9111e0178c350dde24ec6be847b14162914a278a2082e305c42a892191a5202bc117cb91045d09ce4bf89f3171905c62db92ef02e21122125c097134905c60b88d29015e16dc1bc84c30496483457888e3046a25d2125c22f243a39aa0b8cd2905a216dc977914f05520a9c18e83a10b6e07f40b885850496122c223883f0d060b5c8c581c084970c7412492e5121d092612592fa82e311248a782a9063a02bc1d085b7091605c4487824904c105c68a782a9002e41d413981c502e2012c0168b7506ca125a044c0891a6e50ca694c5b71a5236bc0228dd51b7a065c15a9221002e0e6c2a880b30d561bfc06582609b5f34a42db8daf03de36c4432816709b606726d7c2611a5236bc2db919527c237546da8551008e4c440654db58b6e36c626d84489b5f34a46ea83a10b6e09e413d831d22e6466c90c82450aa20a9c44e84489adf4a3495f813d095d34a669485b70dfe0c646b781a509a6177c2da4d2984c216dc26d8e2f1a5135be26d85b6972308d41148e6e845f39641178ee6924f38bc7ee8927033d2bc649d8af0954f129455342ef979a2e841778b9096b32d645a18d6f175134ce3638d329b4f079c4de4da5a0ea09f2287d0a10a1d367e32785390f960d7c2b249a783ce269a599c4a51665237e46f82e49b3b03e413a4d9b9db24c1c74f4a2ba69628aa1b1c36308c136665588a1b060e29ba6cad0450499358e0a88d631c71364e7658ed30cbe3b3a575caeb04f907460e886df0ecd02360b3808c9b2309dc6c7c31d0552134a6c5d27b094a12cc56840ab914202aa6c3c16f09bd36163e587668db3361421586d89b0b118423186c725a9152e168900514f114662a585191e1614f47834d7f819a103a250c31b04e905be0b784a097832f047904ce1a0da11dc23c8a8e91eb00b406688f48c13158c3044cbf830a3b5a07bc43f01ee10a25bbcebb1d9e0e2c70a4b758fb625f2270c19109c128ae65f84ad19c1241e4838b75145628ca5bac90716ea2dda6bec02f139211ec4c54d7984ea18341724bd988da2f6244fc185030e393207bc0f7089117ee20785fb113d35d614682811d5d1cde39b806a91e31af486042f5938a23c44c542f385ea0bcc9bb471183c61c426b9c6d111b928ae236847b145530d60178b4d15a62f9c5e38c35139135c63778666828314a482581409adf31f45d54af1979227045d08267178d22264448ba085db2e3c5cf82ed159129ae5788a6a961712942598b0a9acf486c6d94d659f36242416843bf838a06f40cc4085810a0efa6b1c65f1c7935869ae8d61070e0e347134d619f22) (ReplayFast.packedGroup 6 0x23e436c876895ef355c1fb4a8184723c822ddc0d51a4913c697385bb1f250a0e28c810b04ba03542db84f116562bdc90e8f311c363ce41418a80965f3e84692493584ba16dc06a8fa109e224d2596c05d02952cae7a18f09274638aa593c59d18e52c268c38e168f43078c0f48a3882a725c43d0852902a52bde90e8ea295d320bc1828c9e95cb303c0418c0f0409233e15388ce945f117c0a488cf85ae0702460c10b04ba35644178a391686078ca42438384ba03541c188cf08fa50c4662859b19810e0e1c188c0919f042c12e88cf0216097468848c1918224d21c1c935071a0e0c7d64a158c9636a24edc1511d45181e3038ae905d62bda303c2f706063032108c55b0421116e22d85630c0e195a034c0690ae1248e5c782eb173d06365bd818c86df089412642ffa5f6515c04142b39b3a4afc306852f05650bb622f91cd06ed021e1b793590ac6021a174c2ed12460bfc174467ba7523c02113d08f0cd5021e043867b0b1a089a4c1cb73176125fe7e08e371f464064791497d9b4222dc297897084e71d248a7827292c30f9c995876684e7424c1394929a6be24a246fc01711bd13e600b80b318750b5e04382d724a2243a085c4f9021524a6993897c92474b7c57947a185ae36720f9cbe717922cc43d0410b82160e6c0f944b7845208dc7ab41f38216358416481f30246126625b88d083e707cc833810b05860b2424c89179ac2236e9c8907d106912de17e830915e5048646d84b70241236e5e688db178d23565ec802e80cf019c01b922a91a32e7c1818ac8915b27cc943433f867e2c4c17c8ae4913330447504871891e228a110c21f0442006e00d896090bb453436386cf24ee45a2222c635053a1114224449982ba04f424c8d4c907b1b3c3628cb28f6f25fc1394763860a0c0c5a0410b821613e608f81f310ba0572090cad909662faa085c4f9024205640f9810b068e005c3b1923511f21eda3b1c01709f2042c1a38123024205643db87631079216e8669333145d20f60f982c911f20c6c13947a1975620bc5f3449b9b16126c93d410b89f2005c3db810b087247ec357812305921d223b1c10b05090f0641783c1173d1d2648c8a148cc32c341818c4689f313e40f98017008e21d403f815d027243e4833866102160b0c1648749229e0b7c13947499af23532321c5b7074248646d245378aa2486227cd0f9275912b6969800088e3082c9cd8cec869f197c79042839e62197c79e410b859e042a09bcd7505063bca085c2c3026e042c21e855303e618e429b90f9095904de0858437087a04dc89280a523c104de1a781f32286189431a862b021610dc218843d029a04dc15b90f91076353423884f91daa3f347968fcf1922338a238d0f903e620ec23884f98e9212b607181f323c2011c04e887488e30974712802f17ce2b4c5dc856b197d109664d8cd508e233921a7c437086210f48338762826f07cc8a186250c6a18ac0858437086210f4212834f059204da19cc83d08ee11b427c4137884a07cc0a690f920ce0574330813904f2216c09b833919223b547968fd1199e151c8f4433983e620ec87c87490c8504de0f990f920ce198441d87a1095a1cf419c8875013a413c128813690b747ec07147a1a1f207cc12e88ad0c871e8443a44ad83e620ec25686430e8e20f641e8d0309522cb241ecc9708d63342321d361160112b60f9883b05fa12b227ccb0909523222256d34f1e5e15ac44c44258aa607cc7fd8982821710dc21e906701ba10dc9f984ad021610f4833843109f210948ea8643057e30f2321c55310b513e621b93f3095a042c27c82bf160513e616484ad068e10dc085843d27e6043c87c81f320ce19840ae8139181209741678b2f1232190c5e344ad821610f40f9906702ba04e409d8347086e10c431586350c4a1d8c8a184ad21d2005c56b44ad859243e40f990670cc2057409c8c091076511c12e88d1095a13e4321c64310632b4c1818ba88c8720c42ce8642906331ac1818b368c873cd476d82871ef912b625684f9978e315417f8b1a895b2bc424dc83d095a2f7a085c43d20ce10dc06e843d20ce43e41a58437086207cc085849b002e21d404080e28217190c27c810b087a0d1c21b82cf03e620ec41882bf182e13cc08788d504ba13cc087887118e20c1c675487183ba0cec12e90590fd61ecc2db94311db606041ee4831805e0b2448c4643887a419c21b80dd021618d4315802f086e10f483384310ec613e40f9815d10760d2c1a3833b04ba0b243218831273231c2418c83118b20bfc58f4831905e13cc4388c928c8713cc7ed864305fe2cca27cc10b09e610f41a384370aa613e416181f320ce057409c813b1062245c8748ad70a6e216a48bd067021e109442dc2cf0c7120c687c81f320ce19840ae813918120b3c648802e89f3042c21e90f903e6419c330815d0272302431586351c4a00ba085c2c30592245c1a3843d20ce10dc32c85530c7210940f9834b0a6e21d4418843106f2042c236883b0676216c27c410b8592042a27cc65921f207cc833866102ba04e460486110c72109427c410b8586196487c81f320ce19840ae81391812184431c84250215245e21e90f903e6419c330815d0272302441d834b068e0de421b84310c220cec31a8763059213e4085846d01ba216e42d8ba506062b3a42dc46d10b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48420c4c00904ba031c1d085b701ba042c12c82d100ba09448798b3d1a52466483a928d0556069421c8d6107364e42092c01719ad045e111821f0b1a4aaa06ec05d0012031c128829504aa27cc11740c78012256a041cfdd20e6020a058c1ed033e045c092818c8013002400b805d008a042c47388510136042c12c80c70d75002602e812900ba011400480dd052a214412e85b720fa06242c982bd002e042c0588f7b27f60884128839b087210cc42d826313e22bbc46286071e36170c23d9215111d098e0858f7b04ba231430394711e350886999825d244247ec1b9837d11b5037612e940a80130174094805d10a20a5412888b701ba005c0228009073610e4219885b0d5e0882004c05d055e042c07080df0012214435d933302960a54128846901ba0af413186af087209be6b0939084c7214414a846904fe09bc22e82631ac20cfa131c851116e005c022843910b6088608786b081bb017415e829502522144a0d84390736245a063c14505a1028635f928080bb042c02e80c701ba445c0508fe301f230841c740f9802e36a461888911145028606380dd0142094412c805d18420dc408591171ef6097442f859316b1037605080c700ba037407c839b06920974223895a81f3096452380f91842042c1c78da9034a192c25183c081f30dc412c826281bb0284063825104b20174523810b06e23dec8798b3d04ba037407c84a3044103e60858f7b04ba1184610849b01f111860d28681093a107c61d848524cd037652380dc84c7308441840dd86e20372110cc2101f346dc131893e81bb2bc441840c780ba028412c83710e91028602e810b04ba031c05280f904b2028416880dd031e1abc0d28c4281bb136c06e40a1802e037c04d80a1014a07b412e81450d76227410281650d5e06941d0933681f3031c02e825904a203e415c81ed01be08841c1cd9d12e205a4343897d05c908861108283916e05a48f64221a29e03e43e3825d014a16dc110818f02d612ac3584221a29e03e43e3801704ba02942db809b0142042c35d80dd0286128c4ab8cab265a23020bbd42f06a103e600b80df014a026c05081ed02160b440a2889d040a47b407c883f088503e612e85b70216453c22f82ab0d8e43243b88956818f017406380f904b20ae437c825101be03840bb932b044235541394221889e0a0a0bbc0e101be1be412e883902ee25c425083a1262505de41c822100fa05dc34190930507466c451417782ee1a042618c3a8443038406f897d04e503e6063805d04b2094407080f90442042c16882a707ae02c40238c211ac20e6c468426397564d0c5a1422182160b4413988b7089e466c0e18efb0d5105be03f88e0818f09643a4805d84ba0abc14e805d018e07b41b880a509b651745f886af074209f2063c05d053a0af416282af018e09444ad826307363f8c2a8810b148e43cc0c4820904ba48842da92190c86160c8a58015003a0404064816f0886128c110897a84c70a0c66f85af0b4e43cc0c483df07d203242968443034a042c5238f7b0b262cf413191fd0c1e0404214930b0d06119c27783530dc633d448583230f0a1e243be87bd0216097444f8b25157a4e5a141ca4721e609fc12e83830892128c6b08519021603541418c050cc10e0e2a88351002a190a063c05d018e03e607c885e818f017414e82bd058a0abc13f810b04ba035452380c710720e8484e827d04a2466c9499257008e14646b0839b0cc20a0c4858941161620ba141cf491e424e8c71a40c782160af402e8a4703120a7410482c5055e1abc251933310724274063839b219a172c02380c9016201fc17291fd172609444ab822193e21ee478d40c780ba0a741578839213a1aa436386e30d5e128c08582bd148e3dec0c482c504ba0384063890b14f20c8c3c487f104423584330905923710886475842b08c1031e13f80d5018e358469240c781aa23ac597405d80ba031c0528370818f017414e82bd058a0abca0e822121e60a0c12e8fe3018e0d866b0883485073f8c581810b106a0a0c39a40c78aa20fa40638d1884430abc16282bd053a0174a0e8b03013a042c7f188351ac20fb41f5844304420a0e48583030fa1088612e870b1f42116c16c895681f30fbc61c40c7a7824a1c46f405d853a082415e82c5055e09fc12e8251018e1c2c11081ed06e2037c07c8ad700ba0e64014836102d22baa02ec05d05050dc60f6876880bb07b4104810b01be3fec07c852115ae09f4102814700ba29e449a4221818e0abc14e822107360e6412e85b7041215541b8834b021603849998839219a23e4596845d06c6361c2214221853a09fc15782c5018e0a0c110837184ba16dc4ad426f84ba16dc49a838310690886104810b01aa03849998839008e3fec01688f90a4201fc465888b09be043c221845d12fd031e87782af058a0af414e8251018d07e63b18c75061e2c02063d0db0d8e506c0fc825d0b6e082413f85bb167a4ebc063839907360d2c21586a308ca09bc1109368818f506c53d93af018e2cf486d86c704ba16dc41a8d61085611941b883830e6916eea0d90db0d8a042c36c837907360d2c2e580b100fe0b942dd8aef112a358c6c945bb84ba16dc2dd46d9a1b61b24a0d81f90db223ac141cd61050523ae8668ffb0b9603244754769a1e6066236cd33303f2042c41a837d008e) (ReplayFast.packedGroup 6 0xeb4106844309b609ca242c5e90df6345c0a084730ac606a430489771fea09ca239c26b085344d411741418b52168c37d85ad002e1b4c32788ef11761a040a08442838f16a42d1801715ce063618e854281ef16b412e80af09b603dc0e381bf08e606720a4c377073103de2f4825d0b5a02bc26d8dd50b52168c37d801715ce10a48fd80f7089212542208cdd0c6a063442c848481ef10a48fd85a304ba005c2d48ae70b5a02bc12d84db114e1bec0228cd70252047c1fa94010a523f7c0a482d119ba03da214c39b04ba16b405784db008e10a441386a70c1e1b6608f87a08d4f136c00b878106c610cc7b2460f8b5a09740238429104e156403f8253015e45cc2498fdf0b46005c2d484d504b6136c37d88cb07ea3d9466e85290c1e367c946828511120bac4c0442984ba16b405784931fbe168c00b85a915ce136c6ea86fb037606440f583f50a524224214844319ba18d424243f5802e24bc2d686d887472eec4df8bb322ea2ee20a4c289032204a41eb814905a10c461d184b1154d0ba61c4854504bd0a266a882e91bde0fd41888d9705120fd46d58cbd24390fd635383790eee0c7418c83470f7202bc06a810b05a209fc1fa47b9839a0c7418c81291fea0b42353c6cd037e34c48fd877705d2376c0e686d50d9a1b6c219843908ca1a9c53c82c3023e336a3bbc2e915d911ce12e822504ba0ba40e686d50d9a0c7436d831908e619cc3bb82d10d561ee47fa93f48f730c6c18c839b197a1ce23bbc25d04fe183c6d58cbd130911ce0cb8d2a85d333dc6ed843d1aa236ac0e686cd037e1b6c18c8cbd053610d421d921d08ca141c17482fd08e50ba60e6831b06323fd4174422592d248c20cccdcb044a06623b4cc150ed21dda3d0c1eb20ce06723bbcbaf05d62e723b4c2f9060a2e323b1cb8917da2e9239bc21904c11026204824908151c4606a83f59ada35446f2896519f9009601283f50011190e075879c8327064c0e688dc804b136c26b80250012071c157825d20760e6c41c85510872190c14e402589ae002418c80248e1720dc72e46e3846e08d473346878b061a1a36ec6dd20e91b1e36382a9094111361eb807f054e35720e5c1cb089a43e236fc8350aa235821efc58307be40841a885b90026503422146d98cfa1aac2dc467d8b0219f235ac9ed13ca11b44f446a987124872002c18500091a8e2a793bf263219c447d46878aa20f7c2da4085810a30da307c3ed255d181e12991988bf70f847fd45cba1ae14d22ddc6fb0bd9040e06c948b0205163635a8423129d14ce2fd90368a5b30d422045218d8e5242278cdd504f513ae34186ac89bf3b0463f8ebf079a3ae225bcf05096e1ac41148237078e3d6224ec7db05a1059e0cf81670249126e00b8926890b096c16844618dae1b7c15a8c2304c511761648260881f47fc14e40258216009418e8aed05a10fd636686d50d550f4e0688cd686df07140b4836e86ff0e3c65442ff85fe0dfa1e1c39f21a50f063f781b321a10e561a9839887071b9c2cc93de86ff0d74421887b081d0dc60ef806508fa1bc49f291ce85ff0d7436486d725ad0b7e2c18e56801b156c00642d385a631540f08a8a85a707a458c42b39fe2221a155cf931f120f347c7426587a651da131c6c9155d08861ce90d2843f3fac06b40898812103c0e5808883ab072415484ea831b0eb446e8428831318d494340e380661cda06ec29d123609f40ea90752445031e3778710813b343c2cf8b26810f2844588405d84264da2004c025002e1ebc00482c5004a03e402e40858216342202ec2590e91009600482b9058a096402e825d004a164c04290f304a209541d09221257e027483e839b1ac2021a042c05d0012009412e8085032e16dc062c48f1875021e5cc8086813b10e42a884f8810f042c12e8c0a804b0024438809d00120b1412c808707360092043c05d010e062c04d81ed04a2027400482b9058a096406f82b312fa11a4268839b050a248a04ec08703da002415c82c500ba012404e8b3d21e6038c128826505fe4da204ec05d0012021c8e882c5086607b415c819703161abc12880df070625f461891d70d620a14255408780120b1412c805d10ba1d22042c10b058a239a012d3c51c1a08ec11a8f1c8013002400b87af004900c63d08a4303c22ea2012c2590216021402e8251006200942c980091a5246647f190f302160974a0e8f7b0e9241d478d82e915de11dc55c408580ba04a402e829504a2096401880250012021c879825d068e0d3445682df272243cc16f825d010a2312018c0250012017408580a507da096412880df00620a54043cd611fc620d45ba9390804b0964012408595de15ac7928e8b04563d7a012c0850012017408580872246136409482d1167a43cc3d783fb07ee14cc012820908660f0c87082aa810f0174004808504a2021c42f8748810f369c9708d5707e9021612c8009014a01741e2810b01be00c413f885f010e02147f18834810f097400480a500ba042c06f803110be09fc04e941d0e160a541288347086620d4581892b128a11e4169846912ae3e847de88e1010e08dc2258ef71e661ddc7954085a5ce08dc278400980120174085825d01ba2cf4879825904a20b4406385b7074206240f6904d06fe135407180c5010a46648b9928d05da25e40c6839506fa4ed448a418d8aa2)) (q (ReplayFast.packedGroup 6 0x9463643a5804a0e92388c0251971138601284e08df7009446e46df804a2b6a36ec02512350dd601283748db7009447c4653804a194a338c0250ce11b4e01288928d9b009445d4651804a194235dc0250d7503ee01280fa8053009401444ef804a13ba276c02509d9134e01284d289170094245441d804a10721ebc02507ad0836012820c83a700940e941c9804a07220e0c02503811a8e1c68fa48bb3459c20f87e2838f02f40e3457194d230b41758c5e8abf26fc5dd8ac9171e44645a2450783be44aa27dc0fd21250f2612388ac80cf0544033416384b2058a050d2f10ad602820b1c2cb05920ac40b189d11806300452683c927722ffa1e4c47b0056093c5aa416385620b2415e86ff02c628f41e481ef09b645ac23084a1232a0bc452a43c9857a0b240b18a3d0612284a0b1c2b105960af40b183c9005e0c2458f43c9805e1bfc0f784db22d61184250919505e2309a0b1c55f02620c5415882c905960af437f83c913ee2f249dc8cbb276e138c37792c50fda13ec2518507163a093c0f7943d22d611845b88cb5094202ec8ca873302c63092283c30917910f261e485068abf078c0ef81d713ea13544d5450785920b2c15e89c127722f1c49d802b0927093c5a344098126470a1e4d3b905620af437f92c7064a214c26d846122d612848ca88a884af1c8c8de8256878f244c51e431d804a07ac411431b94d6315218cc64b22cd0a26670894084fb0094351426599863612115c7fb26ad08961f685d8839b0eb405741bf8cf60a340df8f931f123aec1e6843b1f1d06fe0c6843b1d8a0f24768418d84ca3ecc1e38fc282234674045840881ef0f849ff4009804a0022074c0492541021e043823504763cf2043ce63046e3a52038c3170ff9009603886d3004a10f40e686cd037e1b6c21b84310a0e11946ed815d14f20b1431586dc80e337bc6f28cfd1aa200d46b680530ab601c418e83191bb62bb41c6865f0abe15c413f880505a21c9480a40718a82381201fc0870fa22ce450c40259aa20de4012803f04fe1c44112403f804a0c6c18c8769063a0894085831905a21b6c8a6402584560a2436983ed007e48c42db80250c5618d40c6403f84561b4c24983ed051235b4100831b063a176c12e80f710ca4fd46ea923b00e205e413e86dd04fe1b7c6a18dcf1b4600fc074832f0222014c68346df84560a241bc8d6d0a8250b4403875f19de1f9a36ec31b06321da2115c22b1a351b560b68272845740ec11291f71b0208ac6a846d38da608d46a846d39a360a2467c469f8d3e4e7a205c0cd081517be02986d30cbe17ba369c38d108d17be80085ee8d8f0e2c5a846aba41a504483846a780a600dc1c5882b0b3a4ae21dfc3bf15c91a7e11b82311dc9193e26b9440845b3b441168e9a84df09bc74d80331c31183e10992568c1b382c11d8e1a8be7057c83a4215946e085451045f18a7202cc26986ac852303a42f9925a81d703ac148920f2015106e3ad881d0eba00fc14985f108364aa2304d2351191108e00b86dc823b0054211401f823a35ba008c01f00210b6e36a82da8bbf1b5c36345d99b7a0eb612e83ac846736343f4903d20b612946fe87ef101e1bcc11991e4810b0a2404245ad83d213cc7bd810b134d15fe6478d648a8b09fc69c4543a0c233c218fc31f191513860ad8936898f0114270449584fe2e62008c0111af912162638be888e7005c57144458a5e364216dc60d05b510a614489e0881f09741d680f1212616ca033c545274e019a1fac6cf0d8a19cc36a8aa087830f0485a41f1a23a49940f89051250e177c36f43df94f22f021d6c22323ee00221b4d1f710e6181412389f2844709442c2854f250e18ac350869d2432445c8fb810b040e466c45682230c0a0a5c011892f04f213bc4bc8cf486bf15fc2ec42738aa22a6a137c035007e3852135cbb9176a28ec165846f19510746765828d1e41071e0f391110205070e13f8bc08327136445040dd86d25092060c16d057a030426c883501ba3582060c0dd058a0af4161816d04a603042678360818309742518d6101822ba448540c198ce2ba46258b5f13ae030462340dd8bd2094c2a883e906a200540098011086e10e421582c5055e0b0c0b6801724460f7c8cc85eb03260dcc0e88767038a03720c9c55107d20d449118013233210dc215923b002a10e400b81931176195c23181c301b9064e0df8713120505b60c9816d04a603dc2d685a906a2004c8cc822e82db096c2f4825302da071c34f86a5032616a42d186fb002e09ac222840f11b909ae26d82951ac22fcc9c841c782da136c34f86a5032616a42d186fb002e094c2f4825b11de09bc5158bf282db064c07b85e904b609cc1af85a90b461bec2d683f504d64e444c1831b0d0628940e3816d09de30ca135c37d0ac609ac3db435f8b52168c37d83f503423f7408c835f0a52005c32791cd04d609ea1afc11f124a0b42139c0f7270603dc0c98d6104fe16b412e88bf11c5071e2d485a3002e193c5524193873605060a08439087a03dc37d86ab0d06094c21441418326050415785a3002e16a457386350bd20e6422d826b23fa0a720c9c141055e168c00b85a915ce18d407b86fb08861a7c12985e903260e6414e860908e505062d180170b522b9c0e380f70df6094c2f4825b073235cc68b814105a212141af902517ae) (ReplayFast.packedGroup 6 0x2941f6809f1a0245cc01280fb0736017a07dc60525060cd4450826103de0ac43d240258d3a1a8401881c909da153c98880a5002e1a9430184350f42009419a8f6504c207bc9f78c3480bf1a743508031039213b42a79311014e027c1f683e70832005c352862b09aa1a440bc80fb0c4e06d419a805e81f718ac34e86a100620724276854f2622027c05383ed07ce106400b86a509aa1a440bc88d705a2093c02f86250f95017e0e4835f09de21e402f408d82161172018c54f02da03ec0188391011a48644bd40fb8d4a00c40d08391011a005c47b9003232a03ec838897a81f71a9401881a1087a1a941f98031806210f41c88435240e023400b86a50d2205e407d88f72006017a07dc031087a0e4421a9207011a05b42a786a50d2205e490c91732506017e7db8fb91f5e3e343e18f6c806303ec12c80fb07221b5c085854f02da017c90c9173011a1a74350859309aa094431a81d5026e00c45ac40fb82da017c2a792190d4a3d944508391240e02342ff869d0d421f8c453921922e61b5c0f783d710ca0e6c3b3865306fa093c15e82b101f61e0409b40fb89aa093c15e80a9968a2ee44df802b1775017e3528f6511420e440b685ff0dae005c2a7869d0d42169c47b8183014a027c0538d330a7203ec21d8bf10c3e017c054443b802e23dc0f581ef083718ac38e40fba09603ec8ca81ef1b9617521c8c5ff0dae005c3528fdf1fce4cbc2c18563086a06841f38532811b17fc00b854f0d3a1a9431584d5011a169c0c18d3308360fb41c88a79072607ac296441b8bfe18ac00b808d0a9e169c699869d03060f1435284d503420e4c08f895307210e4e08f8a78811b05b42ff80170a9e1a9490c91730726158c997841b1c5e02343fe441b8c6a1354315816d0a9e48648b980170832106c1cd843d069610ec3b8865506ca08ac0f782d0887717fc2b1854f0c56106426a816d243245cc20d839b087a005c2a785390d42111409b441ba3f60e3c6b082f112de307a20cc6a50db10e4e31a816d05be17fc2a7816d24321a941c9810b023e0b2445087e2872705b42a7862b244248648b986d70d421a9426a8419083600540228047083a0e4c09b838e883705b42a792190c5613543529221083216d48b986a1083607bc12c81630eb611147b2843d07320df41c782f115f630642528c1a883718ac26a897905a110662ff8017034238bc0468435024e335c3a987db0cad0cd611f83350f51105e275893c80e34a24664846f08f63192005c00b00e10fe60058d3a87df002c8bb43d5801651221e7c00b0e9906de00581b68797002c39843a780161b0a1c3c00b0ff107361a383f8836b189c31987ca835b4d3c62341879e0a0a3426f40ed8c0213b201ec03d01da1c0433784d30a9e005c310877f0dbd03b601e87010c5e19bc26980ed073635840a4c25b278903b62a783ed0c5616e201ec70104ba005c01e83ed23f621943ef93d9114e23349fd8148807b17a4380825d007a03b41f782b90c121122076cdd5058a0ae4250403d9862097427686470c9216ac057864b07360b1416791d11ac20a14135400b9bba379c005803d02a233fa01ec00b007a010427384e3070e1f54076403d9b5a002c0e6803d06f211fa01ec1cd007a10dc6f0855309d247ec2fd81871bd6371c7f983a6801734f41e781cd0796379c67f83871aa614fc01b83430f22200c3c787c1007a023c36084e5035a06d435c84e71bae106420b800b0a2248a42b7823720210f2e21a8d3c830f106c0e641838a9e1a842d384ef0a7100f60e6803d1a7a10ec6f0848106760f5468e84e509c6061c1e584b8807b379c01e8dd709020cec68e84e509c614fc30583d51bc2060c3c992628c1710b40e6403d9a3a120401e93f70f8a1e546f380ed1bb912062408ddd19fe0e346f34481879e36b42408ddc88ff11fc67f448199fe34f40e6847f8902106e2188dd6879f073421e8dac81db0e1c07641cd839a37ac11b8d5287971f943ca860a839b0f3c23f81cd1be234746e38dad0a920f2a1e7cde708fe07346f8853d1a3a371c67f83cf1bc210e42158d3d1bae354c6ee841b27f90f3e27284e3079e1f4c9fc447f9be211fc6d686d50d0d11fe6f3847f0f2a20a467f447f89ce138c3eb8ddd0cbe0e1c23f47d38f5a1f143f287d30972375c0c184331a790f2e1e5926927f10f5668e8de107aa36b2305c60b1aa507366a981cd0452360a0e6d19b04a637c42c9808f075a0734403807f10ca16146d690a30356501467f8d3d1aa6379c149814e900f1b0427481ad036a1ae427189ff2022332a0e6d19b075a023c2c986c109d213940d681b50d72208c0e683e7081a201c4fe9011198d208e129919a839b073426a85b6900f4f8434683ad0bce43dc69547fd92b64a5c117473f83ca4f1a0abc06503be1fb43f7873f0e56055c0d9850687ff01bc1ff47fb8b3643023f3c6e31ca11f8e00b82610f524a8a2f8c8ef094111c63f384708bab09842ea824c804b00942f8461f804a187a226c0250899072e01281ca8107009404143bf804a0efa058c02501610226012808883ab00940ea4153804a054a3e8c025119d1f1e0128a2e85af009416b47b9804a32da3d0c0251959065601281948f03009469f42d9804a0b6213bc02504ed131e01284c68eef00946a7475b804a209a399c025121d1c8e012883c8e27))) (q (q (ReplayFast.packedGroup 6 0x8c2f842a18d660a821ffc4db023e22821fac01703910066314801887af339c27e882f0fd22e9c5d78ac70fb24e321dec15902b607021ddc89f00b9006e1dd801b0779055e23c815725b10f3e34291ee879316dc01284db006236a408a4393876633ca1b6c38d0bdd01466b38828809f013c02883ce8247048c08f836d0723096c3a4436d82320db416493c486db35848fd8551141504661cd8347073615442db811904b616e4925874912560a5407841198252046400b839b0aa216dc12d92230cfa492c27685df05c21da2125c24b00b90d9e2d6833715f90d7e9f1845886b31bc43758cea86ab001434b850e84f309d46ad82788157037c03d80aa860f385c0c28e4485f716dc9e08c2f18550b6e697811481ef011c07b42a982d222ca0cdc1c503350036100800c84f71dcc1d3422383de2fc210fd23b22c907b611783ad12b506967e186951f8900c68b480310349059e0f6916b002e2b5c0b381a0843b00946ca41f7860e29920e4c16d153a043e0b685ba80bb07dc57a805d021e2c5c0e48b1b08da1d1a0fbc2bd159607dc9dc830b164107de58d821f04b226ac0878b1700ba0b2450984750445043e02e810f160a07dc58d821d02262bd20fbc27b04ba26ac0878b0500ba087457a81f706e2284a13dc21d15ea01740fb8a130de20784191810f160a11f42ae8b1c843b08740878b0500ba414458d81e70142087e12d8b1c843b09644d5410f80ba072458d810f15ea087432e8a12821f096c087421b8fce08ec771410f821e0b24509410f963a01740e48b1b021e26ac23d822283934f6c13d8b20821f043c58d810b1426017432e825915e9043e087825d163a0bfc5238b151642170c6fb410f8216284c12e8b1d00ba206440d87f10f164b0c58d90db0e124d5457a405d963e0aa40e4821f142611bc58b864b08f22c1402e8b1d09e6229416582c515ea086c8a6882f021e128c31683490891072615481c90e8e2bd216cc51d0a3e2102087c4a3021e176420f83630d09017612d805c83930b2c58f405d85522bd43a3805d162a173457a82a9163e0b3c509846f0d962c5c9eb8b0480bb09744d580bd05522bd437b87470e7e023c57a82a920c21e0c81e8b1f0e020aa445282cf142611bc58b864b119a07241fa805c85570ffc2d185a90bd21f8424542a996364f6c58f8b1b058a41441aa42238056088a14cc46d27a909ee828830515e9088e1278aba843b087410fc2cf163d087657a86f10cb2042c4d581e506461e243de839906a60d7410e8b151ba62c7210ecb1f0de2042c4d581e506461e243de835306ba2c54885889a83ef4c0458e86f1021626ac29a87850f0e20b440781f705fe2c14529856b0d7e19942828b210c2a0b0c56541f7821626ac58e85350f121ef40fb813f162a374c1948353160a0e5c4b594648437041415c82cb059e2b7457a8a1302620bec10d8a130c56123c37c93d9162e11bc24b8b1a84370b2c1aa405d8e02094c4228abb162a01748674209977e166c5dd41d5843e3d520dfc6f10e7d06364ab84b701fd00b6053809f0059047670782371c1500b62b1836d023a00b20c1c5470a261a4c2b6412792e6283c2358477195d03f621789fb270e281207dc18d0555028e0178ad308da2b3a02fc2970fa2329a026c259052e18ac08582d1054e03ec09386bb00fa037c07082a900be097406a804d0e22193434f84d106d648a4029894d1291013614b82a70c0a1ccc16d82a901aa08241e280a3084624a402681830c9a1a7c26892b906d503ee08582970c560b44154825d0c0a08244ad86a50d42153c34e82230f4243244bc897a80e31bf48a2405f852e181403886f90cde017c13c80fd00460b62038c297021618141688431086e0a9c02f900500ae1b14350807114f21cd4093895680e3042c1a5834701f601c417e877081f703ec39a812781c2037c16b86ba81f725ec07080df25261cca02fc2a705520a5c085805f0c5610c421b8251200a432453c80fb03921a0c49891050d7625ea07dc25d04c611841f6822312f5017e15382a9052e097421b834704a21c4423086ad0d0624c488286bb26d1007e318801f0c0a08243bf85ba803f136c315860501f6017c0d0829920064a0c21a90050342049c8b981d51c5e007c1319169041206fc8b981a109aa098410d853906ce0e4c39a41d58e6e0d620dfc209093a159410e853881f718140f79441052e45ac13d405f80be029c04f80fb22d218ac26a8209086210f42ac8f6516523fd453c851a836b3fac9ea40fba38a03ec02f83f104c2029c04f83c504c618ac26a8605041206d4017917309d60914842888d037e49cc30d8a41178106fe04f8209037d03ee02f83f104c2029c04f82630c0a08240da9173048a4214446826307e206d48b9824509d6027c10480fb037f2ef48ce85d32096131c22041b5a50641c4450824c81f70fc431584d522e649cc2c7861b086a0e6c53c81d080bf18ac26a805f22e651046de8047008a3d9445084af238a0e6c2208d6106fe074453c8289083e48340df405f8c0a0a5c27840258d4a1a8434e854f006207242769311004a068402f860525060cd48aa907704c1017e3528025034210d434e86a1006207242a784ed07921a9401281a100be18ac7ee84d508ca0e4c4bd405f8d4a009467b81a0804b1a743508031039213b42a793110d4a) (ReplayFast.packedGroup 6 0xb2c10681f905920af4158825904b60c9412783a104ee13ec24a838f09a202a20fcc20d05920af416585af03f60f1437f84d70ac207e42948495071e2f02106c6ff041a0fa415e82b50b4e47ec2a88017045e093c20c420d82da15448fd844683fb0a1439e419b8f660516686840c82470c940fe410f918a3c6c9c880a115dd03b63db86830e91026e26883ed045d02261278b4480331a7400c403d859e0b1415c862b142a005c0a284d5007a022444080ed09b6026a076d1fb0aa2136c0cd8d22811318ac49c8da8807b005c155803c80930b6c09181eb0bd203b4024885901110126024812305b60bb42f481eb10760dd4087922281db17a42f580ed024643bc0f582cf05860adc024825b041a3fd4a0f914f231e1cf47d08ca885db012483342db824609ae00b87ba81db048c16782c3004a03b48b2412382da0b0c1c8404984d63584024843d0aa20d4425f812284d705b408f825b05860c02132c63505f50926014876082b30d1c0ac41d789b24552097c6e503ae04bc23d861683b7076c2548d7a843f087c4f782590492327a10fcc9f043e092632e8c4c843f327c23d825b19464f543fa878b26aa3134127802b16dd081e2e186f32261032639a8dcb12ad015e0048fe3073609743438399040e1a9402b84610192096412e871103521a94230869d0ce20eb40268025021618d421e843105a24014176933312f604dc3b8420784ba3f8c2db41f9802e357a0e0c10b04ba24020c8c223005245520c6c2651851062e1e280af1449059e0f7816b0e2a00a40ce41598982505a0a2c62b0df2137433988912119050e085815b02b210a203dc2c300f5044626d86d881f347b4150407b8db243bc5d484db061631ba028c835128a11f40fc403d80624532014c111025244b400b811f00520a7c15c803d098e0e644bc8fa11c6a3d247dd837f00a20e9c21e8f8c807b00a415c8111032e04a4896811f05b6027c040807f08be00f41cd8d6106fe063410f8284807b10f421982850ee207da014c111023e04a41688029002e00f4263839901f100f601e807b00fe09842e892a281f3044408f812905a200f4014912d002e065c0c58191008a131c05682610ffe174412681c106f6050c10380f9013647ec9e28959046e3e9a04dcd61087e09ac0d18284805304440c8819722d604a400b818b023e01148ed816701361f243288029093a05141cc800904a210f4801862b08d2358439c403d8e0200f42e4924e83ef0e9c1ac411185960ac412d8191032e04a4896801703160444263809b013e01fc1d2824903ee173c1dd846128320a821d2c3c9054104461658191032e45ac8968017023e01141cc8259049235fc20586d7010221e4a02811112ad092616582b104b604a40c58327049e09241d29003116e0a84012916484930b2c1588191032e45ac094912d03160c9c12783bb12fa22dc12484a08777047c6ae8285071e34821d3cfbf051e3c8210fc025043d0d667908e351f723efc7db803510c10ce64a585170e2d006637c801885b3149416c41cb806e1b1a065c10b0395004e00980ca86231bd41ac42ef804a007a0dcc1c50371004600e8010844b011c112420d841a23fa16dc19108990b5e279833885a70c842a140b181624a3a125cc8d084906e60dc82d6840f081c3dc421d8a4623d2076c5ff01d907de0cf819d27f6500a04cc0990495072604b8099135d05c604990d3022742f48e140ff8d02130c43640dd8dd24e22039c073152203741828a6481bb03fc0898a8b00e62a4406e8a8d04b226542cd85c50a120be4a41821314aa495c1884113a1de01740398a9120a207da07fc24f145101ce9ed811305a62a2c0398a7502e2299406e8a8d01424fa45478a15166901ce0b8811300e603fc4b3407382262994039830300b905c631a8a3d02260bf45324141a2d210b4290411381ba058a07fc0dd01fe08749de40738012044c30884d51516037454680ff151e1bb443e831303d2418403987890f162a1c3f887bd0282189431890d5151205c454285c30802416432d8251074e28a4244915c82e30d7464c41418e8e2a2a089c25914c903fe315811310e1037612d8171151629943a381711516299483087890fe2037437b825d132a079416d80ff039213f443e84a30622107c1b191d502820f1c1a48637087d07260b88a8b14ca21f441784a303910b6e43e88cd0e0203742f68113822a0e6a06ec1711516299412e899510fa044c8308747105e1e244a184a30f7a501c325862d229a05048d38311083e46a466c80dd06a60e747598a84822705c45458a7514ca044c547417194ca0c0c383805c82830c441e791a6825b383411a92e6822b05c408a8141023215442dc85812496096c2f582db125a452c8d09257037204b216dc2db007a08ba16dc39909a60b6c10f844305de0adc22d42ef843e16041688d8f229e0b8417742db855e116c221829701e224b20b8c5511ff608bc2a883510026181c08ac55102e204548108ffb0775045620785b72442154416d843d02e2045216dc1710aa248842db840f022a009402e93f5113d045627c811482e3154498892210b6e103c29b848b085e0b6c325816302e20e62217cffb045d0eee0d083ba881f09542a8825900120134012840f13e1108e03f933e823b047411a860c8197008c03f80ca883344d48cc89f30d06)) (q (ReplayFast.packedGroup 6 0x31ac867903f05a504362ce810c8347042c12e8d98833b13042f34195953e41bc30c41938292062e21e800900320a84124895a83131a640d2416d8a763c9a0b2cc691491056e21c86ae82a710c478f40eb9c323a6c0a880191e4e3ca4075865f06aa10ac79140eb9d363c7c0758f208293006478082371f25050e1b9837c825b006470c82391c75046e57e81091751046631a8d9510bd0456014931a821f14bc300860524f104067c98e3b0d523c9a079c2a11b42256a078c0470159034631c89330c020b8a060c95723da1cd2052c017008e08aa03ec5c300f9026e2e2807d8dda1792010c02110324f7a037c4b32911015e00c9440809b12c47f6404b814e034c2eb821d0ece05941f2819c80931ba4258917c804b023c8814019809a01bc094801900de00941cd80c1003217a42f5806f0dba012c026802504a606848cd807d00921a3c66993848093012c00c85e9009a17ac03786dd00fa1b3c47e858104a606848cd8f65216e0b1413f80250736012492b809b19b2015c14e854f0b72451c1e283de813700642f485eb00de1b74157804b04ba50049228015271501f600c8253009a06848cd91a100fa012c012839b04b6247a03ec0251ac101be0128d61004a0064025839b0291013600c816d0099015e08091fd055e1072026c019004a0e6c12d8360804b012c2a88019009a0d1c925825d004a4fd4117404d803205b4024825d004a4fd412d8749058a014467a40258aa200642f5825b002e00948fd8049216e01348108439086610f409485a5120a152c0fb404d803205b498b924b045d012e0b68018804b00640b6802500960fa49118551002e19f4925811904e620048d087fc809700642f585510bd20fa4366825d0ab2011c0ca839927f606a2012c019023209cc2a882530bd2096c12e8017139a00940478559044a011c1f688a700fa4fec9118399022a16e433e849f06ee0d4ca0f914b009622c42b880bd02061ca43da910b0806101c1cf86b70e7e2d8a025cf5d04523c8a012c1190341006601280190736013402583c927e9012e00c839b0aa2111c012cfe3003301bc2a7804b23f600640c4822e8033012c343806f0e4610dc21e91fb0a9e015c0268017037a09f401286a104c21034811889f045e16141238537090a006437d8cf504960b5c6498b23135a0ca4586404b9ac201bc02b804d00960344052809a81a316dc01280ae814b01bc14d804d00ae153c31a8c2f250e20d40c987e28097013402b826100de005c052829b052e012c132854f0d4a10b494393190f45029602b806f013709f4012849880df026c02b804d00de1a1c8fd8551037a005c130840d014a08bc2c2853717220fa467a82b7059e449c0688c21113e00bc564847715a50346219815b09c21ddc0a981fc814b01bc8fd822f19ea01bc2a88057009a4a1c2c281bd04c2026c00b831f071e152c2198c208137015c03791fb037a0b0c162809b121608bc29b93810235026e03791fb19e901be6b080a501360b14161827f00ae06f4037810f01e603445e080f1089103ce1e285b701e6242c22484db023503ce1e280f2821f029404d82c50586015c0de806f021e0f1409680f3845e03cc9da412d921604a408dc303007d043e16282c301a2070c485830315be00fa078c90b060a0c0c56f84d716250346144890c814b026c02680571ac2029414a8029008a22d446d40a580ae01346b0827f04c208fc28c826f0162082c3aa921d1fe20292058cf211c323a6c7948f2506da3b82052cf911e82456c713409b837a013403785930136023c0428c211ac20e8a042c0290286021204dc04d00ae098404d822f025a16141238499023e0dbc461409b837a013402b812d09324f1401e837f05fa242c1d3406f80de0ae40de804d00ae34b4130809b27960adc5c882af0fa2048c10c80171ac20dfc61083a707a629e204dc2b705720abc22f8a791ac21b84654406f809a015c1308d2d279608642068017037a01bc04d86ab078a35845e080b105860b1414e80a514f102c624c919527890296068811a8137013402b8d2d27960984206806f043206f46b0809b052a0f8a04dc1a3260a0d5a037cb9100ae06f413f82850372068c61083a71fc20ef42a5806f185d015e02b91fb0aa20b2416581bd014a02c404d81f9004a1a9421e889f007d02c605280570aa203c40fc809b8b6e4a1c04d40a5849e015c16482bd05620b2c02681bd014a02c407881f9185e31da078c325049e015c8fd82bd056209f44bd836904ed02c60de804d05960af4164824f014a02c413e8025061200fa058d1fb0aa207e4505405785920af415882cb009a06f41278d6100ae07e461780a51a6e1512052c38f0151015e16580571ac2093c16482bd0562013413e8c61004a169c05283e7011608ba052c3f30afa02146048bf3026e157a02bc04d0b6e058c0fc80250d4a0b7c0c5404d8162002402680a5004a0952026c3ad0012013414b80570e460b841628259021606f4078404d80121c8c12c83ad04fa009402682e10f6d02c602b8259021606f400490f3016209543888025009a41f433780f19ef6043a058c0090a9e2cf412c810b0162169c02680171212106a058c0090a9e2cf48798259075a09f42d9829701e202c449541bd83f6132ca0d81fb084e132c28085030d9206f40f892a283f74f6c2db41f9a772) (ReplayFast.packedGroup 6 0x322067c67f023e1e7c04683ff262e066406780a70639035600481ef00f20c2c5dd812917e20be460e4009989201d40048c9b0082325463d84a5105d002600089eb189201e403a8c9b01aa0024047889704c241843c4872d2386321406982eb183a465407f82ef12c103fe8ca82ef0d5d0026624800918924e0417e8bba81ab328c1828c4880f300040208c9500f2328c33b807519361ba425189eb03ce035463d80ff288a510c642839d081a2dac05d80de81ff01d464d81e70362037e04b804881ab13645878079061e328a03cc07913d6136c587830303ed01e626d84d700ef0354057822a80eb01d403b8c4921de301a03bd437161e0c3c9dc8ca280eb4f6c651404180824dfc877889680a3006482e404180a231240208ca3099203fc587807186122eea020c04100a23124034c4c502cd01460288305194501461908c9b09861a043c68ca10cba29fc42c889680830c3c587400986062c3a000c00900ee037c70c80010cb2006406a8f251dc205b479080530ab60e3403440018002037c00c80510216035470c8f2700123c9412c8ee10b3a166c03b807500e20a7c1688041189a30fc88b81c280eb037c132404181aa006406f8f271dc23864792816d0d4e052412c82510012042c168829703da0a8403f828312a1000600c80df1e4e386409884f300a2042c06a80091e4a05b43a3882f20c209441c684a30f121e0c77087bd207a1a9c2ce814912a6112c0008151087a3a6a000c0d50032037c7938e1902da1a9c0a480510b3a01042ee810b000212b4039872115ee1c3c3cd83e123d63c548858079075601d412041318032037c792816d02623b847938e1900a2042c06a815315561674353856b00e605241a38a7c82a7006406f8f2700a2042c2ce815e8263037c00c805101aa002470c8f271e4a3b8429d859d0d4e04c40a481890662054a03bc22b00ee09ba098c0df00323c9c02893550f0a1df477087831e4a177470c80090dea0c4c0808f1f026236cc3b28797246610c40a44131826219041c385f90545062606f80191e4e09440208e191dc2014c792855b040214ec004832102161d4438f877904220a7c168827f05360a5c74d8ef305d64a2a020c5790af60102080c5f50bee0e1a070c28d1d9d037e11b80191c763f1c7a6818900320404115827f010a3b441438f7105263f2c7e38e3b006a035403880df053e0384653410180323ef400c81971da2040421e8008820300640804197803238ec01a8fc70a82082c3ae872501aa3ef40a8838d000106261c68fbc83070c3c68a416f832e3b420afd41d00e5050e1c68956822f006471d82371c3101c69488db280a30024128805100be1c4c6d0822a80bf0064150405b83721d22028c2590032016c03884cd00be08ac128801900b60a840048297116e057c06f816f05060abc03b810b00a2042c12e8d99022e0c4c0f0831106461e143c4877d105a050c0988257199a06da0a1c30315c1045e57f830f18e501c602f822b04ba094406f801900b60a840b7821300120a5c14182af021607047bd81a50c6a1d1c0d18c71018e2fea02fc22b0032016c150807f04a2002414b828312a20e6a02dc05b04ba0024115807701be038400c825101e60a847cd808b089e01fc8f6805f00e2045c4a89411026e51fc0f9405b82160b4412e8009045601dc06f80e100320944150805b00be07c202dc0df01c203cc15085270b12022c3e3805b03f504162a6835a800f001c078c0191f8e08dc79240eb9e4e25547e5400784a6001a03bc29b0109001e00c82a101d608ac00c8d05281247b44b18da1039e074c297851f04ba001c31c83791b42149c8f6807f052e11a470481c5084649c44708142800f08ac6d0801912c6074c682940904ba01fc124807701d615dc045800704aa09bc9cd875d0eb21e5c406810501e205245bb8bc3071638cc804410584aa00640b685db078a1684082814916ee40245e1410580320fac0c440eb8456006403f89631b423414a0481d30aee022c12e824900ee001c12a801902da09742ed826f2736155c3aa875d0eae3d147538e1d0f821e5c40192c10ade052428880f107d60f147a581831a8e3d3c2188f4680ef09fc7cd8c20800f001c115404184963b9a003c265000e3a6c02280192776097401480850ec202bc45a829b05ca22ac7f1833e800f3864082827301d60524020832b04ca023c00c816d0bb63b8410080531056001c720942d18f2072c098823f07f2201433d808b01ce1c6403b8ee681d710dc61080eb1e4109ce13282730292010400c816d06861e4440185db04f909ce791827308623c8c12a825d01ee3c541e6857904ca00640b685db1e3e09dc16e85a084fb50b477042779012202c3e08803109a351a139c26504aa00640b6825d0bb63ca413b814901ee09cc78a42779e5204140208c21067109ce3498579079a16844058803069e142a132ce19071a3c8212ac0191e4e08ac00c8fbd1c7600641c680350a82176c7a6855704aa09fc0428ed084ab0e340a88c7882db15040b6424b81163c52123ca811f7908ae00c895a844b05ac18c83b90376447a106c095232107f60ec81e515e507ee7d086a31c5a0e0471c41f991e6272a0fbc259189107c609b8bba8387311c5fa8c4b018e298a0dec8f10d35046e08d8a6c837303b445141a985fa20c20d2cb7d1996)))) (q (q (q (ReplayFast.packedGroup 6 0x50438191d125da01da0a0c29b173e28e40038bab06ce2ebc37381571751016e003826080672e8c0178141006628e402d829b00323ef41688e35053e3c847dd8f4900c60acc6d9405b88f611d45d482ff174900ce0a08007175600bc376804b158e016c0bb8ba908da2e941ae813f28ca21dc2098ba709520a2c87f803280b7016c0a042279a164a6c35f822680b7012c563800717560a1c1b985c51686016c8ce437397520a6c0258ac703b2001c5d58a4b06e63f8c5d04373800e16745d54287800e2eac82386fd00323ef42cd8bae828300bc0038bab05362e7c1198141147108ce2b586ed08fa08cc40d883327d6294a119c72f0e86141c0d9913e828300bc5cf814102ef05dca408ba082ef012c0b0c3c5039105060038bab02ee2ea2025d0ef0095046e209841f237e2e92019c007158e2e9c0b0801905362e84348809517560834379932906ce00bc08d8033171604fc1ae814108c500ce5d0829b158e02545d3816117561bcc994811b0966076482c87ed105a1df45d2846d03aa00cc5d2863d029a19ac333853d050e0adc3b1411b82362b1a03bc077053501ee1068ba1174e2eac5d7807b12ea2d0a03dc29b061e2b1c04b82330c8a01ec0ef8a38841b2e8414d8bab174e2e8c1e187b5102208341c18bae841b0a6c5d38bab17422e8c1e187b50fd236345d487bf0e5e13541068ac6844305e405740bf817a3512025c6d909b61144251808f02762e7c08f81eb17520cfc14d8baf22761fbc395913d23862d0c5d1800700962eac04e81bd0c22128c5d4833f22761fac3d987e90fb20a6c26284d9174e2e8406f859f03620f7405f90ba83032e7c5d48367005e0cfc0508baa80872eac0bc8043173e016e0bc837306a62b1c19f8ba900320a6c049811317460d745d28181005e18ac02d41138226374a0c0c46d0c7a11640d981b480872b1c1a98ba917560a6c19f8019031a0d9c017804308ee4bc42b580650cc61afc51c8611012606d40d9822108b2128c2548ba5211a0602110cba9067e184400c810d10be2e820c6c373158d060697e8ba6823713cc1ba87b7053601dc08d8bab053628e4341801909ae25b4017847b1eaa1fa43da8221174e12a437981810d5e18c431281c72912444c5d180b5031a2e7a110c29b0982437c2f3822117450dd61b98109118d0dce1878bae86df1af48c9436d83a62b540158ab486cf18ac00c8870841b076410641e58a921872026c6e9009901060f2804083f7147c0fd435b803236e218fc01927790b9600c933a8523006497c40ff803203fa145c0fb07ad0a1e145829084b7006445c416384b6058a033c38900cd02661e2809883f714bc1b34177867e028209dc45106f2047c7fa941f02760c7c6b081fb008e05da142d06509f5080655882f914b906d60da948a81f70b942d680fb06b502260158088839302bc11541b78ad642fa08ac1c900ba024c100410b84fa46c414340f5850a308407a811481f707940db401f8c6a089400f40d585e2296a00fc0af0a1a02bc00c801f08be0354057862b00520c6400c82d1064a0c9c0b38163014a162c07d40018002042a112c001257901d6000807481ff000407f4017802e08920fcc00103f109260008248838f00040e34369802e163208cc001023102a600080a882470004091403d800200f20e4c00103910266000809886cf005c1c943618002108a1adc00106cd03de00080f6805b005c01642ef80020bba00fc001003d0d6600087e2831b005c0c6435580024cfa1a8c0010d69040e0008102869f00044404345800233a21a1c001143903f600080fc867f00041a24339802e1dd217ac00105e9033600b80cc866f005c2bf4331802e1b42195c0171a650ca6000857c8647000445e431f802e1dea18ec017125d0c6600088a6862300046584301802e21aa17dc0011b790bb600b887485cb000419b42e3802e2052170c0011ba90b7e00093ca85bb005c3ee42db80022e6a16bc017077102ce00b80b2815b000405640af800202ba130c00104c10b4e000884e857f000442542b580022672155c00113750a8e00089ce853700044de4293800226fa143c00113710a0e00089c484fb00044e442778002262a139c00113a909b600089d284cb00044c7425d8002268a12cc0011365095e00089b684ab00044cb425380022682128c00113ad092e00089ee848300044c9421f8002279a108c00113c5082e00089e8840300044fc41fd8002270a0fbc001139507ce00089ec83e300044c441ed800226d20edc0011381074e00089a4839f00044cd41cb800226320e2c001133d07060008a06837300044c341b7800226b20d2c0011351068e0008990833300044ee4197800226c20c4c00113b1061e00089de82db00044e3415f800226620a9c1511c1504c61ae91a8825f0a5c6474009800e0022085c261044647b206ac3f504ba4af2067c68d04d903261e092c280f31e743f94075935227a40ed89e680e3329410f8a828083079c0fe90ef188d00260208b0f00e20104587800900f201d464d801905820afc15691c5194229fc5fe812f1945010600480790082064460e4041819231ec00480790082033c0d080d50dfe0af42c58bbb0032061c8f086ae81ab0be465140cf82520bc45dd40c9801207bc03c8075002e1ebc06a8ca3007a015c00c92f90cfe033c53f92c90032) (ReplayFast.packedGroup 6 0xa6e1278b4884fb093c5a94233849e2ad20efd45302da10245e741a98cb20164286838e824b049400b830315a60c141758beb172e04b626d80fe824b04b4092827d05920b2c1278a43005e2d340ef86ed23ca4504408808f207a44e4117412d825a04942ce8bc7068e0e6c096cbb9024a09f409682c90596290c119802e825b06a4092827d002e04b42e541a9977209f40328a430592005c09d81a88517093c00b4079a7ae210c16c82dc80bb01e402e4287a2b6014c469424b849608bc130d00701fe41c2125c0f7073503ae7a680eb1a3e3f1a0bfc17f020908c637991128443011c1aa81eb05d905fe1518beb21062f520bdc0d701b20e2405c8846821301c4035c59b0011013e40b87990e4e04240bf817b2596013c035420f847e016a038c20d106a01c48778c9e841b01c48288c9e80e301c4165807104130b149e2407184122dbc038824f189901c665284f300e21d1c2f1813f06063fd458942098012092c0f385c50412313490a82312319082627982c900e1080632581f9814e027c1b441f78986136c90680af0d4a4da2003c00704010786003836c8003001c00041d9800e07e208cc007023102a600380a8838f001c104408d800e02320ddc00706b106be003834e834f001c46a418d800e4b220c4c007056906060038ad482ef001c52e4171800e2d3a0aac0071461051e0038bd08287001c54a4141800e2aa2098c00703ed04ae0038a44824b001c5f3411b800e286a083c007170504160038bee8207001c55140e7800e29ba06dc007167d03260038bc8818f001c55840c5800e31ca05fc007170902ce0038be0813b2efc1a38bcc812b02cc2c88bd281230a047b9407b8442041203cc30f06122f3203bc36112ad01be0a1836a80db04741c6873480c718ac062404b86ce1d22021c1e125d6010c108856b08fa1232021c371060a321c02184d506062c1a021c65d190500ce02382fa8023001c0088c5518ae1bcc0c481e7006634d49c9804300c613f442a87f50362012a031c64b229a01dc62a84a3090e0c6c030c5d9083e220c344836305c500ce62a8c570de606240f384ff0fde1fd4395806118b201bc0d880db00f200ca030c06100e6062462a81e7013a01e4064406180323ef2021c07302a231549c9864b00ee453462d8c57031202740e480430e5e012c0d8806102060d4c0478397284a01b41a5842b086606ec0a3830080c3192c62a86f300ee00640c4812b189e0d7498e839708663b0a021cc550de6062403b81e70fea206c8e593df18a604c46274033813a316c0c4807318ae31540f38d4914961fb43f787f50d7e17043be872b00de06c40818091035e062403180610066315462b86f3124249fc073820f054a010a03cc367031201e4048807300c6018462a8c570de6079c48e892118b234d496182270fda159c2b4882d00f631446bb8d8902aa349c04a859528e101ee0398c55031201dc62c92c30fd21ed462b807b072a374a03dc07700662d849e88c4e80f30624039806300c2315462b86f303ce01ec62c8d35036a071c11381b3016e01e493f409580e6315403b8c5925861fb43e68379123a24844888c510fe6190c6bb407980e6315403b8c5925861fb43e68c4f06f224744908095055e439400b8911020e01e204acc5900e631545fb80c705a101ee62a8c570de606240f3807b09fe06d43fa81b100dd01ee3a093928023315c0088c5b02220722008c2cf18b2062462a81e70b360c3c02e850d28aa0adca388bf711b20b0c0084077831230fc03b807b00ca0b3c039407b800e01dc1b38019013a38ea03bc18918aa30fc62c81e7000e028462b406f8096315c00c836718b6166c7de404b80e600cc5b0818918aa079c69a939308f2192c61f804b017a313c1ae8eeb2352483467d404b87aa010e15c8bf6806708fc13040178066010c5d78017158e012c5d4800700220064037834705362eac0b8839d28fd01be5d4829b002e2b1c0ec8007175600442e180bd173e06045d784b526e6344c1c28854809700cc021911d175d010e00b830f158d00ce14d8017158e0764008800717562e8404a803327b602fc5d74033802e2b1c14d8ba1012a00440038bab017a2ea4379806e802f00640038bab00662ebc03d807723a22ea400b8ba10b3212c47e1401780ee47445d48033175e0a6c0258a3903be00440038bab0b86046c0d38017174a11bc021929a823701dc8e88ba900662ebc14d804b1472077c00880071756170c3fd407780220ff4003802f00ee046c897820c823701ec03b804b147200440038bab053642dc36290f723ae0e7408d87cf21a501ee00883fd000e1364262820c80ef001c5d580110b8600cc5d7804b14722ea496180438fde203c6fb40338536012c51c81df002200640038bab09aa136c5d481810de600cc017847b040e51c40e3839d07a2023c2028ba08067123c4b64011974600cc00891d100ee14c4008c05b067e2ea40a080071756175c0698043158e012c51c807b27ae46740089415081a2e941a983b5076604cc237929b0fda1f3422a8413024a1364171844280f7010c563804b147205041bc8659000e01ec5d7862b0df20d6c16f407b97420a6c04b80071756167419f8ba90d2221bc02684b10aea01ec3f58063021a17043b691510ed2183c11e4043800e010c8ce414186ce0504025818c8283)) (q (ReplayFast.packedGroup 6 0x941b3877121fe02a203ec24f169501de0128367005e049432e8017006201843b8802b00b2167424993d50fde203c3958019040e470c03e839d011e07340444061806e00c40128367005e01642ce812500c24f5401587ef0e5601dc032865d002e124c03c946d053501e6127801901520d740fd80f280ef00ac0f3802f144201dc51f93d1014228ea03bd3d50fde1caca364061806200941b380590b3a0e3c7f1893a806f00c40128367005e01642ce8125006e0e3c520847b127609dc0f390ff04ee0d4c1ae8bcb147d00de018802506ce00bc092803704ee197408582b1002d00de0128367005e049400c824703a900c60308037006205340128367005e01642ce8597024a006403c824703aa06d405c873500ee097c0a44079804a01e403080311fc60d9c00c873d027e135c42f916920d2234421a81f502b901e60e480618222009201bc02500b216740ed803703a6137436c403786060b2400b4031804a0d9c0178125006e00c40e981dd014100c602c859d006e076c0128367005e15ac00c84dd006203fc08f81a104c60aac175895f002e1bfc20b4037824a00941b3802f08ee15ac0f38226804b016404e812505464cb40128037038e04ec0e382a30de6292411d9112806f02741518059265a00942ce8597024a00641bc84d9068e01841fd919f0292023c19e878f006e1b640928a4902ca11ec03c802e806f23a447282a327aa00ac0da87ef16a602dc05c872b043a035c07280370e19018604e8bd500c2027415180bd00b24cb401284d9024a00648e181b50e521ed436c90d3149205941ce847b080a080401740618476016604a84a30146026436c8125013a028c151806103ce51c45ea8a4b0d7e00ac5a98a4900b24f445ee813306bd0186051809d1492025404c80590946049400c847b02ca00bc32581210c960182090c4ab068e07e41fd40a386ce006404a84a322d20164092812109ea053c00b805b242a41842e187890fe21cb40ba86d9024a0d9c0c783030145063e3798b8b10ae077c5664175805e049423d8a4127a228fa0a7c095094604841b3802f024a11ec00c824f0592510413b8a21042a1422090c095094600643578611024a04840a7816d8e8e005a0a7c24f059209645fc827682430d9c01781e702d9016604a84a3024a006409083670d5e45a40178611029e0a4c0f3805902db3d5452587ed0d7e20b46b84059805e049402c838f20d2107c5db84a903522b220a7c367005e15ac23b86690bc1048604a8099013a01c409286f3054604ec0ab8a488133027415180250241025604e81250de602640f390b922a602541b38b53049e20bc00b4095812a049404c81e70de642e48a9802f02ce2d141278356812b049404c90b90fea1e2c0f386f322a6025400c9061002e06742494099812a027400c82a303b6135c7e14095813a049400782a306ce00bc04a808f0132053c94285c504b2093c1a2414f88f6114413b4095824a027400782a306ce00bc0b38293078a00640a7841302da11ec1a18277212a41a4a32866d0dae14848b4835d03ee18c41128095086e096a0b6c125013a003c94284f70b8617143f581fd033609620b3c477036d053e04e8125001e0a8c1b3802f029e05b40b381d3049605d4942847b0686143413b4175824a16f42e185c503fa0964069841106a60d74141834308a613da0b3c36f1091053e04e8125001e0a8c1e2801901de02bc2618e9281df092c7ef400f8de6079c85c94831f0a025c7f687ed0fd21fac3fa91530d7e1af42e185c10b7e52243ec876d0f6606c40d980b70172000c1ed83dd065e0e2c29f80ef029e12441d78bc50f621c6c065874f04d2003c2fe414f90c61e9c1d740ef83fe080c11e400f8a7e0e2c197814f0ebe032c97b823d04060b540078167075e1eb43cd881d0f1e07942e380ee82cf124420a881f03c9053e3d88825075e079424840cb8ed61d7c10b92f70479027609286f30b36027406581e702ea059c85c94831f0a06f43f5915305f216fc29e876d0f66124c04b804d01be0f7405b80030716063c0a7823c831f0ea410b41678d22128c09081670955032e0658175860a005a065c125013a076c0ba830f03a608cc13b86d9059a0d0c065818f08a1032e8b080cb0da508ce092809d03b605d4258859b029a078c23d8311037a00bc308870527b105d6258859b250a171413e409d8b360c3c3488019013a0be411981d3055605a47de8125003205d413b831108f600bc100874482eb13640ba409d824a0c3c348809d03a60a4c145826b04ed0a2e2cd81e308f231f413ec259060a0a2a119c0190b3602740cec379078a0d1c0a4922d1e4d05fe2cd8fc6813b166c0128125060a005c0bf82cb005e0e3c04e80890d2e198a044c125005e0e3c2b5808882ff166c182801705f2049408f809d0946129c0ba822302d62e5204ec01909b23f0a012c12503ce006404e8ad90b3605fc0ce84a304662b3415d802505cd08ce092809d15b205fc0ce84a321be0be4562419d95b21bcc0f390b90ff6454c2e18ab521ce2b320bfc09d15b2049437981e715a2472c8a982330e9102760928093061e02745f283030952005c6fe827c813b027418783b102fe06745ce417f813a0c3c88c90e716a50276092830f01261bcc1e28bd502fe02f48ba91c302262f8c0e38353013a0e5a14fc24f04b1) (ReplayFast.packedGroup 6 0x364a44835325e61ca443b8d6b0f6a0e1c622848921e901f60479127064501e69ed8c4704a200242958111064501969ed8009003209446208c47040e02f41ce81b5011e0c8c26e83f680b3006408e8039050e1b8c10d40258456023c02c8367004a0b2c16782c50016012c17e830b23a229cc0628187046231ba02cc05900f2009409d82c300f9016603c8025022e0164044806503320c140e0408994e20c14559405980b2009408b807900322bbc84384db00ca00bc13940838032146a02cc0790032016442f831f0391016602c863500fb002c03dc2fd06122c0203cc07b004a093c15e82b1001601f41158027065201e413a889880fb006402f806c80f7009400c807b005201b6036895c80f70af4005824f064a006401e807b23da01e4116895f051a3ce203dc3bf045d01e600c91ed00dd00f60138514804b00f403c9051004901e601293db00f601c201ec02520a20b149ed93c4804b009403c803d0596082203cc02505960b140254025804a01e4251807d115e1a0400c91c520ba126203ec02500f2128c00c80ff005e307a012c071004a0af403dc30518950096012807080f332740f981e700121bcc85c915316da093c4178c4a80ef414402d4061800601ca02fc2bd0109009e02f816905620af4127832708d2018417084a1262a009a030c02909b2088a02fc24f015e109c15e82c900160b2c02480af0612017c185819680bf0c2402f830b15862cec01580da80bf3f8c01f405985de4652024c0190d06089482e400f801e005a000c049049e0002024c00300e6006426c83fb0676064c98b4001800601cc00c84d900020fc4045805e8003000c039801909b20cec0c980010541003e51a910f14c1001e0018073001e046c26c8049018e0c1407380c70616001c154800a8093000c039800f0236136400c80ff02ee00be17891c50015003e00c830301ce0c3c02480c68007000c01780c7001e050402c84a30966129408d810301fe13240bb82eb01cd0166001802f018e003c0a0816109b620bc07f80e702ee015615e82f10015012618482f7001605dc022c63528b100be00b8003001e05040f3809701ba12c42cf80490fd602ec05e87b302aa05140a1400f80064f6c0639051060a039a001c1610006003c017812d21de29b41828aac805f003c001802f27b64e74536402f94a2003e00786ed0b3a005c01b802f27b60114530804d049e28d2026d1e50ede3ea2022c02f099e0642017c03700062ab437f802f232a0bbc1ad402f8006035401840218dce1674010400f8006003c165802f006f0c2c018c2bd0015003e001800f005e0d9c8e88aac805f2acc9ed8aaa801f003c1828a70801f000c18291d114d9000e00b8097002e079c2ce82c7001e06bc51980030142289a001c0170b3a0b1c007816100b600bc51a81af14660ac4511863f057a002c43488670de60de40778a2d094a36347f694890fda02dc05c80030efa04d40be402f802e1674163886910ce079c06e84b10616037c3fd804d037a1fac086800b016e17042df853d0eda0be416080cb1466184c3a8400f82c2005c0f3802f006e0de4007803101b9003e0b0802f006e005c115859d22ea006454c80ef152600a42528f271da20a3400740378b3a005c8ba81e714ee093c5338305153200f40508a96806316743f7880f0bc21fac3d9822b02f200640f384b1061606f47e183dd0a7a1d2c0b7402f8b3a0f142eb8019045610349fd80f7015a38ec0a480451e4e3b4403d8fbc802f005c0e4802f0346005c18181b8805f005c0dc8019061e094c26b944105ee099200bc017001600bc12984db01fe0bc4132402f802e0096185800a802f0af40d18017060a094a00bc0170c6a0b9200bd0ef0032005c9d58252802f04a40c48073039e1bcc2ce84b1060a068c0f782c1038a059c12082f904ca0ab40b482230a2a072c26282e106320c5431f815f0d1619dc1f785c30b8a09540f88eeb01a60d740a582048017009400b905100150096190800b27b643bc3a4400b824a002c0128017006219740178367060a0412018c025002e002c0188303030100c6005812b004a049416780170a1a069c3a34025801604c4092824f02e20b2c01780250192025c01b82c902550096127800b004a02340954025824a0b2c017800b0262093c0b88025006200de0f39197258500c604781d903de1374041822e804b0b2c017812508f61bbc127800b026205c405d81e7020a0c3c31d92c303c200243f487ef03de40f439580d9011e00940a390cf042608ba012c00b024a00640ac874509b2467c059809f22d6033425388e10d61002e092802506ce00bc018806104ee197400b829f001600941b3802f024a00c4030827725861fbc40787e90f6a40f432e801708f6078c02c859d03b60c5c2e28a5300f207f488590cf0486030c99182130ae60f2c2f982aa801700941b3802f024a00c4030827725861fbc40787e90f6a40f43f687cd0fe2197400b847b00b216740ed82d3057e00dc2ca85970de60a0c17a81330c7a4ba402a824f04b20c5c2e2809b0016294c08085670cea1fdc19682910f56433c061915d03a6204c9014061806200941b3812500c21dc401580771442093c0b64077824a00c4012836700c21dc49ea87ed0f9a00ac01b802f00b21674032865d002e124c03b829b00fa4ba41a9919d0062))) (q (q (ReplayFast.packedGroup 6 0xa040098235046e39d2008c0190016004401391ed002d00460058013051a004200bc28d0459001e0108017005e10f400580131c4a3044011802b071a00d402d823f050e0534003402f802e10f400580131c4a3044011838d00b608fc02c815100230a04008402b80260a342d8402380260a341408e12802f005c00540218736019a00bc013051e0242009c0170046017c00980210016009461040238026005c01580210862154c023800b087a008c15382b9056e401409793db05de048c36d83c512a60742011c0130056008421e801726ce008c110800700b500ae00980210676064c0154017805e00840098017004b00642a982cb056204bc8fa84372881005e010802f002610f400580e1005e008400b8013086e10f40d08748802f004c017843d004210dc0d0801927b6009415b812300b6005c9b44025805e18ac0098021087a0b440a68043004a016a017c021005e0064043402f851e002a015cc13001500860098021057a016c14a82c3000f00640238009068e018417d8006804309fc00c8295052e0af401c805b08e208fc3aa8ff112ba04748ad86e2802f09143e8401380260e6c0044013803201d40058017051e004c8018085010d005e03a800b0032004c02d828d182647d40138235046e393a009c2b100b5003e1a380ae800f255c1b581510459000e0338009009203e2000c2c9001e000c00c80610002004c0038a188027006415e84dd0016510406a400780c2006401880210c9e296a000c007002e018437f803100de1bcc01591532172128ca208063002611b4000802f2232296452b8885083e0edc1b1831c805f51040178a0c8027001c00b803114be443c11d804c801f000c16482cb000e005c0308031002601bc379802b22a642e401b81950002287c50b80930c36003a01bc017000e00c4379806f22a642e40158061061e00040c18a010c36285a009c0070b8a005c05d8061155a2aac373859b0562293c31f801314b6009c0eb8bdb1431000e01b88ed000500de3848427208e01ca018c07700b60b2c01e8031006d00f603f8b6500aa006401e8abf06120c3c00582cb008a01e201ec07f16ca015401381ef007a05a40cf812909b6002c1858b80806f2dfc028803680f32e0401bc079006d015602a805b035e2d7403d807920a22d6a03dc1af16ba4f6c03e8b5a806f00dc5c34071803210f40ad405180b60b2403e807f00e2041c5198b670de601ec560815716da4f6c00c84db063e03fc028863101820cc4483407b80f601fc03e82bd16cd01fe190805a80fb00c402d4079806201c401b8b69017e099c01b803116d2197451a846d16f20b0c09f800b1fea4d1a018c037006201e41648a3480f300c401b80710dde079c23d92c30fda0af400592c505622d5a018c03100fe01e418482b100f901e623d801900f101fe18482c90002282203ed2c7156d01c60f6803704ae01d402d8071003201e412e807b8612002a03cc4db00ae030203ac2bd00b501c623d82c9002d00de01b805a80df079c0f1801680db0cac23340678012016a032c12f01a1010e0c582c30016010c027c1d1071a38541468e1880873b3c1468f24808303ec03d82fd15e20c249568af8804b08fc02c4021802e446400340138b8a0c5c373867904f63ea2004c0091ac203c400480130042478421e80250ad6196400c806f00fe0d84110912f000e06340414021803201b2009c009003201b40098009047e00647938229004201bc7b340218032092407581168027002411b8013049202c2009c01900de257a008c0191d6e3a5c11c8e4a8013093c008801300420bf4005830500e2010400480191f7a009400c8d410cbe18d47e540218022009432c801900424f6c7de81ad12160b0c28684988043004c008800900e220d40218c45009e44bc61f897500423102027c0710086311433b80410012009400c8c4718ba020c0bf865f0d35010e41a93c5123e009432c8173019e21640e1401384a2004c10593db060a01c2009c251002200248308787101e12f41088cfb01a60c0c18282eb034a01c41368261043206aa008c23b02124f6c004859d004a196400984d70021004e486822b024e0a2428680ae8023004408493db004a0024376801900f208ac02783f10676064c03280410a6a446c3c48c8300861fc414c8a770442320409f8013084236dc19a4065804a196410587470cba0d4400b866d069a0cd40098220809f04249ed80790456004418980250cb20024376804f01fe029c032820b042209b40f490610e8e170c199878306a2196c03392db043d019e0b582d680cb04249ed802500121bb4020853522361e24641872d00c9013e08493db00f208ac07b81490102004418980090b3a165c2cd80250cb21bb407d82db25d61e243f8872d00ea120c027907100ce446c0328c8280cf082c3a3861b06a1013e13783410f2a1f943cc872700321ac44ab822d06d612ec027817b00cd01d6012858724e601d412680b5037d01e6008810919f6103413080790606069203cc00902124f6c13080fb25d61e2439680250cc201962ce82670cba522c2e5822b017203dc1748148802304249ed80090b3a08fc0088c4700ca33ec20690e704c2311457984a904560f947f2406584a201049ed8c47004a002437686591882019405e85c3035a11b448584d7027e01e432d807d0226) (ReplayFast.packedGroup 4 0x93c000800700160e6c164827f01d200940078d9a8017002412780010596001c005839a801f0014009800e8017002c03881368017001413f800b087a10e41a38bad1042017407e8a03012e1c2a005c27f229e38942a9800f0c720d1c21b8115021e208423d82f280130e6c004800700e22462004c39b000e09fc00484310c22002c025874905a24f6c80280408017001c13f82b7059e419c004855308620bf407680650f6e4f6c142907d15e20d849b38015003a0d1c21b833908ae408a004c0050161001e00582bd00160b1402d8007052a00241158249005202bc08c892b0aaa09c2003c0070021003e002800e8027047411d89da8023016c002800906f208fc1378e191e4a0a1c770400f82a63922003c005128e3862002c00f000e001413f8d612439003e0a48005800e0064009822b002e0014007824906d5003e00782371c8d003e003827f0026150411b8e23060e2c22002c00704560af40078013000e005c00282bd003209fc11b8f531fa63f5476e805302a20614071837900cd0016003822b057a003c00c800704fe4bdc3ae8725046e1cec3aa8ff1057a00841c6801102a200141ec8f50801f00a4007806680431504765800704fe004c7dc8f6d030a461a00bc43708720a72008cea9041e456a003c007049e00640058011010a)) (q (ReplayFast.packedGroup 3 0x64c0278f248013019c000c001001e00340148009064a0e6c1a383190149002600680070012002a006c001001a33dc43f81a0801b00040078069064a001c008839b000a0d1c1a584330872126c2398fdd00760d9400d8ee11e4e3c947948f1f1e46003478a401184fe14548d7914f056209d2007c39b04560024003827f001e10dc07a400f80020d241158047068e0bec0148009000e3d94055800f0016188c0dd400f805209fc09b800b05de0cda005c27f01e900260008007023e07ac0ae826b027204f400486d910fe09fc2a2914f006609e2004c4510003001c13f8009056200040428027065209d409b40018012) (q (ReplayFast.packedGroup 2 0x1abc33f893101824da453c80290c620c7400f8f65005a01b2002c00700020024185820c80070024002800302c2135c0b1400380120014000905d00ae093c498800326d1001600482cb000a0024000820d001e003400380111e620c3401f401180d60832007c2c90011003682880088017001c00292e70676) (ReplayFast.packedGroup 0 0x32002c00080090006001412782c909b60d9c9ed905d00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28980 : (runProg 6 (evenMask 217) (s28980,get4 s28980 0) p28980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h84 h86 h88 h92 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4894,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u40 40),Z5622,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),(R Z6684 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1293 30),Z5019,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2264 u42 42),Z5762,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3153 127),Z7007,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1513 30),Z5146,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6004 u40 40) u68 68) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u30 Z688 30),Z4726,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1826,Z5505,Z1826,Z1826⟩,⟨(R u113 Z2731 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),Z4952,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2112 106),Z5671,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,(R Z6791 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨Z2347,Z5786,Z2347,Z2347⟩,⟨Z3214,(R (R Z7050 u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z500 106),Z4519,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1606,Z5164,Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z6080,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z722 u94 94),Z4750,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1874,Z5533,Z1874,Z1874⟩,⟨Z2774,Z6436,Z2774,Z2774⟩,⟨Z3649,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),Z4973,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5709,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4348,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1433 92),Z5100,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u106 Z2379 106),Z5814,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3244 63),Z7135,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4576,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,Z5192,Z1735,Z1735⟩,⟨(R u49 Z2545 49),Z6148,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),Z4817,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1922,Z5551,Z1922,Z1922⟩,⟨(R u63 Z2811 63),Z6572,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,Z4046,Z146,Z146⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5001,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2236 u108 108),Z5739,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3088,(R Z6915 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z393 88),Z4414,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1495 u94 94),Z5124,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4678,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,Z5455,Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R Z6236 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7472 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z4859,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1957,Z5578,Z1957,Z1957⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6639 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4906,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z5653,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6713 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,Z5024,Z1297,Z1297⟩,⟨Z2303,Z5774,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4490,Z471,Z471⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5151,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6028 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z7255 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z693,Z4736,Z693,Z693⟩,⟨Z1833,Z5510,Z1833,Z1833⟩,⟨(R u113 Z2739 113),Z6336,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R (R Z7741 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z4957,(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z2135,Z5679,Z2135,Z2135⟩,⟨Z3002,(R (R Z6843 u68 68) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 Z1371 92),Z5051,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2352,Z5792,Z2352,Z2352⟩,⟨(R Z3225 u94 94),(R Z7066 u83 83),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u106 Z504 106),Z4534,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1659,Z5179,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6096,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4758,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,Z5538,Z1893,Z1893⟩,⟨Z2790,Z6540,Z2790,Z2790⟩,⟨Z3663,(R (R Z7788 u108 108) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1165 88),Z4978,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5714,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6884 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4370,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5105,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2384,Z5830,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7150,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4588,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z1752 106),Z5423,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),Z4822,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1930,Z5556,Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R (R Z6604 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4063,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z2241,Z5746,Z2241,Z2241⟩,⟨(R Z3095 u28 28),Z6933,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u1 Z414 1),Z4419,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1501 30),Z5130,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5871,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7197 u82 82) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4688,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5463,Z1808,Z1808⟩,⟨Z2658,(R Z6264 u83 83),Z2658,Z2658⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z768 15),Z4864,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1967,Z5582,Z1967,Z1967⟩,⟨(R u88 Z2889 88),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),Z4911,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨Z2965,(R (R Z6731 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z250 22),Z4116,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u30 Z1307 30),Z5028,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2318,Z5778,Z2318,Z2318⟩,⟨Z3177,(R Z7029 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u42 42),Z4502,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1553,Z5155,Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6044,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z7259 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z708,Z4740,Z708,Z708⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5523,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2750,Z6412,Z2750,Z2750⟩,⟨Z3633,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4963,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R u106 Z2170 106),Z5694,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),(R Z6854 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z298 u86 86),Z4186,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5055,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2362,Z5806,Z2362,Z2362⟩,⟨(R Z3229 u94 94),Z7101,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4550,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6108 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3403,(R (R Z7285 u82 82) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,Z5542,Z1899,Z1899⟩,⟨Z2800,Z6548,Z2800,Z2800⟩,⟨Z3670,(R (R Z7799 u40 40) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4000,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4991,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2198,Z5719,Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4384,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1443 92),Z5110,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2388,Z5855,Z2388,Z2388⟩,⟨(R u127 Z3254 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z580,Z4608,Z580,Z580⟩,⟨Z1761,Z5429,Z1761,Z1761⟩,⟨(R u113 Z2573 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R Z7393 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z4829,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1934,Z5563,Z1934,Z1934⟩,⟨(R u127 Z2847 127),Z6624,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R Z7844 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4072,Z194,Z194⟩,⟨Z1268,Z5010,Z1268,Z1268⟩,⟨Z2250,Z5750,Z2250,Z2250⟩,⟨(R u92 Z3110 92),Z6940,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5137,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7219 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5478,Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R Z6272 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3539,(R (R Z7616 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z788 79),Z4868,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1971 u104 104),Z5586,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z4917,Z1063,Z1063⟩,⟨(R Z2105 u42 42),Z5667,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u22 Z267 22),Z4134,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1324,Z5035,Z1324,Z1324⟩,⟨Z2342,Z5782,Z2342,Z2342⟩,⟨(R u30 Z3197 30),(R Z7044 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u106 Z492 106),Z4514,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5160,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),Z6072,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R (R Z7267 u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),Z4746,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5529,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2767,(R (R Z6424 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3641,(R (R Z7760 u108 108) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1095 22),Z4968,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2180 106),Z5702,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3013,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z305 15),Z4322,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5091,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2370 u42 42),Z5810,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3235 63),Z7129,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4568,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6132,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7290 u82 82) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),Z4813,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,Z5547,Z1906,Z1906⟩,⟨(R Z2804 u86 86),Z6562,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3683,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4997,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2214,Z5723,Z2214,Z2214⟩,⟨Z3071,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4402,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1491,Z5114,Z1491,Z1491⟩,⟨(R u106 Z2392 106),Z5859,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3258 127),(R Z7166 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4628,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1788,Z5443,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7466,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),Z4850,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,Z5574,Z1944,Z1944⟩,⟨Z2855,(R (R Z6632 u40 40) u104 104),Z2855,Z2855⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4082,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,Z5015,Z1285,Z1285⟩,⟨Z2260,Z5757,Z2260,Z2260⟩,⟨(R u63 Z3128 63),Z6993,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4460,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5142,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R Z2476 u40 40),(R Z5990 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7223 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z6292 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,(R Z7623 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),Z4874,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1975,Z5604,Z1975,Z1975⟩,⟨(R u49 Z2930 49),Z6668,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1999 u40 40),Z5623,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6688 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4098,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1294 30),Z5020,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5147,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6008 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z7251 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4730,Z689,Z689⟩,⟨Z1827,Z5506,Z1827,Z1827⟩,⟨(R u113 Z2732 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R (R Z7734 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),Z4953,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2113 106),Z5676,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),(R Z6816 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z286,Z4152,Z286,Z286⟩,⟨(R Z1364 u28 28),Z5048,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,Z5787,Z2348,Z2348⟩,⟨Z3217,(R Z7051 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u106 Z501 106),Z4520,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5168,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2528 113),(R Z6084 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z723 u94 94),Z4753,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1879,Z5534,Z1879,Z1879⟩,⟨Z2781,(R Z6438 u116 116),Z2781,Z2781⟩,⟨Z3651,(R (R Z7778 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),Z4975,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5711,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4356,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5101,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u106 Z2380 106),Z5815,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),Z7143,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4580,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u42 42),Z5420,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2546 49),(R Z6158 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z7360 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),Z4818,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z5553,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z6576 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,(R (R Z7828 u40 40) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,⟨Z1235,Z5002,Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5740,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3092,(R Z6916 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4416,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1496 u94 94),Z5127,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5868,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z7186 u82 82) u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,Z5459,Z1799,Z1799⟩,⟨(R u113 Z2634 113),(R Z6244 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7481 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z765 15),Z4860,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1958,Z5579,Z1958,Z1958⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6640 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u20 20),Z4907,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2025 u104 104),Z5654,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5025,Z1298,Z1298⟩,⟨Z2304,Z5775,Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4492,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5152,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3316,(R Z7256 u82 82),Z3316,Z3316⟩⟩,⟨⟨Z702,Z4737,Z702,Z702⟩,⟨Z1834,Z5519,Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6344,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7742,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1082 22),Z4960,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2167 106),Z5685,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3003 106),(R Z6846 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z295,Z4176,Z295,Z295⟩,⟨(R Z1393 u83 83),Z5052,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2356,Z5802,Z2356,Z2356⟩,⟨(R Z3226 u94 94),(R (R Z7075 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u106 Z505 106),Z4538,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5180,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6100,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7278 u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z729 15),Z4759,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨Z2791,(R (R Z6542 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3665,(R Z7789 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3993,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1171,Z4980,Z1171,Z1171⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6888,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4374,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5106,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u106 Z2385 106),Z5832,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,Z4592,Z562,Z562⟩,⟨(R u106 Z1753 106),Z5425,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2550 49),(R Z6184 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),Z4823,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,Z5557,Z1931,Z1931⟩,⟨(R u127 Z2837 127),Z6608,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,(R (R Z7832 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4064,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1260,Z5007,Z1260,Z1260⟩,⟨Z2247,Z5747,Z2247,Z2247⟩,⟨(R Z3096 u28 28),Z6936,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z415 1),Z4420,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5134,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5872,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7198 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4692,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5470,Z1809,Z1809⟩,⟨Z2664,(R (R (R Z6265 u40 40) u83 83) u104 104),Z2664,Z2664⟩,⟨Z3525,Z7611,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z785 79),Z4865,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1968,Z5583,Z1968,Z1968⟩,⟨(R u88 Z2900 88),(R (R Z6647 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z4912,Z1023,Z1023⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨Z2966,(R Z6735 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u22 Z261 22),Z4118,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1308,Z5031,Z1308,Z1308⟩,⟨Z2319,Z5779,Z2319,Z2319⟩,⟨Z3194,Z7032,Z3194,Z3194⟩⟩,⟨⟨(R Z485 u42 42),Z4506,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5156,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6052,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3320,(R Z7264 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z710,Z4741,Z710,Z710⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5524,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2753,Z6416,Z2753,Z2753⟩,⟨Z3635,(R (R Z7752 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1086 22),Z4964,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2171 106),Z5696,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3009,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R Z299 u86 86),Z4188,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u92 Z1426 92),Z5056,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2363,Z5807,Z2363,Z2363⟩,⟨(R u63 Z3232 63),(R Z7102 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4556,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5185,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3410,(R (R Z7286 u82 82) u108 108),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z735 15),Z4799,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,Z5543,Z1900,Z1900⟩,⟨(R Z2801 u86 86),(R Z6550 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3672,(R (R Z7801 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4992,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2210,Z5720,Z2210,Z2210⟩,⟨(R u127 Z3062 127),(R Z6907 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4388,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5111,Z1447,Z1447⟩,⟨Z2389,Z5856,Z2389,Z2389⟩,⟨(R u127 Z3255 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z583,Z4612,Z583,Z583⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R (R Z7395 u83 83) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),Z4839,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1941,Z5564,Z1941,Z1941⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3725,(R (R Z7846 u108 108) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4074,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z5011,Z1273,Z1273⟩,⟨Z2251,Z5751,Z2251,Z2251⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6941 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4436,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1506 30),Z5138,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2454,(R (R Z5964 u68 68) u82 82),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5494,Z1814,Z1814⟩,⟨(R Z2672 u20 20),(R (R Z6276 u83 83) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3543,(R (R Z7617 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z789 79),Z4871,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1972 u104 104),Z5594,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,Z4918,Z1064,Z1064⟩,⟨(R Z2107 u42 42),Z5668,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6762 u68 68) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z275,Z4136,Z275,Z275⟩,⟨(R u92 Z1330 92),Z5043,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2343,Z5783,Z2343,Z2343⟩,⟨Z3198,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z495 106),Z4516,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5161,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7268 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z719,Z4747,Z719,Z719⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5530,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u22 Z2768 22),Z6428,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3642,(R Z7766 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z4969,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u106 Z2181 106),Z5703,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4326,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 Z1430 92),Z5093,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2373 u42 42),Z5811,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3237 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4570,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z7291 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),Z4814,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1918,Z5548,Z1918,Z1918⟩,⟨(R Z2805 u86 86),Z6564,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3684,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4998,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z5724,Z2229,Z2229⟩,⟨Z3079,(R Z6911 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4406,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1492,Z5117,Z1492,Z1492⟩,⟨(R u106 Z2393 106),Z5860,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3259 127),Z7168,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4636,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R Z6220 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),Z4855,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1948 u40 40),Z5575,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2859,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2859,Z2859⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,Z5016,Z1286,Z1286⟩,⟨Z2261,Z5758,Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1510 30),Z5143,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2477,(R Z5992 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z678,Z4716,Z678,Z678⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R (R Z7624 u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z794 79),Z4875,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1976 u104 104),Z5605,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2932 49),Z6669,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4900,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5640,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6706 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1295 30),Z5021,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7010,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5148,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R Z2503 u108 108),(R (R Z6012 u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7253 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4732,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R Z7736 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),Z4955,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2115 106),Z5677,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R Z6839 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z288,Z4154,Z288,Z288⟩,⟨(R Z1366 u28 28),Z5049,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2350,Z5788,Z2350,Z2350⟩,⟨Z3220,(R Z7055 u83 83),Z3220,Z3220⟩⟩,⟨⟨Z502,Z4522,Z502,Z502⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5170,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2529 113),Z6088,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z4754,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z5536,Z1885,Z1885⟩,⟨Z2782,Z6444,Z2782,Z2782⟩,⟨Z3656,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),Z4976,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5712,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3042,(R Z6879 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z328 79),Z4364,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5103,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u106 Z2381 106),Z5816,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4582,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u42 42),Z5421,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2547 49),Z6168,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z4820,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R Z6584 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7829 u40 40) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,Z4052,Z159,Z159⟩,⟨Z1236,Z5003,Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z5741,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u28 28),(R Z6917 u83 83),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z406,Z4417,Z406,Z406⟩,⟨(R Z1497 u94 94),Z5128,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5869,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7192 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1800,Z5460,Z1800,Z1800⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6256 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3505,Z7484,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),Z4862,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1959,Z5580,Z1959,Z1959⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6642 u40 40) u104 104) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z939 u20 20),Z4909,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2027 u104 104),Z5655,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z4112,Z244,Z244⟩,⟨(R u30 Z1305 30),Z5026,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2314,Z5776,Z2314,Z2314⟩,⟨(R u127 Z3166 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4498,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u30 Z1519 30),Z5153,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2510 49),(R Z6036 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7257 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z704,Z4738,Z704,Z704⟩,⟨Z1838,Z5521,Z1838,Z1838⟩,⟨(R u113 Z2744 113),Z6348,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1083 22),Z4961,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2168 106),Z5686,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z296 u86 86),Z4178,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 Z1421 92),Z5053,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2357,Z5803,Z2357,Z2357⟩,⟨(R Z3227 u94 94),Z7098,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z506,Z4542,Z506,Z506⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6102 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R Z7283 u82 82) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4764,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,Z5540,Z1896,Z1896⟩,⟨Z2793,(R (R Z6543 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3666,(R Z7794 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,⟨(R Z1181 u83 83),Z4982,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2191,Z5716,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4376,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1439 92),Z5107,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u106 Z2386 106),Z5835,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3252 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R u106 Z1755 106),Z5427,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),Z4824,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1932,Z5558,Z1932,Z1932⟩,⟨(R u127 Z2840 127),(R Z6612 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R Z7833 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4066,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1262,Z5008,Z1262,Z1262⟩,⟨Z2248,Z5748,Z2248,Z2248⟩,⟨(R Z3097 u28 28),Z6937,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z426 1),Z4422,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1503 30),Z5135,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4696,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1811,Z5471,Z1811,Z1811⟩,⟨Z2668,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2668,Z2668⟩,⟨Z3528,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z786 79),Z4866,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1969,Z5584,Z1969,Z1969⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6648 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),Z4915,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2102,Z5662,Z2102,Z2102⟩,⟨Z2978,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z262,Z4120,Z262,Z262⟩,⟨(R u92 Z1317 92),Z5033,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2326,Z5780,Z2326,Z2326⟩,⟨(R u30 Z3195 30),Z7036,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u106 Z489 106),Z4508,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5157,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2517 49),Z6062,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3323,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z712,Z4742,Z712,Z712⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5527,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u22 Z2757 22),Z6420,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3637,(R (R Z7753 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 (R u22 Z1093 22) 30),Z4965,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R u106 Z2172 106),Z5698,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨(R u92 Z1427 92),Z5088,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2364,Z5808,Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7104 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4560,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6120,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7288 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),Z4811,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1901,Z5545,Z1901,Z1901⟩,⟨(R Z2802 u86 86),(R Z6552 u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3680,Z7806,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),Z4993,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2211,Z5721,Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z6908 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4398,Z353,Z353⟩,⟨(R u30 Z1452 30),Z5112,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2390,Z5857,Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z7163 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4616,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3488,(R (R Z7446 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z4847,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,Z5565,Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3726,(R Z7849 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4076,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1282,Z5012,Z1282,Z1282⟩,⟨Z2252,Z5752,Z2252,Z2252⟩,⟨Z3124,Z6969,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1507 30),Z5139,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2467,(R (R Z5968 u68 68) u83 83),Z2467,Z2467⟩,⟨(R u63 Z3273 63),(R Z7221 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5495,Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R Z6280 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3553,(R Z7618 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z790 79),Z4872,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1973 u104 104),Z5598,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2926 49),(R Z6656 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1069,Z4919,Z1069,Z1069⟩,⟨(R Z2108 u42 42),Z5669,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z277,Z4140,Z277,Z277⟩,⟨(R (R Z1339 u82 82) u94 94),Z5045,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2344,Z5784,Z2344,Z2344⟩,⟨Z3208,(R Z7047 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z497,Z4517,Z497,Z497⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5162,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7270 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u94 94),Z4748,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u22 Z2769 22),(R Z6430 u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3644,(R Z7767 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4970,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u106 Z2182 106),Z5704,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4332,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5094,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u106 Z2375 106),Z5812,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),(R Z7132 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4572,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1733 u42 42),Z5190,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2543 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7292 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),Z4815,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1919,Z5549,Z1919,Z1919⟩,⟨Z2806,Z6566,Z2806,Z2806⟩,⟨Z3686,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4999,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z5730,Z2230,Z2230⟩,⟨Z3083,(R (R Z6912 u82 82) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4408,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1493,Z5118,Z1493,Z1493⟩,⟨Z2394,Z5862,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z7170 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4644,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1796,Z5452,Z1796,Z1796⟩,⟨(R u49 Z2608 49),(R Z6228 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R (R Z7470 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4857,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1950 u40 40),Z5576,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2860,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2860,Z2860⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4086,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,Z5017,Z1287,Z1287⟩,⟨Z2262,Z5759,Z2262,Z2262⟩,⟨(R u127 Z3151 127),Z6995,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5144,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R Z2478 u40 40),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7248 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u30 Z679 30),Z4720,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1821,Z5503,Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7628,Z3575,Z3575⟩⟩,⟨⟨Z810,Z4878,Z810,Z810⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨Z2935,Z6672,Z2935,Z2935⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4903,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),Z5650,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6712,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,Z5023,Z1296,Z1296⟩,⟨Z2301,Z5767,Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z462,Z4482,Z462,Z462⟩,⟨(R u30 Z1516 30),Z5149,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2504 u104 104),(R (R Z6018 u68 68) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4733,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1832,Z5508,Z1832,Z1832⟩,⟨(R u113 Z2738 113),Z6328,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7739,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,Z4956,Z1075,Z1075⟩,⟨(R u106 Z2116 106),Z5678,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z291,Z4156,Z291,Z291⟩,⟨(R u92 Z1370 92),Z5050,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2351,Z5791,Z2351,Z2351⟩,⟨Z3224,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u106 Z503 106),Z4530,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5178,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2530 113),(R Z6092 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4757,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,Z5537,Z1892,Z1892⟩,⟨Z2787,Z6448,Z2787,Z2787⟩,⟨Z3661,(R (R Z7780 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),Z4977,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2187 106),Z5713,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3045 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4366,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1436 92),Z5104,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2382,Z5829,Z2382,Z2382⟩,⟨(R u127 Z3249 127),Z7148,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4584,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1749 106),Z5422,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2548 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z4821,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1929,Z5555,Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R (R Z6603 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z163,Z4061,Z163,Z163⟩,⟨Z1238,Z5004,Z1238,Z1238⟩,⟨(R Z2240 u108 108),Z5745,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u28 28),(R Z6930 u83 83),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u1 Z411 1),Z4418,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1499,Z5129,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5870,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4686,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1801,Z5462,Z1801,Z1801⟩,⟨Z2652,(R Z6260 u83 83),Z2652,Z2652⟩,⟨Z3506,(R Z7486 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z767 15),Z4863,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1960,Z5581,Z1960,Z1960⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z4910,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2028 u104 104),Z5659,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6729 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨(R u30 Z1306 30),Z5027,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2317,Z5777,Z2317,Z2317⟩,⟨Z3175,Z7025,Z3175,Z3175⟩⟩,⟨⟨(R Z483 u42 42),Z4500,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5154,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u49 Z2511 49),(R Z6040 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z706,Z4739,Z706,Z706⟩,⟨(R Z1843 u40 40),Z5522,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R (R Z7750 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4962,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R u106 Z2169 106),Z5693,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3007 106),(R (R Z6851 u68 68) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z297 u86 86),Z4184,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5054,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2358,Z5805,Z2358,Z2358⟩,⟨(R Z3228 u94 94),(R (R Z7100 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6104 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),Z4766,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z5541,Z1897,Z1897⟩,⟨Z2796,(R (R Z6544 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3668,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4987,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2193,Z5717,Z2193,Z2193⟩,⟨(R u127 Z3057 127),Z6899,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4378,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5109,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u106 Z2387 106),Z5853,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3253 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,Z4604,Z576,Z576⟩,⟨(R u106 Z1756 106),Z5428,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2572 113),(R Z6204 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),Z4825,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,Z5561,Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R Z6618 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3721,(R (R Z7843 u108 108) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4068,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1267,Z5009,Z1267,Z1267⟩,⟨Z2249,Z5749,Z2249,Z2249⟩,⟨(R u92 Z3101 92),(R (R Z6939 u40 40) u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z429,Z4426,Z429,Z429⟩,⟨(R u30 Z1504 30),Z5136,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7218 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4698,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5472,Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R (R (R Z6268 u40 40) u83 83) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3536,(R (R Z7614 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z787 79),Z4867,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1970,Z5585,Z1970,Z1970⟩,⟨Z2912,(R (R Z6650 u40 40) u104 104),Z2912,Z2912⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,Z4916,Z1049,Z1049⟩,⟨(R Z2104 u42 42),Z5663,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6746 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u22 Z263 22),Z4130,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1318 92),Z5034,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2328,Z5781,Z2328,Z2328⟩,⟨(R u30 Z3196 30),(R Z7040 u82 82),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z491,Z4510,Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5159,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6064,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7266 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z715,Z4743,Z715,Z715⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5528,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u22 Z2766 22),(R (R Z6422 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3639,Z7757,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u22 Z1094 22) 30),Z4967,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨(R u106 Z2179 106),Z5700,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4320,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5089,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2368,Z5809,Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z7105,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4566,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6130,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,(R Z7289 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z741 15),Z4812,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,Z5546,Z1905,Z1905⟩,⟨(R Z2803 u86 86),Z6556,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3682,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1218 88),Z4996,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2212,Z5722,Z2212,Z2212⟩,⟨Z3068,(R Z6909 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4400,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1490,Z5113,Z1490,Z1490⟩,⟨(R u106 Z2391 106),Z5858,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3257 127),(R (R Z7164 u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4620,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1783,Z5442,Z1783,Z1783⟩,⟨Z2594,(R Z6212 u82 82),Z2594,Z2594⟩,⟨Z3489,Z7451,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),Z4849,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨(R u127 Z2852 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,(R Z7852 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4078,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1283,Z5013,Z1283,Z1283⟩,⟨Z2259,Z5755,Z2259,Z2259⟩,⟨(R u63 Z3127 63),Z6992,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4456,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5140,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R Z2475 u40 40),(R Z5980 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z7222 u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨Z2700,(R Z6288 u83 83),Z2700,Z2700⟩,⟨Z3560,Z7622,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z791 79),Z4873,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1974 u104 104),Z5599,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2929 49),Z6660,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),Z4920,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2110 106),Z5670,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨Z1341,Z5046,Z1341,Z1341⟩,⟨Z2345,Z5785,Z2345,Z2345⟩,⟨Z3211,(R (R Z7048 u82 82) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u106 Z498 106),Z4518,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5163,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u94 94),Z4749,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1873,Z5532,Z1873,Z1873⟩,⟨(R u22 Z2773 22),(R Z6432 u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3647,Z7774,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R (R u106 Z2183 106) u108 108),Z5708,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4336,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1432 92),Z5098,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2378,Z5813,Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z7133,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4574,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1734 u42 42),Z5191,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7305 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),Z4816,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1920,Z5550,Z1920,Z1920⟩,⟨(R u63 Z2808 63),Z6568,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4044,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1228 88),Z5000,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,Z5731,Z2235,Z2235⟩,⟨Z3085,(R (R Z6914 u82 82) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),Z4410,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1494 u94 94),Z5123,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2398,Z5864,Z2398,Z2398⟩,⟨(R u127 Z3261 127),(R (R Z7173 u82 82) u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1797,Z5454,Z1797,Z1797⟩,⟨(R u49 Z2610 49),(R Z6232 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),Z4858,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1956,Z5577,Z1956,Z1956⟩,⟨(R Z2880 u40 40),(R (R (R Z6636 u40 40) u104 104) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,Z5018,Z1288,Z1288⟩,⟨(R Z2263 u42 42),Z5760,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3152 127),Z7001,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1512 30),Z5145,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2479 u40 40),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3294 127),(R Z7249 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z684,Z4724,Z684,Z684⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6320,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,Z7629,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4879,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,Z5621,Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R Z6676 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28980 ok28980)
