import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s15480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296893321244) (lf 57349) (lf 57349)) (node (lf 33538930286613) (lf 12616957972) (lf 33538930286613) (lf 33538930286613)) (lf 15101206689) (lf 3244363)) (node (node (lf 13624500363) (lf 963870381587300406) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860085) (lf 127557308317776) (lf 68723570860085) (lf 68723570860085)) (lf 16040943819) (lf 107214597963811)) (node (node (lf 828750302635278472) (lf 138552290541646) (lf 828750302635278472) (lf 828750302635278472)) (lf 58829174317131) (lf 8389615707) (lf 109964250497078)) (node (node (lf 417827) (lf 15571083368) (lf 417827) (lf 417827)) (lf 63228026216531) (lf 3326221) (lf 102258876825616))) (node (node (node (lf 1597587) (lf 9298077833243826683932) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 103365502009386) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3359067)) (node (node (lf 5301723147) (lf 9298077849736501100602) (lf 5301723147) (lf 5301723147)) (node (lf 532543) (lf 909830483788464188) (lf 532543) (lf 532543)) (lf 16980484301) (lf 123158389325840)) (node (node (lf 14698373275) (lf 74773166587912) (lf 14698373275) (lf 14698373275)) (lf 8634058124478159274122) (lf 68727329366077) (lf 136352529055808)) (node (node (lf 1515657) (lf 1004417079401119814) (lf 1515657) (lf 1515657)) (lf 15101255881) (lf 3473695) (lf 13690830864))) (node (node (node (lf 10134560903) (lf 16912449582) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136309) (lf 108863999754296) (lf 66524279136309) (lf 66524279136309)) (lf 7986798631) (lf 3211625)) (node (node (lf 5570207763) (lf 1008926169741606976) (lf 5570207763) (lf 5570207763)) (lf 1663171) (lf 16577880243) (lf 1116999920173121560)) (node (node (lf 778273) (lf 1564692) (lf 778273) (lf 778273)) (lf 15906513101) (lf 2105591) (lf 14362632278)) (node (node (lf 15906349197) (lf 101164197019656) (lf 15906349197) (lf 15906349197)) (lf 16846119067) (lf 3424565) (lf 9150395792063801491480))) (node (node (node (lf 13490135177) (lf 1116991671687970868) (lf 13490135177) (lf 13490135177)) (node (lf 33539064487979) (lf 13556596804) (lf 33539064487979) (lf 33539064487979)) (lf 16712016103) (lf 3506553)) (node (node (lf 5838921751) (lf 14631370842) (lf 5838921751) (lf 5838921751)) (lf 8486466157489772093634) (lf 16712130743) (lf 112163272884270)) (node (node (lf 8191210140627507527822) (lf 557119) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8191291231262545068174) (lf 17249050873) (lf 83567178874896)) (node (node (lf 133603213615283) (lf 111060070252556) (lf 133603213615283) (lf 133603213615283)) (lf 778331) (lf 3522881) (lf 9150503878454858579992)))) (node (node (node (node (lf 155659) (lf 102265050841116) (lf 155659) (lf 155659)) (node (lf 11363464596172608782356) (lf 15570108436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 876647) (lf 3359055)) (node (node (lf 15944059559941) (lf 1117002670965456950) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723839311901) (lf 129757942218856) (lf 68723839311901) (lf 68723839311901)) (lf 9224444023324234301610) (lf 1335363)) (node (node (lf 6107144219) (lf 123159932829786) (lf 6107144219) (lf 6107144219)) (lf 99740291233317385855918146) (lf 16980599019) (lf 12215148598)) (node (node (lf 1368103) (lf 15839518828) (lf 1368103) (lf 1368103)) (lf 12470512453668770955282) (lf 3178773) (lf 117653516058640))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (node (lf 101717107957911) (lf 114360618450986) (lf 101717107957911) (lf 101717107957911)) (lf 8929278100447367282850) (lf 3375457)) (node (node (lf 13892706439) (lf 138550948364346) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 8707773033276978577468) (lf 1564859) (lf 1564859)) (lf 7449960495) (lf 107212584632344)) (node (node (lf 18143888187405) (lf 1044909887320743944) (lf 18143888187405) (lf 18143888187405)) (lf 44535388921869) (lf 14020102025499227553852) (lf 123158725419104)) (node (node (lf 1400875) (lf 111057050419274) (lf 1400875) (lf 1400875)) (lf 1843353) (lf 3211559) (lf 16643981328))) (node (node (node (lf 13355901063) (lf 9150404814656219037748) (lf 13355901063) (lf 13355901063)) (node (lf 35737953542169) (lf 127555697705016) (lf 35737953542169) (lf 35737953542169)) (lf 15638257863) (lf 3195245)) (node (node (lf 12013756563) (lf 16643981376) (lf 12013756563) (lf 12013756563)) (lf 1459221259480481796) (lf 68727597867061) (lf 810737553593761820)) (node (node (lf 778267) (lf 122609505796116) (lf 778267) (lf 778267)) (lf 44535523139655) (lf 2056431) (lf 14631067738)) (node (node (lf 61026049777679) (lf 114358336749576) (lf 61026049777679) (lf 61026049777679)) (lf 1794253) (lf 3359035) (lf 9150404799263056248856))) (node (node (node (lf 2885787659) (lf 8265060178308352278580) (lf 2885787659) (lf 2885787659)) (node (lf 103916399648923) (lf 15838576708) (lf 103916399648923) (lf 103916399648923)) (lf 16712016073) (lf 3375485)) (node (node (lf 12282159251) (lf 113263388508236) (lf 12282159251) (lf 12282159251)) (lf 8486466157489704943750) (lf 16577650871) (lf 98966985769012)) (node (node (lf 4362346525) (lf 13289119814) (lf 4362346525) (lf 4362346525)) (lf 1712209) (lf 3219847) (lf 810733698323546128)) (node (node (lf 6863008549520194945170) (lf 9396191244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1827035) (lf 3227973) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 1008892084880932892) (lf 1204357) (lf 1204357)) (node (lf 103366442524850) (lf 103365233573926) (lf 103366442524850) (lf 103366442524850)) (lf 106994141370981130044981282) (lf 3293521)) (node (node (lf 10537246859) (lf 136351656640566) (lf 10537246859) (lf 10537246859)) (node (lf 103916399665309) (lf 891803990382641190) (lf 103916399665309) (lf 103916399665309)) (lf 1639370194860933196) (lf 107212852920336)) (node (node (lf 10537361555) (lf 138555109113976) (lf 10537361555) (lf 10537361555)) (lf 113813212455051) (lf 16846315707) (lf 109964250529850)) (node (node (lf 12282290311) (lf 103360468910140) (lf 12282290311) (lf 12282290311)) (lf 12618104422856248573974) (lf 3375385) (lf 136347495432208))) (node (node (node (lf 9463472261) (lf 1008908577555300398) (lf 9463472261) (lf 9463472261)) (node (lf 7010591510958326464662) (lf 103366038880306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 3490145)) (node (node (lf 44531361882121) (lf 138551887888448) (lf 44531361882121) (lf 44531361882121)) (node (lf 11806492703664705601568) (lf 1062963868517138500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911055) (lf 89620398735384)) (node (node (lf 10478020867438799962124) (lf 9396019212) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 59928820162629) (lf 17249050813) (lf 136352865214584)) (node (node (lf 1053944578863022218) (lf 122609506091088) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 16711950537) (lf 3309867) (lf 8264843990133075312664))) (node (node (node (lf 1188959098322862084) (lf 8264979113515059462196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416639157) (lf 108864268189756) (lf 12416639157) (lf 12416639157)) (lf 16577781927) (lf 3285391)) (node (node (lf 10182836931263069331474) (lf 981896882375311436) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12027664488512300269574) (lf 13724918087124272316468) (lf 109964250284060)) (node (node (lf 1319063) (lf 14966636582) (lf 1319063) (lf 1319063)) (lf 100949364644900102929465358) (lf 1958079) (lf 1135030262339436640)) (node (node (lf 32439284441139) (lf 9127755784) (lf 32439284441139) (lf 32439284441139)) (lf 2072801) (lf 3309885) (lf 927825091357048856))) (node (node (node (lf 5033517067) (lf 117659824472116) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029082) (lf 127556637229126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8255283307) (lf 3539325)) (node (node (lf 1253401) (lf 9150593979034708475980) (lf 1253401) (lf 1253401)) (lf 13490512009) (lf 70926621122665) (lf 1008913530995081268)) (node (node (lf 6509830169) (lf 13960208464) (lf 6509830169) (lf 6509830169)) (lf 53331750395921) (lf 3318163) (lf 10469212176)) (node (node (lf 8929061901273685835922) (lf 1062926485121695756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1585337444088922192) (lf 3162439) (lf 6862999529118679597084)))) (node (node (node (node (lf 1335431) (lf 918844285615964188) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 129753513033766) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3277139)) (node (node (lf 918820095354028164) (lf 12482773050) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685058205) (lf 909824986230325298) (lf 12685058205) (lf 12685058205)) (lf 16980484331) (lf 102265520603152)) (node (node (lf 12550627475) (lf 74773166194696) (lf 12550627475) (lf 12550627475)) (lf 8634058124478226456770) (lf 2072701) (lf 13423108160)) (node (node (lf 1368201) (lf 111057050353732) (lf 1368201) (lf 1368201)) (lf 1843415) (lf 3490077) (lf 123158724870160))) (node (node (node (lf 4764803079) (lf 14362001454) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 129754318340146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15839592677) (lf 3260771)) (node (node (lf 1204243) (lf 1135019264605519936) (lf 1204243) (lf 1204243)) (lf 581699) (lf 7852679251) (lf 1008913529116033048)) (node (node (lf 12684894365) (lf 909804096918732812) (lf 12684894365) (lf 12684894365)) (lf 12249124497688531386436) (lf 1007727) (lf 963882483530252364)) (node (node (lf 15906349227) (lf 76974940848136) (lf 15906349227) (lf 15906349227)) (lf 12765696389844703002650) (lf 3162419) (lf 900818891721572376))) (node (node (node (lf 13490004103) (lf 918833285130879028) (lf 13490004103) (lf 13490004103)) (node (lf 16711622837) (lf 127555966140476) (lf 16711622837) (lf 16711622837)) (lf 197919140266084) (lf 3309941)) (node (node (lf 1237015) (lf 1008919579651211342) (lf 1237015) (lf 1237015)) (lf 127007486189767) (lf 8121147479) (lf 10940022812)) (node (node (lf 1269903) (lf 12819300408) (lf 1269903) (lf 1269903)) (lf 114912858300559) (lf 8658067521) (lf 16912769148)) (node (node (lf 102816619602099) (lf 101164465455116) (lf 102816619602099) (lf 102816619602099)) (lf 2072733) (lf 3408193) (lf 1116976278525181976))) (node (node (node (lf 11476787339) (lf 136351522422836) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026805) (lf 127556905664586) (lf 35738222026805) (lf 35738222026805)) (lf 16040960235) (lf 3506559)) (node (node (lf 10330428900450345598996) (lf 8265105228598277226574) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 15638012041) (lf 17249018041) (lf 837769597188259894)) (node (node (lf 10805813401) (lf 778322) (lf 10805813401) (lf 10805813401)) (lf 1008921229322191048) (lf 3293449) (lf 12080021520)) (node (node (lf 64325255864371) (lf 11140382740) (lf 64325255864371) (lf 64325255864371)) (lf 12987084341976450596896) (lf 3293511) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 90117) (lf 900822190524940316) (lf 90117) (lf 90117)) (node (lf 64325524332597) (lf 557076) (lf 64325524332597) (lf 64325524332597)) (lf 843877) (lf 3293515)) (node (node (lf 7453250302387237781643) (lf 1008906378532094006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860061) (lf 129756331606096) (lf 68723570860061) (lf 68723570860061)) (lf 16846250187) (lf 112163272884259)) (node (node (lf 1269787) (lf 8265123247394833252438) (lf 1269787) (lf 1269787)) (lf 58829979623499) (lf 8389615675) (lf 918841538581725238)) (node (node (lf 1368227) (lf 15838576703) (lf 1368227) (lf 1368227)) (lf 50033618214931) (lf 3440913) (lf 1008908577555300368))) (node (node (node (lf 7158066364012550996100) (lf 113260167282716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407855638) (lf 11409063978) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925283) (lf 3391835)) (node (node (lf 5301723143) (lf 9150566947541339553850) (lf 5301723143) (lf 5301723143)) (node (lf 516155) (lf 936852081955340348) (lf 516155) (lf 516155)) (lf 1135037413930598604) (lf 1335312)) (node (node (lf 1286173) (lf 122604673859592) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 14020102025499227619436) (lf 138549404860480)) (node (node (lf 1908921) (lf 108858027163718) (lf 1908921) (lf 1908921)) (lf 16711950551) (lf 3490079) (lf 13825064976))) (node (node (node (lf 13355786375) (lf 6863008549512073887796) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 111063023042616) (lf 35737953558553) (lf 35737953558553)) (lf 6912794663) (lf 3228009)) (node (node (lf 3422773267) (lf 15033172032) (lf 3422773267) (lf 3422773267)) (lf 1459221259950268482) (lf 16846315699) (lf 1134996726496591896)) (node (node (lf 221207) (lf 778260) (lf 221207) (lf 221207)) (lf 14027432077) (lf 2105583) (lf 14362894422)) (node (node (lf 129754989936780) (lf 103363220307976) (lf 129754989936780) (lf 129754989936780)) (lf 1126021967331803290) (lf 3359031) (lf 819738699360550936))) (node (node (node (lf 900803497552822404) (lf 1135006070465888308) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439015923739) (lf 13959299140) (lf 32439015923739) (lf 32439015923739)) (lf 15638257865) (lf 3539321)) (node (node (lf 10268893331) (lf 15034024032) (lf 10268893331) (lf 10268893331)) (lf 7896134315035445444742) (lf 16577880279) (lf 119859854393390)) (node (node (lf 1318945) (lf 1564740) (lf 1318945) (lf 1318945)) (lf 8781650092566125297806) (lf 141304157634784) (lf 1008889885857349648)) (node (node (lf 102816619585683) (lf 114358605185036) (lf 102816619585683) (lf 102816619585683)) (lf 778327) (lf 3547567) (lf 113259898847256)))) (node (node (node (node (lf 286739) (lf 9297996768450533867548) (lf 286739) (lf 286739)) (node (lf 11363716799950966136852) (lf 15838576660) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 942183) (lf 3490127)) (node (node (lf 42333143965709) (lf 8265060179407863906358) (lf 42333143965709) (lf 42333143965709)) (node (lf 68723570810909) (lf 15570206824) (lf 68723570810909) (lf 68723570810909)) (lf 1941613) (lf 89620398407696)) (node (node (lf 3959644179) (lf 136354475212896) (lf 3959644179) (lf 3959644179)) (lf 99739700883462732043010058) (lf 16980599003) (lf 1116992774085738550)) (node (node (lf 56628540203047) (lf 1564788) (lf 56628540203047) (lf 56628540203047)) (lf 65426781003847) (lf 3277077) (lf 119852807749648))) (node (node (node (lf 1409392645) (lf 837768490630152238) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669491) (lf 127554758180906) (lf 135802102669491) (lf 135802102669491)) (lf 1876069) (lf 3408225)) (node (node (lf 113259295359110) (lf 112163608428608) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564855) (lf 8707800054874742849596) (lf 1564855) (lf 1564855)) (lf 7449731119) (lf 878300893584719896)) (node (node (lf 33537050976269) (lf 1062924286098661384) (lf 33537050976269) (lf 33537050976269)) (lf 59928551710789) (lf 16980599021) (lf 123158725681248)) (node (node (lf 58827026554891) (lf 1044946171204460618) (lf 58827026554891) (lf 58827026554891)) (lf 2040009) (lf 3309863) (lf 16912449552))) (node (node (node (lf 13356032135) (lf 837768491032854580) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 129754720993336) (lf 66524816023605) (lf 66524816023605)) (lf 16040911047) (lf 3244397)) (node (node (lf 29139004465171) (lf 16912449600) (lf 29139004465171) (lf 29139004465171)) (lf 11953940561512599404548) (lf 66528306044981) (lf 878300893853155356)) (node (node (lf 516119) (lf 6376013844) (lf 516119) (lf 516119)) (lf 44535523106831) (lf 2056383) (lf 15033720928)) (node (node (lf 11142328850567594852366) (lf 9127477256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 2072795) (lf 3391803) (lf 7600896311467144855576))) (node (node (node (lf 5033271307) (lf 112162266251316) (lf 5033271307) (lf 5033271307)) (node (lf 138001260109995) (lf 950340) (lf 138001260109995) (lf 138001260109995)) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 12282159239) (lf 117661435084876) (lf 12282159239) (lf 12282159239)) (lf 14027399367) (lf 9150697582724241866934) (lf 107214463828020)) (node (node (lf 6509830173) (lf 14966898758) (lf 6509830173) (lf 6509830173)) (lf 53331750412365) (lf 3252619) (lf 837755296490422288)) (node (node (lf 8929061901273753084066) (lf 828739305035202572) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1827031) (lf 3260741) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597573) (lf 10469507100) (lf 1597573) (lf 1597573)) (node (lf 12349513906) (lf 11140628518) (lf 12349513906) (lf 12349513906)) (lf 1892581) (lf 3162451)) (node (node (lf 13758472331) (lf 109963645550650) (lf 13758472331) (lf 13758472331)) (node (lf 139100906021045) (lf 909818389160558630) (lf 139100906021045) (lf 139100906021045)) (lf 1639378441399517260) (lf 98966985670672)) (node (node (lf 10537361547) (lf 1826879) (lf 10537361547) (lf 10537361547)) (lf 129207314784459) (lf 16846250203) (lf 981891933633462330)) (node (node (lf 15503646887) (lf 103361878417468) (lf 15503646887) (lf 15503646887)) (lf 16577650887) (lf 3424537) (lf 138546787123216))) (node (node (node (lf 9396355205) (lf 524334) (lf 9396355205) (lf 9396355205)) (node (lf 9076653869361651925158) (lf 11945934898) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852630117) (lf 3514795)) (node (node (lf 10035389073414974177288) (lf 1008918473160097856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11806492703664705568800) (lf 8707800062571324244042) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 131407344877774) (lf 107212584779800)) (node (node (lf 10537361549) (lf 14966423564) (lf 10537361549) (lf 10537361549)) (lf 44535388872717) (lf 1153060609606910140) (lf 138551888207996)) (node (node (lf 1548459) (lf 127550328922194) (lf 1548459) (lf 1548459)) (lf 1117015867253129368) (lf 3359023) (lf 10200924184))) (node (node (node (lf 1188963496369373188) (lf 102266661453876) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416639129) (lf 111063291478076) (lf 12416639129) (lf 12416639129)) (lf 15503777959) (lf 3482023)) (node (node (lf 10182836929063844724740) (lf 1008918480139583564) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12027736546106338197510) (lf 13724936101522781798452) (lf 963877533110681628)) (node (node (lf 1319055) (lf 12819185706) (lf 1319055) (lf 1319055)) (lf 100949364644900102929432590) (lf 9445859000902036996286) (lf 1135030264486920288)) (node (node (lf 92487031301390908245950482) (lf 9395404812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1843357) (lf 3326269) (lf 981868287690801176))) (node (node (node (lf 9597722763) (lf 119858847760436) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150619963546) (lf 129755660517446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742795) (lf 3359103)) (node (node (lf 13745439023113) (lf 9298167931624653324364) (lf 13745439023113) (lf 13745439023113)) (lf 15638077641) (lf 66528306077753) (lf 12080930868)) (node (node (lf 4362346513) (lf 13959422032) (lf 4362346513) (lf 4362346513)) (lf 1513262256791076940) (lf 3350935) (lf 1134992876326060048)) (node (node (lf 1482805) (lf 7674755338759085572108) (lf 1482805) (lf 1482805)) (lf 1585320401457250336) (lf 3211591) (lf 810733699129049116)))) (node (node (node (node (lf 1597575) (lf 13423050780) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 11141021734) (lf 31339772796967) (lf 31339772796967)) (lf 1925351) (lf 3293523)) (node (node (lf 1171471) (lf 1135009369000771642) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 909828284765208632) (lf 16980091061) (lf 16980091061)) (lf 15906726093) (lf 113254932439056)) (node (node (lf 14698111123) (lf 122604673466376) (lf 14698111123) (lf 14698111123)) (lf 8043708269824413548682) (lf 68727732084845) (lf 1335360)) (node (node (lf 1908903) (lf 6376013892) (lf 1908903) (lf 1908903)) (lf 1761481) (lf 3522845) (lf 1638416))) (node (node (node (lf 4764852231) (lf 14630469678) (lf 4764852231) (lf 4764852231)) (node (lf 1515577) (lf 11946328114) (lf 1515577) (lf 1515577)) (lf 7449944167) (lf 3309923)) (node (node (lf 1543675923) (lf 13825065024) (lf 1543675923) (lf 1543675923)) (lf 614467) (lf 7852679219) (lf 10939990040)) (node (node (lf 12684861581) (lf 76972189958156) (lf 12684861581) (lf 12684861581)) (lf 14027432139) (lf 974959) (lf 13691543628)) (node (node (lf 1548429) (lf 9126969352) (lf 1548429) (lf 1548429)) (lf 12765696389844702937114) (lf 3195187) (lf 7527082313574408159256))) (node (node (node (lf 10268778629) (lf 963869282075672628) (lf 10268778629) (lf 10268778629)) (node (lf 16711622809) (lf 129754989428796) (lf 16711622809) (lf 16711622809)) (lf 1621361843598311524) (lf 3252619)) (node (node (lf 1677910035) (lf 981902379933450326) (lf 1677910035) (lf 1677910035)) (lf 113812943986823) (lf 8121147447) (lf 1116999920441557020)) (node (node (lf 1564827) (lf 14966784056) (lf 1564827) (lf 1564827)) (lf 131405532717255) (lf 8658034785) (lf 1135043458626453624)) (node (node (lf 100617462112403) (lf 103363488743436) (lf 100617462112403) (lf 100617462112403)) (lf 1135030266031079580) (lf 3440961) (lf 1117002668952191000))) (node (node (node (lf 13624270987) (lf 138550545711156) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026781) (lf 129755928952906) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 3539327)) (node (node (lf 10330428900450345598984) (lf 123159127523406) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1044949476249747592) (lf 16712016057) (lf 100066497396790)) (node (node (lf 123156108116120) (lf 1826898) (lf 123156108116120) (lf 123156108116120)) (lf 123159329751244) (lf 3326217) (lf 1135006070465789968)) (node (node (lf 33538661834773) (lf 11408850964) (lf 33538661834773) (lf 33538661834773)) (lf 1843409) (lf 3342663) (lf 98966515908636))))) (node (node (node (node (node (lf 155653) (lf 7527109337371195686940) (lf 155653) (lf 155653)) (node (lf 64325255864341) (lf 13288128532) (lf 64325255864341) (lf 64325255864341)) (lf 876645) (lf 3391821)) (node (node (lf 1155085) (lf 12214337590) (lf 1155085) (lf 1155085)) (node (lf 35738221977629) (lf 13959594064) (lf 35738221977629) (lf 35738221977629)) (lf 16846250155) (lf 117660831105059)) (node (node (lf 1946378259) (lf 9150593984532266614870) (lf 1946378259) (lf 1946378259)) (lf 50033081278475) (lf 8255135803) (lf 963877534855512118)) (node (node (lf 1400995) (lf 15839256684) (lf 1400995) (lf 1400995)) (lf 12470512453668972421186) (lf 3457297) (lf 13422297104))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407757334) (lf 108863060230186) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990851) (lf 3490139)) (node (node (lf 5301985295) (lf 123157785346106) (lf 5301985295) (lf 5301985295)) (node (lf 516151) (lf 1062952873400762428) (lf 516151) (lf 516151)) (lf 1957999) (lf 136350381572112)) (node (node (lf 15944730714125) (lf 891787499385962504) (lf 15944730714125) (lf 15944730714125)) (lf 44535388921925) (lf 114852675792889672658419772) (lf 112163609403468)) (node (node (lf 1908873) (lf 1044943972181205062) (lf 1908873) (lf 1908873)) (lf 1843401) (lf 3522847) (lf 1008926169741606928))) (node (node (node (lf 13355835527) (lf 819754092523339828) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 114361557975096) (lf 66524816023607) (lf 66524816023607)) (lf 16040927463) (lf 3309929)) (node (node (lf 5570453523) (lf 1117015860944044096) (lf 5570453523) (lf 5570453523)) (lf 1459208065340948484) (lf 68727597867123) (lf 1135014318682636312)) (node (node (lf 221199) (lf 1826836) (lf 221199) (lf 221199)) (lf 1062963875027697804) (lf 2105535) (lf 1135024766928781398)) (node (node (lf 25841409253391) (lf 9127362568) (lf 25841409253391) (lf 25841409253391)) (lf 1843419) (lf 3424567) (lf 900819991233216536))) (node (node (node (lf 1138699) (lf 13423247412) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 671812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16712016101) (lf 3187075)) (node (node (lf 10268893319) (lf 16913072252) (lf 10268893319) (lf 10268893319)) (lf 8486430125394151096454) (lf 16577880247) (lf 1335342)) (node (node (lf 2214830105) (lf 778308) (lf 2214830105) (lf 2214830105)) (lf 8781650092566125265038) (lf 3162371) (lf 10200743952)) (node (node (lf 133603213631667) (lf 127552744914956) (lf 133603213631667) (lf 133603213631667)) (lf 778319) (lf 3178821) (lf 9298086838244058185752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109961632284700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916265447603) (lf 950292) (lf 103916265447603) (lf 103916265447603)) (lf 942187) (lf 3211601)) (node (node (lf 9887797105876965343236) (lf 112162400469046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11658630518499585720348) (lf 15838642284) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 68726792478797) (lf 107212584452112)) (node (node (lf 3959644171) (lf 138553498501216) (lf 3959644171) (lf 3959644171)) (lf 99740291179273090748661770) (lf 16980598971) (lf 1116999922186387510)) (node (node (lf 10847144907794593103878) (lf 950367) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 47834326425623) (lf 3293461) (lf 123151745286160))) (node (node (node (lf 4630618117) (lf 12080021550) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 11409457194) (lf 100617327796375) (lf 100617327796375)) (lf 7315726437) (lf 3440993)) (node (node (lf 9346855575561) (lf 1638464) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806208975238779568160) (lf 936859778536783940) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13503516619794991923246) (lf 819744752580083736)) (node (node (lf 10477894764999764770828) (lf 76972189450252) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 42336231399437) (lf 16980598973) (lf 1638563)) (node (node (lf 10994736881380117200906) (lf 1062960575552520266) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1646745) (lf 3326247) (lf 702645109048705048))) (node (node (node (lf 7305658333200028598407) (lf 900822192135553076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279119897) (lf 12348981304) (lf 66524279119897) (lf 66524279119897)) (lf 16040911015) (lf 3309933)) (node (node (lf 15944596496389) (lf 1135043453861691456) (lf 15944596496389) (lf 15944596496389)) (lf 1630279) (lf 13724936103172250681444) (lf 878301993364799516)) (node (node (lf 86441664369572614215221262) (lf 127550328922132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 61028197556295) (lf 2023663) (lf 15033983072)) (node (node (lf 11142328850567594819598) (lf 127552476479496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1794205) (lf 3440955) (lf 109961363849240))) (node (node (node (lf 2885804043) (lf 9298077846437966217268) (lf 2885804043) (lf 2885804043)) (node (lf 7010609527555859234970) (lf 114362497499206) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1925227) (lf 3416479)) (node (node (lf 14429905047) (lf 8265123241897275113548) (lf 14429905047) (lf 14429905047)) (lf 128107132035271) (lf 2039929) (lf 109964250480692)) (node (node (lf 2214797329) (lf 13557555274) (lf 2214797329) (lf 2214797329)) (lf 44535523155985) (lf 3285391) (lf 85766202163216)) (node (node (lf 8929043885775664726162) (lf 909804095509397516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827023) (lf 3293509) (lf 136349643374616)))) (node (node (node (node (lf 1138823) (lf 1116978477548437532) (lf 1138823) (lf 1138823)) (node (lf 12617949362) (lf 108862791794726) (lf 12617949362) (lf 12617949362)) (lf 1990885) (lf 3195219)) (node (node (lf 10537246853) (lf 918836583665762362) (lf 10537246853) (lf 10537246853)) (node (lf 12685107357) (lf 8707755006783841157158) (lf 12685107357) (lf 12685107357)) (lf 13429788191944845590604) (lf 107214463729680)) (node (node (lf 12550643867) (lf 12818571332) (lf 12550643867) (lf 12550643867)) (lf 129207314800843) (lf 16846119099) (lf 1008913531397734458)) (node (node (lf 1035927981061849222) (lf 108858027065412) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430036119) (lf 3490073) (lf 112163608428560))) (node (node (node (lf 1006706695) (lf 1008918473160097838) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925142) (lf 114361155321906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3539297)) (node (node (lf 10035389081661512728588) (lf 13690830912) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1597507) (lf 1990771) (lf 918823944382414872)) (node (node (lf 12684861595) (lf 76972189843468) (lf 12684861595) (lf 12684861595)) (lf 59928820162573) (lf 1056863) (lf 138551888470140)) (node (node (lf 1400973) (lf 129749620613202) (lf 1400973) (lf 1400973)) (lf 1794139) (lf 3506479) (lf 6715425574329711493144))) (node (node (node (lf 10268778631) (lf 9297996781644673400884) (lf 10268778631) (lf 10268778631)) (node (lf 16711622839) (lf 114361826410556) (lf 16711622839) (lf 16711622839)) (lf 9076870068535266164902) (lf 3178869)) (node (node (lf 10182836931262867980292) (lf 13691846732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12027736550504384708614) (lf 13724936103172250566708) (lf 981891931620196380)) (node (node (lf 1564833) (lf 14966669354) (lf 1564833) (lf 1564833)) (lf 114912858300615) (lf 8658067577) (lf 16644333688)) (node (node (lf 92487031319405306755432466) (lf 91268860657676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2072781) (lf 3350935) (lf 1008889885857677336))) (node (node (node (lf 11476770955) (lf 123157382692916) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 13288505414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315742763) (lf 3383707)) (node (node (lf 18143619751945) (lf 136353133035596) (lf 18143619751945) (lf 18143619751945)) (lf 14027399305) (lf 13872528070710259515448) (lf 1135006073083625524)) (node (node (lf 6509830161) (lf 14966980688) (lf 6509830161) (lf 6509830161)) (lf 12396644407632502292496) (lf 3178761) (lf 376848)) (node (node (lf 33538930286643) (lf 8707773006888699510796) (lf 33538930286643) (lf 33538930286643)) (lf 1585337444088922144) (lf 3227975) (lf 900818891990007836)))) (node (node (node (node (lf 1204363) (lf 1135017067730141212) (lf 1204363) (lf 1204363)) (node (lf 65424767508519) (lf 97867943788586) (lf 65424767508519) (lf 65424767508519)) (lf 1990887) (lf 3359063)) (node (node (lf 3154255887) (lf 1135017069743407162) (lf 3154255887) (lf 3154255887)) (node (lf 16980091037) (lf 101162854940728) (lf 16980091037) (lf 16980091037)) (lf 16980484325) (lf 113262784528400)) (node (node (lf 12550627467) (lf 12818907144) (lf 12550627467) (lf 12550627467)) (lf 8634004080183119200394) (lf 70926889558125) (lf 1597504)) (node (node (lf 12416508041) (lf 127550328922180) (lf 12416508041) (lf 12416508041)) (lf 2040023) (lf 3359007) (lf 136352864600080))) (node (node (node (lf 4765048839) (lf 15033172014) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 103366441533496) (lf 35737953558581) (lf 35737953558581)) (lf 7047274567) (lf 3342691)) (node (node (lf 1812111379) (lf 981902372551442496) (lf 1812111379) (lf 1812111379)) (lf 680003) (lf 7986896979) (lf 13087473688)) (node (node (lf 846764701413228684) (lf 1062954524816015372) (lf 846764701413228684) (lf 846764701413228684)) (lf 15906480331) (lf 974943) (lf 13825761358)) (node (node (lf 1941693) (lf 91268592222216) (lf 1941693) (lf 1941693)) (lf 16846119115) (lf 3309875) (lf 8264952076524132401176))) (node (node (node (lf 110511187370117) (lf 1008905279020466228) (lf 110511187370117) (lf 110511187370117)) (node (lf 1116994424628740248) (lf 12617416764) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 197920146923622) (lf 3424633)) (node (node (lf 3691192343) (lf 1008923977697722454) (lf 3691192343) (lf 3691192343)) (lf 127007083520135) (lf 7986896983) (lf 1135014318951071772)) (node (node (lf 1826971) (lf 12819333180) (lf 1826971) (lf 1826971)) (lf 113813078204559) (lf 8658034753) (lf 702645106632753168)) (node (node (lf 133602945179827) (lf 9395798028) (lf 133602945179827) (lf 133602945179827)) (lf 1826911) (lf 3473729) (lf 8265060162915189489688))) (node (node (node (lf 11476885643) (lf 837769590544482358) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311931) (lf 13556940874) (lf 68723839311931) (lf 68723839311931)) (lf 15906726091) (lf 13086515216)) (node (node (lf 12416458905) (lf 9298167932724164952142) (lf 12416458905) (lf 12416458905)) (lf 1663051) (lf 1153058410315186360) (lf 107214598045750)) (node (node (lf 319523) (lf 15570108479) (lf 319523) (lf 319523)) (lf 123159329751240) (lf 3178765) (lf 100059853537296)) (node (node (lf 64325524299827) (lf 11945787412) (lf 64325524299827) (lf 64325524299827)) (lf 2105569) (lf 3162443) (lf 9297969746852769595420))))) (node (node (node (node (node (lf 286725) (lf 8264979100320919928860) (lf 286725) (lf 286725)) (node (lf 64325524299797) (lf 13959299092) (lf 64325524299797) (lf 64325524299797)) (lf 942181) (lf 3490125)) (node (node (lf 15944059559947) (lf 1116992771199598646) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311925) (lf 950354) (lf 68723839311925) (lf 68723839311925)) (lf 15772246187) (lf 119859854393379)) (node (node (lf 3959660571) (lf 9298167937122211463254) (lf 3959660571) (lf 3959660571)) (lf 58829979607051) (lf 16980599027) (lf 981891933365026870)) (node (node (lf 1466531) (lf 15838576735) (lf 1466531) (lf 1466531)) (lf 12470512451469747699730) (lf 3490065) (lf 112155286831120))) (node (node (node (lf 1409359877) (lf 9298167905236374257692) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 111062083518506) (lf 101717107957927) (lf 101717107957927)) (lf 1990819) (lf 3318163)) (node (node (lf 13892706443) (lf 9298167921729048674362) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 7674755365147364638780) (lf 516143) (lf 516143)) (lf 7449960527) (lf 878287699444989976)) (node (node (lf 33537051025429) (lf 74773166702600) (lf 33537051025429) (lf 33537051025429)) (lf 59928820162635) (lf 14020102025499227619388) (lf 119860190797914)) (node (node (lf 127555698213000) (lf 1062958370959122502) (lf 127555698213000) (lf 127555698213000)) (lf 2040033) (lf 3162407) (lf 15033171984))) (node (node (node (lf 11208417415) (lf 900819993112264756) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136281) (lf 12348702776) (lf 66524279136281) (lf 66524279136281)) (lf 16577798375) (lf 3178861)) (node (node (lf 12013723795) (lf 1135030259721961536) (lf 12013723795) (lf 12013723795)) (lf 11953940561512599404548) (lf 68727597867109) (lf 107212853067804)) (node (node (lf 516123) (lf 14965833748) (lf 516123) (lf 516123)) (lf 1695823) (lf 2056439) (lf 1008926176385433690)) (node (node (lf 61026049810471) (lf 108860778528776) (lf 61026049810471) (lf 61026049810471)) (lf 15101288605) (lf 3506487) (lf 100065759117336))) (node (node (node (lf 1812045835) (lf 1135017069340753972) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550600218) (lf 15570108484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638241481) (lf 3219847)) (node (node (lf 12282175639) (lf 8265069198701746569292) (lf 12282175639) (lf 12282175639)) (lf 8486466154191170060422) (lf 16577781943) (lf 837768497676632116)) (node (node (lf 2214830097) (lf 1826884) (lf 2214830097) (lf 2214830097)) (lf 8781650092016033906830) (lf 3187075) (lf 1116976278524854288)) (node (node (lf 133602945163411) (lf 129751768203276) (lf 133602945163411) (lf 133602945163411)) (lf 1843423) (lf 3195205) (lf 8265105198911463276568)))) (node (node (node (node (lf 1106053) (lf 918820090991345692) (lf 1106053) (lf 1106053)) (node (lf 103366442524850) (lf 93469628776486) (lf 103366442524850) (lf 103366442524850)) (lf 876579) (lf 3244369)) (node (node (lf 9887797112474035109892) (lf 123157516910646) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685107381) (lf 846767997195878438) (lf 12685107381) (lf 12685107381)) (lf 1639378441399517284) (lf 89620666875920)) (node (node (lf 6107389979) (lf 9298276029010826690656) (lf 6107389979) (lf 6107389979)) (lf 99740291233316286277107722) (lf 16846315739) (lf 1135014320695902262)) (node (node (lf 10847144912192639614982) (lf 1826932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12618104422856248672278) (lf 3326229) (lf 524304))) (node (node (node (lf 4630683653) (lf 12214255662) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 101167015591986) (lf 135801968418983) (lf 135801968418983)) (lf 7852597349) (lf 3473761)) (node (node (lf 44531361898505) (lf 136352864600128) (lf 44531361898505) (lf 44531361898505)) (node (lf 96718788228421268288241696) (lf 1062960569982206020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943823) (lf 878301993096364056)) (node (node (lf 10478020867438799962132) (lf 12818939916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 59928551710733) (lf 17249050861) (lf 1638595)) (node (node (lf 12550758539) (lf 122609505812560) (lf 12550758539) (lf 12550758539)) (lf 2039961) (lf 3162411) (lf 7600761203478323494936))) (node (node (node (lf 1122313) (lf 7527109350565335220276) (lf 1122313) (lf 1122313)) (node (lf 66524816023577) (lf 12617023548) (lf 66524816023577) (lf 66524816023577)) (lf 16577781959) (lf 3211631)) (node (node (lf 29139004497941) (lf 927853686846767180) (lf 29139004497941) (lf 29139004497941)) (lf 12027736550504854511682) (lf 13724936103172250681396) (lf 878304192388087836)) (node (node (lf 1319067) (lf 12819152934) (lf 1319067) (lf 1319067)) (lf 43435743043599) (lf 2023615) (lf 1117015865977405536)) (node (node (lf 1466419) (lf 129751499767816) (lf 1466419) (lf 1466419)) (lf 1843405) (lf 3506491) (lf 918817891968090136))) (node (node (node (lf 2885902347) (lf 113261777895476) (lf 2885902347) (lf 2885902347)) (node (lf 9224227824150620029098) (lf 13288226886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7449976939) (lf 3506557)) (node (node (lf 7896026202252887867526) (lf 123158993305676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 15638012103) (lf 66528440393833) (lf 981891933230809140)) (node (node (lf 4362346521) (lf 14966931530) (lf 4362346521) (lf 4362346521)) (lf 53331750412305) (lf 3293443) (lf 1008892084880637968)) (node (node (lf 8929061900174174208146) (lf 936825693676273676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1843297) (lf 3342661) (lf 10469359644)))) (node (node (node (node (lf 1204359) (lf 1134992876326354972) (lf 1204359) (lf 1204359)) (node (lf 12617973941) (lf 127554489745446) (lf 12617973941) (lf 12617973941)) (lf 1876163) (lf 3227987)) (node (node (lf 13758603405) (lf 1008908577555349562) (lf 13758603405) (lf 13758603405)) (node (lf 16980091067) (lf 846770196219133994) (lf 16980091067) (lf 16980091067)) (lf 1639378441399468108) (lf 100066497314832)) (node (node (lf 14698127515) (lf 122609505796159) (lf 14698127515) (lf 14698127515)) (lf 129206509461643) (lf 9298289549712696230074) (lf 12483584058)) (node (node (lf 1515687) (lf 111055641018431) (lf 1515687) (lf 1515687)) (lf 1108007568553853078) (lf 3391773) (lf 113263120072720))) (node (node (node (lf 2617319431) (lf 13690830894) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 127555295051826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 3162467)) (node (node (lf 10035389081661512712200) (lf 1117004865827602496) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 565315) (lf 7986913395) (lf 918841536568459288)) (node (node (lf 10805813389) (lf 909832137485139980) (lf 10805813389) (lf 10805813389)) (lf 59928551661581) (lf 1007735) (lf 927853686511222860)) (node (node (lf 1941675) (lf 1062977062656868447) (lf 1941675) (lf 1941675)) (lf 12765696389844703002698) (lf 3522863) (lf 810731500105793560))) (node (node (node (lf 110511187370119) (lf 109963242897460) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416622745) (lf 12617138236) (lf 12416622745) (lf 12416622745)) (lf 1908841) (lf 3277173)) (node (node (lf 10182836931263069331460) (lf 1135019269706186828) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 118211393167559) (lf 2023543) (lf 1008913529384468508)) (node (node (lf 1269911) (lf 12819251250) (lf 1269911) (lf 1269911)) (lf 131405666967755) (lf 8658067553) (lf 16644595832)) (node (node (lf 92487031319406406267060242) (lf 97865930522636) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1679517) (lf 3375425) (lf 10201071640))) (node (node (node (lf 13624254603) (lf 9298167918430513791028) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 114362765934666) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3408255)) (node (node (lf 31337759285257) (lf 138552156323916) (lf 31337759285257) (lf 31337759285257)) (lf 128107132035209) (lf 13872528070710259417144) (lf 1135014320561684532)) (node (node (lf 6510092321) (lf 1564754) (lf 6510092321) (lf 6510092321)) (lf 114912858317001) (lf 3211529) (lf 98960341893136)) (node (node (lf 31339638579221) (lf 8707800028486463782924) (lf 31339638579221) (lf 31339638579221)) (lf 12987084341976450596896) (lf 3260743) (lf 7527082315773431414812)))) (node (node (node (node (lf 1597579) (lf 112160655638556) (lf 1597579) (lf 1597579)) (node (lf 65424633258023) (lf 101166478721066) (lf 65424633258023) (lf 65424633258023)) (lf 1990891) (lf 3424599)) (node (node (lf 5301739535) (lf 112162668904506) (lf 5301739535) (lf 5301739535)) (node (lf 1135011022429913244) (lf 936849885348102200) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 15906676941) (lf 119859854393360)) (node (node (lf 14698111115) (lf 14966390792) (lf 14698111115) (lf 14698111115)) (lf 8634058123378647646346) (lf 70926889492541) (lf 136350381572160)) (node (node (lf 15637733513) (lf 129749620613188) (lf 15637733513) (lf 15637733513)) (lf 1761433) (lf 3440927) (lf 1008918473160097808))) (node (node (node (lf 9597689991) (lf 16643981358) (lf 9597689991) (lf 9597689991)) (node (lf 31339772813337) (lf 12348588088) (lf 31339772813337) (lf 31339772813337)) (lf 7047274535) (lf 3178857)) (node (node (lf 3422724115) (lf 1008923970718318656) (lf 3422724115) (lf 3422724115)) (lf 1630403) (lf 7718199347) (lf 1116982327987077144)) (node (node (lf 270351) (lf 1062926485121916940) (lf 270351) (lf 270351)) (lf 13758980237) (lf 115457138689183988937637950) (lf 981902379597906006)) (node (node (lf 1941645) (lf 93467615510536) (lf 1941645) (lf 1941645)) (lf 14698504347) (lf 3375413) (lf 98966247473176))) (node (node (node (lf 13490004101) (lf 12080119860) (lf 13490004101) (lf 13490004101)) (node (lf 1531963) (lf 13288128580) (lf 1531963) (lf 1531963)) (lf 197920146923620) (lf 3449251)) (node (node (lf 5838675991) (lf 1008926176720978010) (lf 5838675991) (lf 5838675991)) (lf 127008023109831) (lf 7986667575) (lf 107214463729710)) (node (node (lf 1237135) (lf 14966816828) (lf 1237135) (lf 1237135)) (lf 8781650092566125297862) (lf 8657838145) (lf 810731499300257808)) (node (node (lf 102816485367955) (lf 108861046964236) (lf 102816485367955) (lf 102816485367955)) (lf 794719) (lf 3506497) (lf 112160387203096))) (node (node (node (lf 13624369291) (lf 109963377115190) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 13959315536) (lf 33539064504349) (lf 33539064504349)) (lf 15906726059) (lf 107212852977692)) (node (node (lf 12416393353) (lf 136353267253326) (lf 12416393353) (lf 12416393353)) (lf 50033081294923) (lf 2056315) (lf 109963377926198)) (node (node (lf 352291) (lf 15570821224) (lf 352291) (lf 352291)) (lf 123159329734856) (lf 3293453) (lf 109963377033232)) (node (node (lf 64324987412501) (lf 12348489748) (lf 64324987412501) (lf 64324987412501)) (lf 1843361) (lf 3195211) (lf 819740898383806492))))))
set_option maxRecDepth 524288 in
private def p15480 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd4e052835295cb14541e14105820a04ba2c3c09d0562161c05a4ae38a52166e2cd867095bf043c1dd4adb81be03ea56ac55905612b3628083ba956b0c4404145878b0e177a559c55f056127de2af82b113e72b641fc47c1826227cc1fc467b8b2a177a33cc4ab039916962c785a48cef18642f543b98a020ee233ac32d14c5002606a8009011d003600685a28ce7053431d466d886e2c02312c5010c4919ae29384330a51079e15581e68b170f7c2c54667856e2b32096c16b025919961508ada8cbf0cdc572465b80521f022b8c0710ae1195e1538ae28c670a8455942c7856e0b1a313c2b713ed18961f08ade8be70ae42f9430d805e2b52159c2a10565072e15381ca835b05fc0d642cf85720b3a16ac2b905a908961528224831f05f40c7418d82fa06320e6c2a703990aee15d830c83af06040eb41d5830207522f1c2a115690abe15082ae855b0a841564387857a0e1a168c2b905a10b4e15c82d2870b0af41c243bb87c20eea1a8c3e506a10ede1f083b68b3f178c2cf45e18bc617822dbc5e30b6d0536319814c8b3318cc2cc46078c66181a305c6330c15175631986248b0f18cc2c345958c6616522e9c5d50ba516062ea85808af717542bd400d8c4e0032308c6270c2115fe313857e8c37189c30d45c18cbe170230fc65f0c3d1946336866a8c4719b431146058cda18122e5c66d0b9518e633a86388adf19d42b746218cea188230ec6750c39182633a86088b9319d42e445c38cea170a327c6510cad183e32d860e8c03196c30044ad8cce12b2306c6670c1918de33286368acb19942b246138cca184a29fc67b0a7d18f633b853e8c7719e429f46398ce614fa256c64f0959104631c84108c6f18dc20845a58c7a10422d1c63b082105362d1814c8b4316840a6459f8b4a05322cec59f029915be2ce814c801b15bc00645658aca0032132c2a304c9099e151826687730f841dc438f87c60e3a1c8c3e307210d4e1f2835286170aec185430f85760c3a184c2bb06110e2615e838887eb0f7c1fa43f187be0fc21f9c3df07e52bd60bb8af495e70aa45794271855209c2556c55f155916ce16085b295bb0b0456e4a27856e289a282c2a30a090c76160831c8c970ae4325436787da0d9a190c2c106410c6e160831a86330b0418c436187da0d821afc3ed06bd0d961f6836484670aac1194237855608da11cc2ab047109d6154827484df0aa4137426d855209b20cac183032907a60c381e883db061c0f642e7857e0b9a1cbc3eb072d08c61558230846b0aac11a41f1830e07c20f5c18703d507be0c381ee836306140d842e9857e0ba2172c2bf05c90b8615f82e085c70afc171431f85820c7a1e1c3e907852bde15f8af6961b03e431685938cbe164a585c02f05912c2606a8b0795c20b22582c0c101a5171632f85c49607045409e4b0189a22bfe1648afd8bda196257dc0bf01a52be62c6865895ef012c22982e885930adc1644af587be157c1fa459b8bc6166a575c17715d52bce286826e87f30f7c1fc4af18556039c1184aef8c5a197632f865c81a70adc01780d315c20b22576c113012204f2575c3df0abe0fd456c82b088a3053c0ab8100889b1144226855283a706040e94ae982f20402138c50d04e12b9e02985798c8a189c2bc4ae3813a0732139c2a904e52186154850d04e521262aa84c90a4d2116218845a8f8705fc03481ac8f8310c416447b58f861ed43e08845049e21223e0c243048e21823dac7c30f821ed412287b68ae30aec23b857115c52b9601682c695c705fc03881ac8bdb189c2f6458d8c4e1632570c5ef0b1f17542c74ad78836107428b4ab38ab20aba163c435058d16e633285b8956329a42198a6a84470a9411145778aee179a556c2a115ad27de01482c683cf008c44381e7046916ce03b831a87ef19d42d9412d87be0fdc09689f38c56165e33685968a0f14242838428863b01dc18e49ef93e62ac44f78aac93e727cc196832b13ed27ce559833713e52b7e08483ba93df0cbc19589ee95bb01dc18f4adb87be05dc56b83f715b3177c318c6330c612b5e0bb82b28a0b1414087826495ab07fc05f80d48c97110c01e82d48aef199c2bb456b8bd215ac325849095a7159c2f242c3856e0b0a568c47309210b2e15b82ca959f11d42484acd858e1254565c5e91593196c3254ac78a42134a2b6c56d0cae134a2fec5fd0cca1792513c437005e0b2a2d6c0c101a9162e0b5814d07ea167433a8628892f19442c54493858216b2202c497080a124a2d6c48701020c722d3ca270b4d0d8e1f683628ae715cc2d64ac58b5617e631385f88be319942fe45678ace17c2513c6650c7d190623a8473144d16be33285ae8bff16c42ff46198ada18622f9c43d05a516ee22d85698ad219022d8c5690be516a62d486670b7515c618685710b612b0e24a8ac18bfa19943234603837629522b8c5710c052afe33285a68ca718bc2c2c6530b09221e07580e90045038e07280e300451f262e486750cd10ac615082b08f871f24443824d04821f0a443c7c9110e08fc3ec47c9849608f412487c8957b060c20e81e5032907d60fa8abf158229720facabd040607d451d4ac183f228c255fca3d157b29340fe8a2e9577238c1b8879a9573092412586c0858b0adc1624ab7956e2ae401289d2957326ec55bc027005626e255ac177055d) (q (ReplayFast.packedGroup 6 0x23525dbc43f03192ed626181ee8ebb05a40b9816f0eb92ece2578428976301fc1df831e975f04240b58130964705a45914bad8ab62d4a180c2b90ace18dc180864c83a712ec0e94bab86860dea5c6c02717192d5e1f583ed16ad2ea601782c90bca16e405f81d316b2034a5b4c3eb07da2da25d3c57b0bf519ee07c867b055d2e46091851907b52e1e1a48afe811f023c1654b81887e00dc0c64b69887e10f45abc95115ee25aa597c1770abe0acc56c8af4964f0f9c1f582f501fe0eca171c3eb07da0b8a3f9c3e707da0df20dcc1b912a9023e2f78581011d04163f98105058d018e018806295ff00f422182d2958f12e456385ac8c2f0bec1d9460195de13da187c0df02e2155c58683f480070cac23986170c3218042f5830f00060b1a57cc0370ac915b62b685ea92ef0cb416545b387d20fb419f85b287170fa41f68081090e0c821a6c33d12ed028e1c6838b069e0d3433940a18142028c2b24ac795f2134a11ac235046e07740c984289587029459342e385e20b8a4bfc0c1097200321dac4bb017e0b242f285ef0bd616e42c783b492ef0fa41f6895788fa0c62171c04305c524f628a812104e50a4e21a856a84e30a4c138492f807a063242ac25f0f85210e243831e9057102424845a380d611cc2d1464d887a00e4169461b840e2b1c09586590b1a16b22dec43f1681168e19782ba8ae70cdc165454b80fe020413944cd89d22d5a25fc06b08e60cbc56182ba88ff06bc08e826c876b193c0ea830d0506134a130c18b09e9086e195893c83832b542b785d6836305a4597418b8bc2198a03ac1b112ae258c497821b12b20ed410a894112ba07ec05f8963056e065415482ab00ea254c130882b1086062c0d181a1172225fc48e865b01a6179c078856904ba13b422d407592ba07ec05f8b8708fe01d44b6898508da0cac21a81c0876b06ec497421b843610dc4c5421b9282255c10d897685db15cc2f7421b83ee00bc05f8195043612fc0e98b690b7906c60d8898a838300bc15482cb0bde17a42c78ac901aa12541448b76836324bc5c08977174e24bc0d881f312c625041768ac703810bb60178afe83d315942c441c1837625720d8c2a9055607a40f580b9003a107425a841f082a06c44a9854b038204ec14f41c1931625dc4b189410a3207044c2847505da17b41da8323144d0bb615b819502fa193432c85a3092a1334221843f066213b44b4897f12e20bb423543b58c3617b41c48a27076a0cac56e896c8a97262c4bb8963128225742a58855170306fc4c2454b8a9615140df853290ab00bc15482070a422b1c42a88630cb209ec5c04ba7931610dc4b14b7d80622df22b5c56b05952b1e25c8ac6974b11d42474075855201d2268c4f309a10046008801d013111fe154847f00e915e6028857908b12e8e21e8458974311d44a7c42d087a116458984908bff17fc15d4195929e066c0ca4b9f90fe091c4574b9d8aee0b225cdc029059215dc02845f98bf2168a5ccc5f3172f159c5cac5e505912e4e2b685f6832b06545c8c97f0862258a0cac195129d2e0e2e2859c96d7106c25140c5818a15920cac96312fe06544b48b83123a06744ac8b6b0c8a17b4164802f12812dae5b584f313152e0e21e82b71706196a5c7c03900a52db60788b6c891b123431b4b8d807203dc029407580ea06c2046c06901192e2e1fd837e97130b2c5c1cb830bcd2e1e1548b85890e02040d84b838ad211625c0c58d01a92dfe23b82ba8f3318642fb46658abe19923cbc3e5014a0532229c79711b20db43cc41958556012e229804b03292df60318b7b802a02625bcc43d059d2dde141889896eb11f42514b738376085a5b8c8c9048e22125b7c5b70a7d1ff613d88548fe701a404747c388ea1f0a3f8c7f30fe209f43fe4b6d89da097216ac43d00720b525b5c43d10892da62f682c88f73211c3dc824310ad2d9e143863296cb0a8c281863896532ca442b827d10992ca614082871125130e2618b2896c7140c294466187f60de2208c619082101ce03d80730689187601b802900a615dc162459589b2037c2ad817101f216442c985950c3a18b4330839107f213dc166836908ae0bea5b0c1070a0609925afc29710c10e3e06f84d9071d2d760e7821495c70a0c5714b5b910e008c0ed823496b3091c06e84db04492d5e076839696ab05c407d4b5389b213d25a8c11102790a4608a829102792d3e0b782870ab209241574b198ab2140458c4b4d855204540b04b2b822a09ca55ecabd16552d2e48587a906de23fa55ac0a715692d262e585d8968f2cdc1654ab382ee2aca3cbc36b06e21e5a5a2c7a912160dc447a4b438116059c1b88b1f0ca7194c05a45c781c2137c0a685c7044516862d080b4968300dc0c74b3f819e05940974b3d8a0214a2282c1d10a09228e281850111452cee2cd813095c7041c2818ae302612ce604681058b0217ba065c0cb02092cde22d8b358ad2179a587cb0f05652cce2ed82b29663188c3154b2f856204c42cc85de963b041c58e4b2d8222044c0114b1d85062c72595c22d03d916862c285a0965313042a94b278956072a592c02d011d2c8e083827b02612b561448ad49643027405a4b1f8aae0fe258ec50304cd2c6e2ac8b1985622c5e2948b158ca217624fbc17713ed2c4e2b486489623194c1fc4b0f8cf603ea580c887046d) (ReplayFast.packedGroup 6 0x178c30785f6908710bc421460f8c32266a2fac60f0be917f64b289870bfa00b40df89308bfb263421788ce861700b418585fd05952de62fb86190709134610284d0932306ec4c84943928625924cdc3851335210e198884307ca0f7c198837292070f841f183df11b60e944814943931a10ac4bc8677005e250a185c3e507c20c2a467c9790cef0b2433b8384908730cc161410b8062042a1c2c4b907c20f8c1c2407780ee008a3bdc3e107c612e4163867707090c261f283e108e60c222f1c3e507c62de2185c06b061506b601c82d0821701dc04c406f8b5e01bc0d6810b0ac916760bb85e2817702f405d80bf0b39114e3bd845311a60dbc46740818102210a61aca0303fe28ca0f5c4c303d530ce30785e896a705cc2ae8b53056519e605286789863093c597476789321d9a616c4d909ed30660af83648723037c1c84c0d849e2ab25f2c9d303fe275a50ecbe51439041619b8104889f113c2a94bc1978211aa5b7cb2916dd2f760b982b096df22c413c889c81cf0f9415384ab16de073206bc0e7020103465ee82b2800b035c00280d0905309f44144807900e30324f9c5571195186e015861a808f031c02341af835e30b23d8c48b0f611c862ad872093e305b460c49ef848e27ca1a9c4ab06a5028e1f280a2860310f418049ed93de27c41988335064e27b2617c55b07e92abe56582c293eb22d444f827b103d27c64f8832906662aba4f8c9f1064a27d24f0c9e3064a2782612cc2513b530b608e8898985700bc5034c298536085a613c3370ccd2dfe0388b7e984b293c1968a52801b00f400640d3818210dc0694c23886e2a2a610c0370072285260fc43508622a2260eca83065629da5e9c33117a5301e25c84d28dfb09ec37e4a95807200dc54a4aef805e19b23d8c43515611b063d886c08dfb041c0d846c196ee301a357c6c10d5e093c37e423584a2300411a47b196ee05bc0b487b0900f2bbc13e8289100d2bbe453827b104d1c36302862a8d831c3436047938ab62bbc5d6476b8ed61e4a5edc48106ae0c6258ecbbf028609923e0c1750f81205e14088948f83022c3e0418b83162f6a3bbc79305161dda3cac03d031d1e0614387948ed71dac3b682830f011f263e48b1c84ff09fc14088168e431574390412f851604ba3b5c27d05121daa47dc36d11f5306e264855502e6092c5b38b5383162d4a60cc16f02ca1db260bc4790945226614782728f2b0a0444c4767893a10a2300c55b09b218023afc75f0ece1e4412687608ecf092412587668ebf21e43bb824f0ebd1dee22987948ee70dc445a47698ee60a1c14487688ee71dcc142877a96f70b6c026400f801e2dea60ac4750ccd304e14c813c8d5f1bf412286ae8e431554463470d8e42090c3864c1184fe224a607c55d055d303640888970506231a402cc0d104209f44024c0d97ee09ec4504c0b84fa200a604cabf0b79300e50581ff14712f9e601885f113209fc4094b718ab6157446147c78f8e09143eb489191222dc25bbc17702d605c43d64b5b97762d6a55ccbe710bd006600c8015001e0644443804c8dd7232c5bb881283cf2eec0f346b38d662ae443c824f0d551ace3758721049a1aca405c279050a0a1c4054c078faa0594408467b81be19ea602c24b11112f4e21a8bd29807300c3fd827b10a5300e142827910110386070858a8f931f245b1412f8a020424097458b8212162a37ec6b3048e1bf25f7c169050a0aba5d9c24b17dd212620e841f0965166e067828502ca0abc2ed85df0b2616645d9412f825e166c4244bed849221e25f5c557019e2fb22cecbeb0b392d3e2a4854d03ca300c11c4261849e2d3c26482609807055c13a4c018306061c1194bed82ca0fd4316862b0b26165c5d9cbed01f119a63348526888b111423544b189622eca33dc16f019e0a1433d4bff8a86153412c84fc97fb013c16682fa8a4b197432884c90a4903b6076823897f728245fd8a8a974f2e9c02845258a4a14dc27a4bfb83fe28da5fcc1d904292246127824311212fde1448ad897eb076413849f381ba2efa2f1c55f13e6178a1c8c4d907212fce57b82fa97e3136c12384f697df0a1456c4b3d81820e1a497c443125d188e31185d89677042459d8b3c97db050c0974beb8b8a2efa59ac845166a0b0a437c86f0ef20dbc43a4be9872e0eca5f3c7d7049a23225f2c1ff13f52f8e53489e7065a29ea172c2e514d20ccc4f34be1806e2f4a3d3c5a708b11e8e3d187a706d61e825efc8bb06de230a5eec18b09ed2f6e2aa84c909e919ce26d80dd0ce52f662ad817107f10bb61768bca97af140431c4bd5804e271232ac0a10ca92c3658683f895b32bd456c85e28c0318041fc4bd3805201442bbc5770c4d2bbe57783f897a30cfc18e4bcf979e298419789dc979f0cdc19589e085cb0cc419a89dc8087010c1724b47897602fc0ea41d3817e074a2e3c431168d10961f185c683cf10940f34667886a199a268c42f09a12af621684588c3710cc30d4047808e2af22c3c1730b0d2f360b583f492ef00b44bb4bcb88622c2a5e4c42d17451e5e1538796978f05cc5904bbb81d62eea5b0c28316c12b560b48ad48cbf0adc32f465b856e196a2f1c55f0bc52f162188626978710dc16443118622029c1b04bc1888a111c2a94bbf89b6088a5dec20513a1011602281609777064411b4bb986e2))) (q (q (ReplayFast.packedGroup 6 0xf3436786450d9a2d9427b89ef088e2d640e4843b017e00d40c680d50b1a16aa393c73f07361c9a3a2c6c50eb605c42ad83f50c6a17843a24669857e037c06e86688f2b093c38e47638ab60afc27a8bad09b619a2322c2bf09b2136c3224745981a1c720d8c28903611ca656a871c8dc302743704725879e1c9220dc3d508351b6e1e986da8da30f4c36845238ab2148a387c5010ab2149a36fc2a70dbd1bae5a48b6082bb05742a946b789c208ca35ac56d05851a5608a826c8c2b1a5436f46118c2a184234ac09d0d2919de2188ba28aef15dc029467588861e52338c5470a6519a638784cd0e8919860ba80b48ca705d432983f8801b11cc006464985821c4400187268c8b1b3426686d288d7022c23541d983b20842319c28316c50c6621b83188c4f05e45a64619979e2f8a30ac28908a51846229880b0ff907f63088a0d03fa27f2308c1fb040e28ea2cec85310be21ec13e859c8c1f14bc29585528c1b0a0c3e445fd852a2c0a2fbc337065a26b223dcc3514d511e623c847b0aa517d606e824716a916c624f849b0851168637585a110120a2445445a184f620a22cbc59714d20c9453d459786620c9c5304317814e0c5a2a8cc1f14d210b4533454390ea0dc43bc453d8516226a29ac78110bd075625d81d48a4b10c421f8b8886c7049c05e80d4862f0c5c1b1450f867a2dd2274c36f0fc50016583800481db13a4076448d886612e42468c0689c703745c189ee88d7041c141813088a71fc4405827f1001112626181f0827f105425140b791221fb2059c0b3027e02da223c2a501ba167a0d8c559021206c21ddc3f916620eea132c53704c903862ad80e0888b0dc43e04421806e10c45cd42df85020b7a20dc6b70d6a008a20bc41717da1f8220bc24b049e1eea1cac323072a0e12194c3290cea29da194c329066629821dfc47d063d0ef62188c2287470ccc19b8a82872b108420b84a28463076c1184393965a04f21c2c3fb13d90d561aa82eb067619821bac16f02e61d8a1b9c47509290d7e0bf80690ac900360be800c866b2ce4313431d95a617ca18cc97715fa301a189c559049618cc2ed85250bb10b8625c838885bf1324281855503a2090433485c30b922c7216bc09d0b410b4622482e08237047c08d4077806201da165c527162a303a0a0c6710bc20ac208dc11b0045034658b82ae8087165c2ec8ad4801f05641e1400382422b92000c2cb07ca0f7c00180d100020f2c47e40018596003c1f183df0002010c16f4001873a0da44a1800105960e6c068800307be05041af82bf05a20f2c3a8414181a20b2c0018001001e250c1ee83df0a8615242a88bc107920f2c16b88f280070b2c1f083df02820e6c46f82cb02820e6c1f283df11b20da44a18001059605041cd83df00060d7c15f872905a1000e4a1800102820e6c28c800f131a0f841ee85430a9215441ce8bc1135626cc1e48385133a305c00189b682830f8c1ef82cb02820b7e1f183df11ba0b2e1d282ca85af26ac192899c85970e641e282ca85a30d7c1b182df02b20f0c167c50f0a2610a20a0c00f00870eb41d587e7120a0f8c1ef88bf0a7a050429a804281a30b5c4814043849e0342000c979131a003c0218319063a0be41678b7900010b3e4ca8313124900061f283e3059e0b442018001007219dc490431d86320f941f189a51366267421b8677070a00043cc82d086330bc41778929133a26cc189c02905d310dc33b404380860f8c1ef82e9078a2372174c04305970f841f188da8087003c4a183e107ba0f7c1b4804305d20b2c18e833506320c7c03d839b133a24541b9836506260ffc46f437387c20f741ef85430a922f041d188de866b0b2c00783e507c60f7c191833f133a24d419a82ef05f2265449080b100720dd42fa82d0866b0ba41f083df0732237a18ec2cb05d2010c007894302b201fc18f8321067e267418e8369066a0e8c222846b08920d9219ac3e107be237a18ec93507c20f7c1d082f9124202c43d24313872a0d740b042cb931a10dc174804306260c8c19f8979070a18642f58a27059600b4496431387c20f7c56e831312760ccc1cc88ec862710dc1c286190bd60c4c199802d05950c4e21b892d005e19da174c39905d22634021833507920b041cf839d07360f2c18e83850c3217ac0078943131a0f7c1b484a30e520c4c4db894d0662289a189c46b088a0dcc189431d87360e741cf82e900860b04007894306d226cc18e846b088a0c4e2248312863b0f7c394837285d3250c021833507920c741748331066624fc1e584a2866b0ef41cc83cb07360e7419a4373888e138c2144335922a003c4ce894307ba158c5e0431398322fa2021c41b08fa0b5c189831500860ba4198896485d30f941ef839911cd010e007898d07ca0f8c4db89b5133e10dc1c286150b6219dc000802905a224ac4d382f900850b5e1f083df07320e6c46f400f931a0f841ee83df0bfa210c2fb891506e60c8c1938335133224d4007839305d2120c240855307fa0efc16b831511bd0efe191839b08a50ba61ca891507ba0f7c5e88add06ba0b5c1df816107fe238a007c99907c60f7c0078add07960f1448385211321003e1f283e307be106c481831505d223e41e3800e86e726342fe842f07ca0f7c1b9860d0c221924322882b157917de4c685fd108626542fe898d1086) (ReplayFast.packedGroup 6 0x1b940e682a70ab2052431c8185020609b43848717043e09f4518416b83b205ac3794131850e04c20ecc187041d07562eb83f70bbe0a9c04e81730cae08840a641c18ab22f7456a868e831b061c0e88a3082d7061c0fa41318262036c14382890d9104360c381830219052e1d28732828f02140e140cd83060332098c6e90dea09f4373412d8a060bfc56f412184fa2f72087c187030a0a5c579410d84aa1ada06dc187030a0a5434a40cd84b611a40d340b384ca088a010c1210041027e2e28b5d13dd0266143882080870a0c4314021830e061428a827480071cbc1d58002803f158427e401b854204240e04013805215da005c4db048a13d2001c75700061cba003c1711619000e1cd874300060eb4397400380060264003810d0d721a9c010801b003e004c346804300160dc420d40438042006c00f80130116106a005c68d0d4e002c317858502d62c84354400b8ab62f32003c09900060f2c00386d502ca002c31483cb07a230bc3a3400b80060f2c04c80070daa059409880df07c6170c00586e3054e15bc08181070e262fd41388707039e091c5df400b80060f2c00380db0dc5001e003800307a21d32003c1310132010c00181710ab6037c1f183d5185e18b430f8391013e001c0058369057e0b0404d834b06c21cdc1b8869c813f18b42e286290d22027c059856f013a1b1a059c103021e1b3c1388bf5039e27bc366409f854e1b1a003c171185e18b430f838f07060e042ad80df0212001c005c00b0b15001e0b88c2f0c5a187c1c883d50a32027c33e8795007605c406f82b5000e1e4c30080cd085e051c32a84d2813f05c4617862d0c3e0e4401d862f0b0a156c28c86e1013e022c09680b30f26051c30040b381ee02ca0a3c42f172617ca098c0df0132010c00183cb0dbe1b2c377810d0de2156c30a858a821b0f44001409987b2000a021c04300060f641e886a70d722ecc38e404381be093426c80030e3a15740b7867b00862ccc12685930cba03e410384f4808705bc2ae824d055e177c31883d907a22bd436b400782e203e42c9862d185d000e00380030dee1d6c02186c5049a1c742ae859b0dba05bc126866907a61d4c56c8c2f0c5a164c32e80f9040e1d8a021c043000f001c04c83a90e9a1c741438aea81331af438e81310006001c359828701320432098c003000e1acc38e85590b35043636d8ad90e9d026614384c90aaa09840b785370595001e0018007075a1bb2003c0030d561c740018879049e001c59786f0800f000c1d286ec8007000c1d48003000e026438e8257075a1cc45978aeb048a09f43808711051e076204cc00300870eb439a400780060eb43954003800e1d341d280030da1002e150871c8007001c0018753074a1cd2001c0070e9a000c1d287248007001c001871d051205a416083a50132010c005848b070a021409881090c91002e32482890ab205a4160800b1675010e021871c8133001c001871d0ab20c8c091801f00260b0408685990cde18cc24580990709043600380030e3a0b04591800b810a0e52001c71d051215640b481230d721d3c12782af0bbe1664001871508d61a82001c3230582000c1ed40078e8a002c00340db813a1a7a005c55702d60fd431a85e10e51001e35e875702e21d142ab80070b2618b41fa40078e8a07cc15f810d099a1e540c683d7079a001c15f84cd09b21d0a003c1710aae0fd4316865d0c3e0afc26682c109ee036c003800b02fa060434386850d06037c187839116aa03542c484970ace17ac326865b05fe2a6454982271535036e2ab817107ea18b432e84f5098e131427b86290c42187c15a81470a7210ec06d8b5501f2009c0a5838f0e721cfc1dc83b7017a0c0c2d280d48297009c21d80c10b5a16242b386130c6e0e1c253864d0721036e15a814301be036c39c873f07722b341c383030821051e2ab817107ea18b432e84f709ea18a4310861f0c620f7c0a3830703aa03ec0a580df06010c1e0b8855707ea18a41ef80f9061e052c180cbd70e7d051e1c7873f0a020ee40a3863a83ab009c262862d0c3e18c415a82c1018216b42c484970ace184c2f582e1070e196c28083910c7600e43268997060a15920c6c1710aae0fbc15a82bf0cfe191436980df16aa03e4027802707660fd431686290c3e19743048391071e12f427a84f7087a00e406084c70b5a115c2c482fb0ace184c31b856506d217cc17083070142129c1a8410d8d5e05c42ab83df056a0afc1fa862d0c52197408686210bea03ec366868101b2050c0a580df01b60f5c1e687050e061c1c1cb8501159a0ee426b8639060612f427a84f708760e1c2638410821b05c42ab83df03e60ad42e2810d097a063406e84db13de2fc45ac80f909ea060405f842f087e00dc01385ad0b122afc2dc863707ea2edc0ea862909522d920c6c557021a12f430f817103e60ad4366868107ae0fd4381862b0c0a0634060802701aa162424b858d0ace184c2f58659070e0e445d68c2d087a2f2c263864d091a0c041b58338897b12f426284f4831b0c3c2d5410d8b8a187c0b881f3071e043407c80dd0b5504360b8855707be009c1fa86290c6a063405e80d50b1216e40868727021e07542d5c70507361c020eac4db13de075427a410d856a0b0400183cd0d9e19fc366810d15f22d620c6c621004e0b041dc87270006)) (q (ReplayFast.packedGroup 6 0x62e2188b88830b068c4ad41778052263c076866c829710dc0a540ff81820d7a024c177128a03fc27684fb130201240c241878fe625d20c2cb6912ce2cdc5e540ff92f62514060898f01da062c15e817707d20fb407f818505f22c9c0c3898112ce25d44a88b69009200bc5e5817d007a17942b286370ace01942368b87064225ba0c2c91f128a25ec4c780ed031605dc0f9819712a2063c0c280f104ba068c10c8967130206761768674831f05f4013803901820af41f483ed0aea15ec2b386130aca17bc57f82c100ca0c144b7834d0636262419182c712cd06160c58945123e009c5c740ff92f62514060898f03160af40c2817707ce0fac1d980ff0292259c48f843700720b242f281b312aa06ec1af8932831725ec15e8185131e03b44b58b57128a043417180c11302247c0248089004e062c2f2865b12cd062e5b4817d157e18dc2b28bb7019a06ac0dc8988830f06740bb4185931e257c103894483071484333417792b6263c1028944829707fc57d4149829200bc014891a8293251c0138922824310c459a4005805e0012087c0b1066904361f583ed05de0b42076c4b912f50336239847512de0e2c4aa402180422072065c17709b2062a059c417116e1f3c1268858800f037c0034089806e00e45ab4049885e263a010cc0b101900360f881ed041a24f2005c00d0186002c14d87588017002c379400d8d460084191800b001a0d1c06182770de60a64147871b0db21c5c0b9804907921d22024c5590562176432885df0baa140c0d88625163619ac5688ac116fe168c3e4402180161cec06186f305320a3c36c871b0e2e022c2ac86fc80171a8c08686d902ce033438480ed0092002c0068347018609dc0c3871b037a06ec15685db0bbe17042ea80b30196022438b8021021e1d243ac81b10c4a022c2b840b38db2030c13b8187030a068c12d86bb01ba033c5fd89fb056a18fc2d7820b1806089c05987c2821b033438480490d46030c13b871b052a05cc15687170bae172428283cd0e9103b60058754819b002c08687548093002c0c381830476012435b8af10d7e092438f40498092002c0768121019a1c6411e86fe82431ac411e86ac81db1c2c11e871e8017002c11d824b048209340a4400b8d4604840618277030e060c38d855d17ba2d4c2ed87410cba03b40058708824304840a583ad0e59052e27681f30186061c0c1825d01da052c14e871b0d761d040e686d88297132439186c31862052c3a8412d85720b2a090ca4d030e036651781ff13fd032e0c28a1e811307445174049847e1c22006c6a3001a1cf41b7836d0e960f3c39d401b8ad2063c10c845b16da014a006c00d0e96030c13b89f70e350036024873d07a21d6436c86e509560f94006801b0e92008438b8503020e1c6c35186d902ce1b9425583e5018609dc1538187030615640e085df0bae1e5c31c80d909ae075411c870880371a8c36c81670dca02740618277054e106421181090a021c6c2ac81c10036175c06c863909ae075411a8708801b1bcc3ac86a30db2059c37284ab07ca1a240618277054e0a7c38d80210ab207043a485870bbe175c2ec8501010e02242cc85d50c160fdc32886390a4e14a4065866b0c4a0d4c33c8441096e0032024c0c3053a0f3c14a86a30e7a1cec38b87590e3604842ef85d5078e04b43a440458092011216fc17908a204f2169c6350bc23032167ca5d03fe28c2054c0a900450b2e2fc82d2858303041c442bf8a1614ca15ac45f08061172157c44b089d062e125818b16cd000e00185b084ff000c3b34077800601da13ac003059d046e001811a84e3000c1c9426d80062cb2132c003160108d600182348033000c00c426380062d6a130c0030961094e0018506848f000c44340e38006038a011c0030045082600184288167041c0e882090b7e170c2e480b284630cf44ab422797ca27a20a4c1870306052437d4225832a25440b0415d82b60572090c5590241088e196830a839b15740e641c7884e071a110c17706e903a60748230843f157c4f941e7895e0c5a0ecc00112e5075e1528672839b093c33d41c789ca079a0c6c28b17d505be152842482d709e413f41118222304a06dc0a916f5033603080cc8187030c1ec80c307a2036c38d414995e21ac206dc6d9030e06140618af301b609ec38b40db81b61d2a098c37113ed036e575871a81871d640b5871b018605a40b9816f0d1e1a2c06d825304ae096c34c86970d260b7c35240c3830e061406184ff0a0609bc38b40c38e3615640b5823b0566030c129825704b604c438481490dca060c0c287550de6132454b81c7151d05262eb85590dca0a9c3aa86f309b613244c9863881871c6c0b580c30d46052438440c38e3615640b5823b0566030c2ed81cd0d16063412c809f0d4906362ef85990e3604c4349818d0d32036c59f868e839b1b9404e82b30bbe0a9c35d80dd029a0f7c1f1874b0e820e8439640c38bb6171438d816b04761b940c381850286040c13680c30a761c5c351827d02921c2411281c7144105260c3818301da043412887410eaa306c37940c3830e0614081826d029205142eb83f70e3615640b581a10dca0a9c0e681cb0c7211040ec874109be13740eb8187138628c45a085a90185075e13e813104a21be2061c2630186075a0ecc187030603b42eb83f7028a) (ReplayFast.packedGroup 6 0x82c1f5407980f201f21f5c879108e091442b4313953e27ac1998a9c847f1ee418987cd047e21fa1cbc35900d50c7e45c866511e509ae13583ea84e72a8c553832b155509be3b487770ed905761cb815c837311d4149407b80f60c7a0afc15f03710936139824d04de1f52126c24d04922312139c87910ba093c3de426f84961faa0d7c20707d9063643c88cd031a20520abc6650fb901360d7826f03be09cc011815702b20132201cae708b10c5621a831505910fb62908ac687d7121428b43e989aa101c26743e7861e07ba004c0090ba20a321eec0ed03e2105460b426985861794508826914a10f1e4f3812b14150f061598b7112150ee640b88b88767214413e8876875309e414388a0872f0e5c458828b10190e8e46b88ab051220621d0c27d11490e5e143828510390a0644b8281118d0e565948b6f10cd0e4e44f88b504fa23da1bcc28f17f104e609c87d484d3159c57f4099813221643fb828910d907f6114826900d5067e0fe819e8133026445c828b101d0266142809881df03bc09e42e585ca0de21c7c1dd042904e63b0836f0fa104d609c813500d50e3627487648597153416540d583de212406a438b8f5624341b78900871300bc584430f818e0c3a1c3c54f0a8a13f21c2ca1d14590e0e1348135053d0e06120831e86f3298c1d189e283db10f40f64241890209021bac8ef0f420dbc474436b849e2fb21a9c41316d50ad615582b4860700b41814009825600221a8c28911250d3e411877106de20921a6c54906c90d2e40f88b511de2fdc47b423d84c608f209fc41f027d0d2652189d9065a28fa138c0c304e1063e017818e82ef00bc0bb404980560122082c02d0209078628881e0801f12bc007433580be0164194c00b004503360c480cc862f0a94271406f82fe01ba05dc2a50175038615280e0823f0cc408f41c183822912163c2c7062e0a1c14487f886430ce438683f8863715945ca431790ba0a2c40842c7904e231c142887684cb0b1c463412f8d821f544638811118204bc462423d98020992105c20b047a301218acacb091d0c4e3dc823d04921f12073c0e700d50c3e064806a86170c2c40341e183c209ba185c805061503462ac80d08087010c425416b82d614f2186c27b11390c2e44a880f050622e20aec7f510ae0a24433415b87860f6a08bc287062503be08b80ee822b037c58740ef82b6057408a80ee860f0fdc33c411f886a2abc24840cd832a033208cc41d023e0f04011811915ad06e60ab8083048d047e08f811d0a2d046e1558247004601ac064823881cf046c0dc40a5814a039a180c32906022772148c215052207c2182c1ed13b10c0e01789d286030ca44f042ff877a1ad2176c43f0f4e16f2038c47700e20d242ff8b8685cf21a4597885885c7234c4fb88aa85c3169c33a42d38b1e0d8a168c2d10fb61f1412287cc85a32e7c121824f11110b3e21b87b115190b2e2a3848904c503be0928516802b0054077412f819e04ba163c85d09922312162c03b05cd0b061d583ad04b90ab629682ac856b098c05140d981b229320b8c1710ec10abe19d837a855b14c4051429d87fe05ea131c4e709ca0822120c483014508d61b887a281df0074077420b90fe090445741ed805a062a0f5c1370a8e007a09bc5610a6504ce09b813300d507060e08a0683ab00dc21f857883a7081452e41d18efe1e741228784801300ac2c6857f0011073606380ee8383081454240b791221f1c05b408d811a0d7c2be41b980fe0c7a0d5c2d317b1067e1678a00801f0c54289800f06cd063e21782c8821f00a4199810e830f10dc585418583fe074a0bbc30d15c22f0a03ec07d00d501161288262807700ec022416180760aba0a4c03b03d5049601d8478821b00ec31340fb8076183a076c03b0891035601d8bb481a700ec26140cd80761132051c03b0aa501ae01d8160809302f409280d4807725140248967005e0b1401d8967064a0cc41f483ed131208c44b74049931e028c024896b12ce10dc2f282b700d603b40698989019a067c4a8817d0111034e2b3803b00d60fa41f6823112de2e1c0cf89508147179c2b4896700d626045b4884509e606844ad404985c601aa01dc967030e01ac17c898108620b8c17a89a1122e013c02483dd129200bc0d582c9136226bc2f285ef0bd612e406085670c26163c327838705c203542688c07071a04240b280fb0b2218842b7862500760d3c2f94089888618da035c945123e01ac02480f7131e259c069897a80d7259c48f804900d613b40bb406b923e05244998089130204344b58039128a0adc012891300920f9c1f583ed131e25ec21b80ed178603045828aef0bca17bc2f5835f01e203d4309858f0c9e25541d98b3d071216b4603838b05e60424280855512de25d403580a301621a6c2b24089928a0adc01289130092022421881b901ea070419182c9131e25ec2f285ef0bd603b406085f10c26163c3278aef167a0e2426980d506be13c4084850112aa0e2c4b7806b0aca103c0be82bb01462d5a0a4c91f030a25d40c2818f13020d0c0a48945038301241f383e912ce10c432d898f12f617bc2f580ed0182163c32784d3172203520dcc04912ce10c4582897a831f063c4ba41ab80922c144d7418f87ce0fb41a182f306f106160c285b312dd06160c2898116d2247c4b38029064a)))) (q (q (ReplayFast.packedGroup 6 0x20c0468065015604440b180d10bb60acc46140d18fd2027c44740c991f61e8a041cb7100660bec1ba83b305b60c2c1388163018e22cc3ee888b01060aca063cb2f0ee61e1a00bc215039e0d4c09f84eb0ac607cc2458a55002e02ac09183cd0222058c0aa8125094610ac063825f165613fc18082fd0192087c3328321051a0b242f685d0818f158c1ee801d077e0c02055c3db127a168200bc34b0222058c063400d86b60bea004c1a1000e0eb412e839b009a06dc0de81bf0476065c0d182fb001a0c8c1eb83c90012005c1d9803d858e2cbc42f40178186122c00b819f05b2000c0f28be70d822974087803d04ca06343ec403d95d6243c45180d0801329541f582ff13c603ec0f8825f0011005e1c58b4b0516132452e400d800e06841d681a305f6065c026856304ba0aac0db81bd037e122c11d813f001a048c1e68017168a10940cf822b007a0c0407680ef02c602344868117118502361b88b2f0f1d01964ed8333149d00f60cf8ab7006608640618375021e0b6c1c981e30046019416189dd14ca27145118a0314260af406080b1006e023200bc23b037a001c1f5826c801b0f6c0bd893d05fe2d14212827f033e07bc1f3801d002e02ac1ae8300800f0d040268563032e0da40d081b7037a06fc245823b06a604fc1bd80f903e6094412b839b05d613ac0198ab7042a073c0068123079a04440b1814f02a2054c0aa80db024a128c215803d05fa0d5c05184ff0a2e031c00380c98836230c1e089090bb6177c2ec85c50baa181c32883b7159a0ce429184b9028619b45df888e800f097c10f8665000e0c8416485ef0b1e174c14685ad14ad031e45a86650782055c44588f10107027c2ed403d8186020c01181df0836003c612803d0742230a01ec21f0cca0fc431688851192027c3eb400f916a1994477400d839e2adc1bd813f06d208ec1ed817b127a003400780b9018e0324251842b01fe0d641cb822512c601d415b82c912d2254c2f2803d06bd03fe1a5815b0a920d9c04d8c2507e6201c332876a81f30dec1a3804d0ac6065c1b481a1036e06f40df848b04760eb41cd82eb05822adc15580ff079a09a417e847d06ae143c5d8842b027a058c14882810456028c27f80f904da0ad420d828711850ad610f80070642081c1648ad3082103e655b8a4f01f2276a140c19f04db03ec42f42698066030c11d82810452036c138826d02c6054c0418291004630940f182690a6a106a140c23b033e1a541738c250b3a0a0207fcab707b624f40078be70946293c4ed842b01f30adc1648a0114ae28844e18c2101fe1792003c21f0cca0fe4003862d0776164c0a180f90fad0a4618f82e7116a199408b88f08223044414842318e42155c48840a9814e02a2026c04d074e08c413cc23b083908c61d5804c81db0d6c11840e184f2200a026c3d10476107415a825704a2068c0cb804d034206f406181b7037e0bec07083cb07b214ac297817b042a0ecc187852f094227d420f823106b60d740768963066601d2070c1a3009a068417d839b056a095c12881bd018606dc11d83cb07b214ac29780e1061f0aa40f0840681c306f452a84a101c10ad60d18197009a1264250849d034206dc0de81bf04761074297852b07b2030c17d82c10556098c15a842104c20d6c5a782ff168a0c0413f42ff97ce2952161c3bd058617942f78abf0b022c944f289b90b7a275213fc86b17ce043e52e89db0996293c510810f138509a613f80fa81db0c3c076404d894212740db81bd009a09a449e8af316be056408e83bf07a2030c1bf837b075a0bac12e836703ca0982134c04d03461264250849d037a030c0df83d107960f64295852f032e0dfc1bd82c105d60d1c15a8be717b6293c1de8c2504d1001e45e80070fa509fe13c8665114907c643c80fb10ba1edc2ca885a81f72cbc43a40cd98121792026c0fb034206f406181b7037e0aa40f0850d04fe00cc29780cd009903ee1e884a106fe07c40de821509820e3c0df83d9079612d40f981a306d2128428c823b075a0e6c1bd80e112ba03ec1ab8c2514ba0bfc52740e1842a073c0708319082f10644094319863202744198b2f04f620c218cc4170f1d07c61fd84a106fe06f40618215039e06fc1ec83cb03e60da4250849d0a3208ec1d682eb073609441bd81f104c200741df8367013603844ed8a5d14ae294c18c8a4e81c303844fa83f38d82109c33283f30c5a18bc2e285850cc2022c40a87ff13de1eb2213c6c1084e02d404584191021109e2c185850b8a17741e08883118a27bc3ea40e1884e19943be87910f121e2c070876c884f1e3420b876e872f2ec41cb44258a860b9a211c66510bd108629580fb02c212ca1d9c9c30766284452c8421149d107e0df8300883b22b459788e2865b0cb44f442478162247211cc2470471043e034810e8837232c332890c88332cbc4124417965e09ec3c143b393b602c452a430d861a22c2140c3b305020a1c13c88a687670ecc42e404d82c2013216bc2a705ad105650482071515104e1a0837e8823286c57f8a74881f2b1433a440782c209fa004c12b00110cb61968a7c81cf11f41ac80e68807150c43543eb94aa2a141038a0685170e2c437828b069d0c2e1ed893d0615024604882de864f0cc41938aa084a700dc21f84028417094c2994091812a02440718ae880fb) (q (ReplayFast.packedGroup 6 0x1f6070807d000e256203ec0e101ba08ec1558001042e01f206ec3af0476038406e82ab070e000416840e180ea0aa40a38b85130a258c04280e1005a25b44ae898b08e6060a06ec12b027e06540d2891d006e068c4ac807512c60aac4b880dd17a60744000898482570bcc1fd812b00ea25744b1837f08260df419d8985068e25b421a84bf0a42262a09fc1a312b20aac23483af047e068c10b812b80ea06940d18963032a250448e8959006e03dc0de8985086a0cdc009410792a606e44c240dd848e25c2059c437076900d615b80390635009e21984bb004e02cc0c38aef0a3a146c2f280350bcd02861978ad080db00bc059403582ee052c0b285b901b6041c0c284bb017e060401782b70142099c23a8637006a04fc21d81d6806b00d403685648143136c15280dd017e060401782b70b9a173c2e585c50cba053431e8ba917e2028421d846f039212b2090c10716c62b8c306866f06be00d40a64051978a17bc2bd85e5157e10fc01b8b810b7a048430e812b00a104fe223866317e104f609e80d5881a0352059c0b3178504e62188138827b10cc2698afd0cbd022615c80888273134c57e865a818b11d40128292807f0bd401f40bd857a031202ec4a1017900f602e83ef0079032655683c0806300c4064408d86760e5a041c08d010504ce2078afe824f096414d80c2824b0514222400988ce0022071c16502ce05a43b040bd80022352024c0bd03d20122058c175162202d2031c0290a4901060588be0807f018c5be803f008204ca062c1810189006e2f285ef0bce2afc2bd801a812b05e400582950bfa2bb404a80e2823b287c5258ba11481030e06181ea8237057c1658236823302c40ea4113885a11645898ace8187030c2b0846108ca082a05ac0b50cc20172088c5410ce1043e17e8344811f00b404741038dd62b52070c5f7043624da06dc1ff168d034e456881b11c206c447240a381a609ac051406580ca036c14280e081f7307453140eb98062a32073c2cf156100761e185490039036e608880c81ab10cc24a8acb144d03460148b9c816710dc2b640918b26187c56d8bfd072100f6110803c80bb088402e816d0f1902361d483b880bb088401e87d480872f7c3c7403d82ea05c2010c75d0f5900060de8000803b028c22a827480030eac000401787de08c2000c3ad00010026231820880072ddc1fc4001800e085c1d2800700ae017400084a1001606dc0df85630012017c17c82f10332000c3da8a3d148a00f4437802101f5000e24f849b055608f41318017046e08cc00e83110006057c06a84550a92152a004c1bf006600042508563000e015c43c805d093e126c005800908c60bbc0cd8003002e1ed41364017855608f41318043003a0c4406a8232801306fc0db84a1021e0bec0d381170012000c0e38ab50226047400b8a5d14b213cc51e405d868200060038000804706640cd8bf28003085c0038001004600041e9805c810721b442c827d109d017602b811104d9015e02b805d03a6280202ec2030402283202bca3d149a081c4ff4023801606fc0bc809115da2d4402e80570045011e126875f06e202ca000c047074a001c000811b024a034406d8083147a023400b40db80b2064407580da81a30e940038047024a07d400580010236126424e8263177603440f2808317ce28f2068c26304120984231819305b21152041c3a5000e011c09281f5075a05ec00580010556046c059824d0ebe0dc40df81c105e60bd40d38033045a039c041408d836e0462023c3a50236100c43a83ad0222108a000c11b074a001c0db81bf024e0eb43da8047168a28f45f3893d00021b040fa81cf01a20f6c04688610f3e222c3ee8835020604ae04e8316808f0e940038127023606dc0df812503ea0eb43da8a3d02f6070417a82f317ce069c154893d008e0f6c24c83970692003a093c11b074a100c43a83ad0f6a108a092c37b009a070208dc007042d046649e83da8107309408882030105045e2318193034d044643c885f049e1efa068c36901a20c4a087c2fb0096069a063c5c513dd023604680c681ff1ea41b688fe81f70cf41b040f987f6104a077c43d0b8d03b6054836481a3081c4e9833314050326054807706c1006600c811a8087079402140ab95762352053c029005e26ea032c84d10ae09ec3fa404d86ea08d4064404388fe08e2010c15902a604f2003c00707a6001c1e7804d00ca001c1d283a306a606f40ae81b70042078449e82a900860e641d381bf06f213ac1fe83ff024a0c041548bb1077e255c44c82c5014e0d32010c021061a0d4412f82830041027e45688e50512206a041c32d14d501960d181bd037e068402181970765010e1fd8007800e0eac13c4017802e114c308816a802f1844021845280130e6c57b400784f206f400481a1000e08540e781bf0066005c1eb849b07360eb402680c3036e08ec2b186c1032e068c12882fb076605ec16680650106168415481e100060b6416e816107162d2c0e6811916e201ac04d809f069e0a24093888302de22fa04fc3f5165e18b409c861f013e0e4444040838d82030c2d081e100060b641c58b4b16e2020c1a782891185020e1fa8b2f0c5a04e404f8595110101964f18a070256105a00bc00904a2065c00381a1009a068c09f839b075a06dc0de81bf04762adc00b8b4516e2) (ReplayFast.packedGroup 6 0x2c20188b50492011a005c06100620e9402f82f105ea0be402681990015013617c8011028a011e51f80651491002e45a87df009a093c1218b45001603a444640318342000400882f105ea0be453189e3005a0b94077401185ea001c1d2806107562d14008804f0fbe22d401e8b71049e04541cd88ea80230164030807705e20bd40d08a3f008e0ec4008803102ba03fc12788bb06da1e3a008c01100fe0a6410781db016d011e03b82f5034228fc02c806105e2013401881990756011c046c0e9016d01de198800100ee060c2cb811114b6081c54640778002060c00082f900b2154417a80fb021601dc09180b90711001e5318007034a06840464007940e2a140c385eb0c9e069454080071506057c1f485210c05001e615800703820532088c13b02c9033e067829280870e94021409994c6281c4e48a6d01322a1207ec24f0fbd010e0a0804281b70cc4014811f019f10240c540ab80d202aa05fc52114b1023e067808e805f00bc05f40c3949e29ac2908a688167036c54640a38456028a055c47512fd00ee01d832880cb292c0328135030a0c12032c02d13b100561d583d501660964003811107b204dc284850d04aa158415f825b07a205ec1bf80ab073a005403240b3828a030a032c06502e20b8a013c02f004d017607e829c805f00bc059405180ba28e2024c3ef00a100fe014803e806b00a401a402b805601220a3c433035d00361ab800c828b000404341419696093c0b3413194d60814501408d811a2a0203ec07d13fd02360468a44817b0a9c04e8146814f029c05e41198c82199a068c0d11505002e00581188013002c004411b8016046a00ec00b00390066005801881db002c0764031801600c2054c00b015101de0058076808b002c022412980160822081c7af0fca040c3e5411997fe03b2069c337005a06e2050c3310281027e0a285b71585021e45681290322021c47288d50f36238c098828710ca02ac332823b04ee085a043c19111c61e6c0ba812911ca0634470832307ae206c45680d3013e05b40438b19023227dc239843306de028456082ba825306441ea837f07aa23541ec881b03221e6c055808b14c6278c0dd81bf036a30ac0944191831a23841e9881b079e0f4446a88e5115a05a60b481b102da0a241978b18831b0f14456818d07960f3404f418d8f36238c4fb83c9177106162048292818b0cdc06240f9897229fa068ca851392281c0138a34813310dc0688b8c810710f421f8a9080bb01742508007000206dc0de8a31042203e202ec185000e06dc02e81bd1462084404186950131017602e8185830a28d40df89d7066628ca0c2c00106462e2a0c1c331141501c65388a2b00e2285a077ca851502291453684f301dd04a652a8a8314522a142908128816707ec05941818fbe033c40f4165867e042a02ac7bf00aa1fea09fc9bb040e274209ac13f13b102f60b28a0280b713e42b14039807202f202ac17900aa0b7c02d8270821f16642ea810f175d01061998040825311d418a40d981b204d4094417793a608144f4417184e60c9c55483251549024604885da82db2b543118624824b155c0928b4282971e040a5416b8366085a0aac0070385052e42f827d10a5018e19b806281cb0cc4292408d89e62a12044c33b01190156072805480e705f40444067860601ca024c06700910506218856a826b07e410289fc8253283451d81f701b104860848444821f0214087862481b70814505407f95720dac3df824b0fd901ee0b182b080e727740158a0280d701cc03f806a802b2ec409a807b002a01aa013c1ff004d02fe25d802d056e07fc05f806d030e05dc0aa814b0bca04a42aa80f30b72048406d41198ab20504387408d8926121c04640cd819a196a012c025085a04620b3c38d0fd105960178bd482c715742ac891082c30fac5428a07150629541f68a7e82bf06ec1f5415d8fbe1f8c1b6876482b70a9415082a310f9055e14489f682ab12ec0ff8aee82a727045de89ba82a30b845e440b1880205ea028c09d016100fe01f8050804f00fc0134121807e04820a7c03f05ad052601f8316817700fc05d4147807e167a0a2c03f0a7d006e01b843f003503e61ca869502b900fe4b28149028a07641fd83e307be03e417a803f073e237207cc1d907f603e44c683df02a20ba40a389a305d60d54469814f065626d20a3c98d02a20ba44a581870bca159c0a3892682a300a4017891882930524498414583b2052407c898d06460d0c19d893f126a24e40a285f10bca289c496414983b226340a481510866259401683370ef6088c4d4833b02a60f141bf415387c223420a8c0f9130d05264b2898d005a0ba407c89b5029217942b3815105d6268a0a8c5e3028e26cc17b8926829f0ba44d4414d886e2f0c33685e7081616ea07cc00101f207620a4c4350ae5051e1f283e3035905161958308828726e44e28337139d04fe51f8337149503ee2cb80fa80eb193401c8ba6807f01d401f407980ea01e209ec07503f9007603a801c814701d4051408d80ea023209ac075070104ae03a8134820f01d4120410180ea0ab201dc0750075038e03a814880d701d403540e18072004a06ec207066e148409e405580aa040203ec4f31419008607189f1004101d603e81bd00ea01f40d9896301c203744b140e1805a041a06ec3371309))) (q (q (ReplayFast.packedGroup 6 0x48c0538039010601b4045816080730b94017402b85d601ec0cb803f05d6011c12c802704ae00ac2a8836902460fec10a81cf002a00e4020836907f6029c0428bab068e00dc028805313a226ec0a389ca80a7308403a806e80a329d4502814714dd00de4e28a13006e297a020c0a700a2299a01bc03700e900e601e8551007100ae52c8a4f1386284401b83fb00e600f41a38bab005500fe02382590532009e0438059004e00fc020805281170cc406740538042065c041808b1512273c5418029943200dc0148a8d14b6154402382151416073c0c385ef005a2e6c0a6858f0af602bc1b1814900a5022e0cb8083014e01b404589bd01ca2722045c0db14aa2a1429080f9027101b65048a8b01162a04036833101a9020e2a88a691426299c061843f157a190c0da8ac9174a288a020c2eb008201ee5448a7314d22a34505818f0bce15a433b4041807e009c1d2805905d615440cb80a70082014403d89c313a226ec290806d0972272a03dc047042a073c1b480851842033c191837b068e0054037807300ea281453a852100da12e45374075887e17cc03a81330bf6159c04e857b0c7e02d45c7845b018e160a039ca0114ba294418e818e80df2e6450a405194122a2c045806d081a0c52020c047042a073c05382eb0aa200840cb823b138a284c52f8a6714d6020c0618c2102fa06d40208a23064611d41bd8347025a12e45324041857206d400a8a23038a11d41b986470ace2afc03782d502de16f201fc1970aa22adc01f82e500a2009601280cf13ca273450b8041150101464f389cf14320234541402f956e00bc0678025804a298a01fc2eb06d22adc2a8802700b200840cb823b007e2a244f38a5b139e282c50c83c7151a29cc54a8a69071206740a68b9b015a02ea01fc551004200e60178ab7002a00e4015803f137227544e989e91842094c5e180f3173617bc169814e807f0cdc067402b856e011c10a81cf13862804508807b13b630840be802b007d00e64ee8a6b149e280c30d8a64805f27945048a8b14b2037453340278376011c1068277032e00bc01c82e5004e014201cc1b3007100be4f389cf130600ba013cab7004a033c0134039808e065c1d2829b002a005c023820d04a20a3c0ad807305d6154401c407393ce00bc4e74039808e2adc1068093059217942b3802701320d1c1bd82af0646190408c807313d200e44e84073859217940a684c50a3613bc04a80730149026604a8aff0c9a26f204ac9df01a62892013c0271399024e55b89c51426280c52f8a6713ba29ac5328083144630840be82b9015502360208a68804b27145098a67004a2772028c0d114c500be5058a8d00a200bc534408b951202fc545407b949e296c19b89da80ef058c159407180f6093c2eb8307020501861bd8616808b08bc022404d91ea03f445a401590661dd4026884107a220f42af806107b200541e587ef04ee20ec1ea8121106d0186026884100c20f643f74061907e013442083d1107a1dd4030836906e201c441b4061809a21041e8883d00c2011c2af824b17de177c318877502e60fe2030c145024e01dc046404d81161fbc1e9883d009a0182045c2890eea024c0a2883d024a27dc045883681270e940434071879e01c41ea884080e320f40a283d700e21fba046c833107e02340d587b2811b1dd41b883d5106d01de03b8257185101de42080618eea20fc03087b3186220ca030c0771066018412b8047010e032c1cd883880c305e4046882f01ae0184043408d848a2cba03bc7ef028a01dc41b883302ae022e1b4807080ef0dc40ab883280e32b5414485df021e0f2441d406782620cdc0bb4065802a1584093829701c5005e3908163002e231201cca3b145a29d45438069007100b6534802d1511017e04c8a44804f08345458a09004e28da02cc257008d015e0598a4a80ab084c06c8046809f015c10b804790be013c02383d110f61fec1e7886b02d20f14439404f87a6011e43a804f0ab6011c43284030ef205d41e483d7073621cc3fd887102122f3431a8055075a1efa02ac77901be02f4416404f90be013c43c801510f6011c20180590512015202cc879009e005443d804708060da443a81451566177c1e483d70ff6043c439405587ae1fea027c87510be09dc575404790be011c3df88750abe1de402a887b02ae1fec02c8ab30bbe18c4027405982f2052c04a85fd021a021404d865280ab011c43a855f0ef205d44fb827700b218bc31a85850bc20acc11d882d178e021402a808b07aa21aa02cc55f0ef205d41fc404f8ef205d458f4047808e21e4026c3ab010d011e0d588748063001c4e0402d819a2862008c9bf0017283c51580cd1445001e17a802d00160c8c003800105f2024c19a806103420bc40cc81b5002204741d5803080230c8c03880108063023403f402d83420be40168a3f0002002c19182f114ce29a44b08a5f087a2f244a781130c7e190c23784711446159c55f8ac9080a06640d98a13149e054457f892f0a3e087404f402d8002002c19182f105f200c44be8a711512279432f802d0bca17a40dc82930ace2afc5648a2b08de11c420281990366285c52c864b15fe24bc33a851f09be027a018c031033228540f689d48063019c2924011867e29e2005c1a100220bd4005814505c9002e01883a5028a018400882f90fbe) (ReplayFast.packedGroup 5 0x14640dd81b305362adc00583ad00fd002e5258a1f13b211d46138a3e800b0eac0d981bb000a07cc0018551075a01fc50f89ff13b2002c09a8a3f00d2023a002c3ab0009002e2a88135001a0bac0054005808e0a64002400d938229245258a4501b628fa005c9c11482038451f4005836606ec023828f04ee0eb41d28563000601542a881a7008e10e4019839b000a045c11781dd008a04a4083800d0016079c011400b8c3200540d3818906d2002c1bb800f119227dc485400f804201540e780710fae003c07b807d1411003e4e684f313a100365258a1f13b2034c51f400b809a003a002c1a7009602dc4e08a1f13b227fc5238a41147e05fc03480c10069000e04381a10006002c04b800503e60eb41d5819705820864005802b014e15441d2839b047606ec00682eb0022005c19883ea802f15444e28a6705da284a008c03d116a1f7c00780c9168a0244475400d80c200441a3800d026626f45098b970c99002e00183d7001500464e38a1514e2033452f400b800a07cc0cb82c1043208ec001802b156e0e94012836905d6003c0058619079a02040aa400b800a07cc1d683ab032e0b0410c823b000600ac2a883a50736048c17d806106d2003c0a1861906b20f3409580810452002c0498105044d003650b813314e1000e002800303e6065c2a880a7075a0e6c1d282c1043200ac0dd800d027e10540cf81cf075602140da8015001611d400883eb05d6308400b83d500c20d1c01b80cd00dd005e00b82c7009209ba008c0a10105003652c801b149d000e00281f3032e0034160800304320b94017802a80070044175800503e600cc0068197075a0b0405882290456055403c8019000a07cc1608229075a02c41d28369047610e400183d5011218640074003802a056404d81a903e60b041158229075a02c401083ab074a0bac1b4823b00b6005c044801d014612940e585b507ee18c42eb800300ee04ba008c00d033e0012006c00503e6065c0138033075a004400682e505f6060402e834505820f54114829f070601ac0144011937627e45058a0913a6018c501400d875a0bac00281f30aa2009c0d98ab7032e0e6c16083a507560864115802b002214641ea809300c204040068619023100460f98219016200cc0d98ab7053e078c09e80a906f60c8c00881b90125009e00281b3156e07cc113847b01d60e14013865f0a32179414f85af10a9009e0138226805700b44e7401b9386284400d82c88053078c01d402788f603ac1c28337182900160d08005010d00962a882e500490016015803f008e09640138123032e154401c8a89139e2a0c5058a69005203d400240398aa2)) (q (ReplayFast.packedGroup 2 0x1402a800308ce11a4000800f002a066c0198017016e0034005811b0012120417982ef01da010c02f40178062292c51f8a1f018a2762002c1a3000700040018005009d00560b58046802307cc03f400f96e6011a006c1dd008d002e0ed8046800b001c00280030016007c2a684e100ca0152005c003000a) (ReplayFast.packedGroup 1 0x4380070002001402740018012000c00284690002039c02b8153036606ec0cd801700ce04c400880f100260bbc6104009875a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15480 : (runProg 6 (evenMask 217) (s15480,get4 s15480 0) p15480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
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
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  intro h18 h36 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5127 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1300,(R (R (R Z7042 u18 18) u74 74) u82 82),Z1300,Z1300⟩,(R u108 Z2498 108),Z3665⟩,⟨⟨(R u65 Z239 65),(R Z5602 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1507,(R (R Z7275 u18 18) u82 82),Z1507,Z1507⟩,(R u113 Z2738 113),Z3922⟩,⟨⟨(R Z612 u74 74),(R (R Z5836 u56 56) u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1874,(R u63 Z3127 63),(R Z4432 u36 36)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6224 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2095,Z3380,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1361,(R (R Z7191 u18 18) u82 82),Z1361,Z1361⟩,(R u113 Z2535 113),Z3733⟩,⟨⟨(R u15 Z315 15),Z5679,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7689 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u86 Z2799 86),(R Z4036 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5991 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1923,Z3195,(R Z4548 u96 96)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6576,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u108 Z2273 108),Z3464,(R (R (R Z4873 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5507 u56 56) u87 87) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1398,(R (R Z7229 u18 18) u82 82),Z1398,Z1398⟩,(R u49 Z2609 49),Z3794⟩,⟨⟨(R u1 Z415 1),(R Z5743 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2953 113),Z4116⟩,⟨⟨(R u15 Z730 15),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u110 Z1964 110),(R u127 Z3249 127),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨(R u86 Z1122 86),(R (R Z6752 u18 18) u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u110 Z2331 110),Z3566,Z4977⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5540 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1452,(R (R (R Z7249 u18 18) u82 82) u98 98),Z1452,Z1452⟩,(R u84 Z2682 84),Z3863⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5780 u36 36) u56 56) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1812,(R u127 Z3051 127),(R Z4336 u87 87)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6193 u18 18) u82 82) u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2025,(R u127 Z3291 127),(R (R Z4740 u72 72) u96 96)⟩,⟨⟨Z1268,(R (R Z6909 u18 18) u82 82),Z1268,Z1268⟩,(R u63 (R u15 Z2417 15) 63),Z3619,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5135 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1309 u18 18),(R (R (R Z7050 u18 18) u74 74) u82 82),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u49 Z2514 49),Z3680⟩,⟨⟨Z258,(R Z5615 u36 36),Z258,Z258⟩,⟨Z1516,(R (R Z7290 u18 18) u82 82),Z1516,Z1516⟩,Z2750,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u15 Z622 15),(R (R Z5863 u56 56) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1892,(R u127 Z3152 127),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨Z917,(R (R Z6228 u18 18) u82 82),Z917,Z917⟩,(R Z2108 u42 42),Z3412,(R (R Z4853 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5191 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1370,(R (R Z7195 u18 18) u82 82),Z1370,Z1370⟩,(R u113 Z2540 113),Z3758⟩,⟨⟨(R u79 Z344 79),(R (R Z5706 u56 56) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7710,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2821 63),(R Z4064 u87 87)⟩,⟨⟨Z682,Z6019,Z682,Z682⟩,Z1928,(R Z3201 u46 46),(R Z4574 u36 36)⟩,⟨⟨Z1023,(R Z6607 u105 105),Z1023,Z1023⟩,(R u108 (R u106 Z2281 106) 108),Z3500,(R (R (R Z4901 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5519,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1406,(R (R Z7235 u18 18) u82 82),Z1406,Z1406⟩,(R u113 Z2623 113),Z3811⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5750 u56 56) u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1736 u36 36) u42 42),Z2978,Z4134⟩,⟨⟨(R u15 Z734 15),(R Z6144 u74 74),(R u15 Z734 15),(R u15 Z734 15)⟩,Z1978,(R u127 Z3254 127),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z1148,(R (R Z6757 u18 18) u82 82),Z1148,Z1148⟩,(R u110 (R u106 Z2379 106) 110),Z3589,Z4989⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5555,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1479,(R (R (R Z7255 u18 18) u82 82) u98 98),Z1479,Z1479⟩,(R u84 Z2693 84),Z3873⟩,⟨⟨(R u79 Z550 79),(R (R Z5793 u56 56) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1817,(R u127 Z3063 127),(R Z4378 u96 96)⟩,⟨⟨(R u15 Z761 15),(R (R Z6198 u18 18) u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2030,Z3320,(R Z4754 u72 72)⟩,⟨⟨Z1282,(R (R (R Z6916 u18 18) u82 82) u122 122),Z1282,Z1282⟩,(R u127 (R u79 Z2443 79) 127),Z3635,(R (R Z5051 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5144 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R Z7177 u18 18) u82 82),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,(R u49 Z2524 49),Z3694⟩,⟨⟨(R u86 Z281 86),(R (R Z5650 u56 56) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1532,(R Z7353 u98 98),Z1532,Z1532⟩,(R (R Z2776 u22 22) u56 56),(R Z3980 u72 72)⟩,⟨⟨(R u79 Z645 79),(R (R Z5872 u56 56) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1901,(R u127 Z3163 127),(R Z4476 u36 36)⟩,⟨⟨(R u84 Z951 84),(R Z6495 u98 98),(R u84 Z951 84),(R u84 Z951 84)⟩,(R Z2214 u44 44),Z3432,(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5450 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1388,(R (R Z7216 u18 18) u82 82),Z1388,Z1388⟩,(R u49 Z2544 49),Z3762⟩,⟨⟨Z366,(R (R Z5716 u36 36) u96 96),Z366,Z366⟩,⟨(R Z1630 u24 24),(R Z7752 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2849 127),(R Z4078 u96 96)⟩,⟨⟨(R Z695 u46 46),(R (R Z6035 u18 18) u82 82),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1936,(R u110 Z3219 110),(R Z4584 u36 36)⟩,⟨⟨(R Z1075 u87 87),(R Z6652 u122 122),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u108 Z2285 108),Z3524,Z4917⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5528,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1422 84),(R (R Z7239 u18 18) u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u113 Z2635 113),Z3823⟩,⟨⟨(R Z482 u42 42),(R Z5756 u36 36),(R Z482 u42 42),(R Z482 u42 42)⟩,(R Z1787 u36 36),(R Z2989 u42 42),(R Z4152 u36 36)⟩,⟨⟨(R u79 Z743 79),(R (R Z6172 u18 18) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2001,(R u127 Z3261 127),Z4718⟩,⟨⟨Z1236,(R (R (R Z6763 u18 18) u82 82) u122 122),Z1236,Z1236⟩,(R u110 (R u106 Z2386 106) 110),Z3603,(R Z5004 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5574 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1496,(R (R Z7262 u18 18) u82 82),Z1496,Z1496⟩,(R u49 Z2705 49),Z3879⟩,⟨⟨Z565,Z5812,Z565,Z565⟩,(R u108 Z1853 108),Z3082,Z4408⟩,⟨⟨(R u15 Z765 15),(R (R Z6206 u18 18) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2045,Z3326,(R (R (R Z4765 u56 56) u72 72) u120 120)⟩,⟨⟨Z1287,(R Z6999 u98 98),Z1287,Z1287⟩,(R (R Z2475 u44 44) u46 46),Z3642,Z5103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5148 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,(R (R Z7186 u18 18) u82 82),Z1341,Z1341⟩,(R u113 Z2529 113),Z3703⟩,⟨⟨(R Z295 u72 72),(R (R (R Z5660 u56 56) u96 96) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u86 Z1543 86),(R Z7589 u98 98),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u86 Z2788 86),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z5959 u74 74),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1918,Z3177,(R (R Z4514 u36 36) u96 96)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z6539 u98 98),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u108 (R u106 Z2269 106) 108),Z3456,(R (R Z4864 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5496 u56 56) u87 87) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,(R (R Z7225 u18 18) u82 82),Z1393,Z1393⟩,(R (R (R Z2593 u82 82) u98 98) u122 122),Z3771⟩,⟨⟨Z406,(R Z5724 u96 96),Z406,Z406⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2920 49),Z4108⟩,⟨⟨(R u110 Z713 110),Z6071,(R u110 Z713 110),(R u110 Z713 110)⟩,(R Z1945 u46 46),(R u63 Z3238 63),Z4600⟩,⟨⟨(R u86 Z1111 86),(R (R Z6714 u18 18) u82 82),(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R Z2318 u46 46),Z3553,(R Z4969 u36 36)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5533 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1435 84),(R (R Z7245 u18 18) u82 82),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2670 u20 20) u36 36) u56 56),Z3848⟩,⟨⟨Z512,(R Z5764 u36 36),Z512,Z512⟩,Z1797,(R u63 Z3024 63),(R (R Z4178 u56 56) u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R Z6186 u18 18) u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2007,(R u63 Z3268 63),(R (R Z4726 u56 56) u120 120)⟩,⟨⟨Z1262,(R (R Z6905 u18 18) u82 82),Z1262,Z1262⟩,(R u110 (R u106 Z2393 106) 110),Z3615,(R Z5010 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5584 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1501,(R (R Z7269 u18 18) u82 82),Z1501,Z1501⟩,(R u113 Z2727 113),Z3885⟩,⟨⟨(R Z588 u44 44),Z5824,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u108 Z1864 108),(R u108 Z3116 108),Z4422⟩,⟨⟨(R u79 Z785 79),(R (R (R Z6211 u18 18) u82 82) u105 105),(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2078 u72 72),Z3357,(R (R (R Z4823 u56 56) u72 72) u120 120)⟩,⟨⟨Z1292,(R (R (R Z7037 u18 18) u74 74) u82 82),Z1292,Z1292⟩,(R Z2479 u44 44),Z3649,Z5111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5128 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1301,(R (R (R (R Z7043 u18 18) u74 74) u82 82) u98 98),Z1301,Z1301⟩,(R u49 Z2509 49),Z3668⟩,⟨⟨Z244,(R Z5604 u96 96),Z244,Z244⟩,⟨Z1510,(R (R Z7276 u18 18) u82 82),Z1510,Z1510⟩,(R u113 Z2743 113),Z3938⟩,⟨⟨Z618,Z5853,Z618,Z618⟩,Z1879,(R u63 Z3128 63),Z4436⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6225 u18 18) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2096,Z3394,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5169 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1364,(R (R (R Z7192 u18 18) u82 82) u98 98),Z1364,Z1364⟩,(R u113 Z2536 113),Z3735⟩,⟨⟨(R u15 Z318 15),Z5700,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7690 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2800 u120 120),(R (R (R Z4038 u56 56) u72 72) u120 120)⟩,⟨⟨Z671,(R Z5992 u98 98),Z671,Z671⟩,Z1924,(R Z3198 u46 46),(R Z4550 u96 96)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6579 u105 105),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u108 Z2274 108),Z3465,(R (R (R Z4880 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5509,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,(R (R Z7230 u18 18) u82 82),Z1400,Z1400⟩,(R u49 Z2610 49),Z3795⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1733 u36 36) u42 42),(R u113 Z2956 113),Z4118⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u110 Z1965 110),(R u127 Z3250 127),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R Z6753 u18 18) u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,(R Z2347 u105 105),Z3572,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5541 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1464,(R (R (R Z7250 u18 18) u82 82) u98 98),Z1464,Z1464⟩,(R u84 Z2683 84),Z3864⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1813,(R u127 Z3056 127),(R Z4352 u87 87)⟩,⟨⟨Z758,(R (R (R Z6194 u18 18) u82 82) u98 98),Z758,Z758⟩,Z2027,(R (R Z3316 u96 96) u120 120),(R Z4747 u72 72)⟩,⟨⟨Z1273,(R (R Z6910 u18 18) u82 82),Z1273,Z1273⟩,(R u63 (R u15 Z2420 15) 63),Z3620,(R (R Z5033 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5137,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1314 u18 18),(R (R (R Z7051 u18 18) u74 74) u82 82),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R u49 Z2515 49),Z3686⟩,⟨⟨Z262,Z5621,Z262,Z262⟩,⟨Z1519,(R (R (R Z7291 u18 18) u82 82) u122 122),Z1519,Z1519⟩,Z2753,(R Z3974 u72 72)⟩,⟨⟨(R u15 Z630 15),(R (R Z5869 u56 56) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1893,(R u127 Z3153 127),Z4462⟩,⟨⟨Z935,(R (R (R Z6230 u18 18) u82 82) u122 122),Z935,Z935⟩,Z2203,Z3417,(R (R Z4854 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5419 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1371,(R (R Z7199 u18 18) u82 82),Z1371,Z1371⟩,Z2541,Z3759⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5708 u36 36) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7716,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2826 63),Z4068⟩,⟨⟨Z688,Z6023,Z688,Z688⟩,Z1930,(R u110 Z3211 110),(R Z4576 u36 36)⟩,⟨⟨Z1039,Z6619,Z1039,Z1039⟩,(R u108 (R u106 Z2282 106) 108),Z3505,(R (R (R Z4902 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5521 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R (R Z7236 u18 18) u82 82),Z1407,Z1407⟩,(R u113 Z2632 113),Z3813⟩,⟨⟨Z465,(R (R (R Z5751 u56 56) u96 96) u120 120),Z465,Z465⟩,(R Z1737 u42 42),Z2980,Z4136⟩,⟨⟨(R u15 Z736 15),(R (R Z6147 u74 74) u105 105),(R u15 Z736 15),(R u15 Z736 15)⟩,Z1984,(R u127 Z3256 127),(R (R Z4710 u56 56) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z6758 u18 18) u82 82) u105 105),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u110 (R u106 Z2380 106) 110),Z3591,Z4994⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5556 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1491,(R (R (R (R Z7256 u18 18) u82 82) u98 98) u122 122),Z1491,Z1491⟩,(R Z2694 u120 120),Z3874⟩,⟨⟨(R u79 Z555 79),(R (R Z5804 u56 56) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u108 Z1849 108),Z3068,(R Z4380 u96 96)⟩,⟨⟨(R u15 Z762 15),(R (R Z6200 u18 18) u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2032,Z3322,(R Z4756 u72 72)⟩,⟨⟨Z1283,(R Z6981 u122 122),Z1283,Z1283⟩,(R u127 (R u79 Z2446 79) 127),Z3637,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5145 u56 56) u96 96) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z7178 u18 18) u82 82) u98 98),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,(R u113 Z2525 113),Z3697⟩,⟨⟨(R u86 Z283 86),(R (R Z5653 u36 36) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1533,(R Z7354 u98 98),Z1533,Z1533⟩,(R (R Z2777 u22 22) u56 56),(R Z3994 u72 72)⟩,⟨⟨(R u79 Z646 79),(R (R Z5886 u18 18) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1905,(R u127 Z3164 127),Z4496⟩,⟨⟨(R u84 Z952 84),(R Z6531 u122 122),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 Z2223 108),Z3434,(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R (R Z5461 u56 56) u87 87) u96 96) u120 120),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1389,(R (R (R Z7217 u18 18) u82 82) u98 98),Z1389,Z1389⟩,(R u49 Z2546 49),Z3763⟩,⟨⟨(R Z376 u24 24),(R Z5721 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1631 u24 24),Z7801,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2855 u87 87) u120 120),(R Z4080 u96 96)⟩,⟨⟨(R u110 Z706 110),(R (R Z6036 u18 18) u82 82),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1937,(R Z3225 u122 122),(R Z4586 u36 36)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6663 u105 105),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u108 Z2293 108),Z3536,(R (R (R Z4963 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5529 u56 56) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1428 84),(R (R Z7240 u18 18) u82 82),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u113 Z2636 113),Z3830⟩,⟨⟨(R Z483 u42 42),(R Z5757 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,(R Z1788 u36 36),(R Z2990 u42 42),Z4168⟩,⟨⟨(R u79 Z744 79),(R (R Z6174 u18 18) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2002,(R u127 Z3263 127),Z4720⟩,⟨⟨Z1259,(R (R (R Z6884 u18 18) u74 74) u82 82),Z1259,Z1259⟩,(R u110 (R u106 Z2387 106) 110),Z3604,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5578 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1497,(R (R Z7263 u18 18) u82 82),Z1497,Z1497⟩,(R u49 Z2706 49),Z3880⟩,⟨⟨Z567,Z5813,Z567,Z567⟩,(R u108 Z1861 108),Z3086,(R (R Z4410 u56 56) u120 120)⟩,⟨⟨(R u15 Z766 15),(R (R Z6207 u18 18) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2051 u36 36) u56 56),Z3328,(R Z4767 u72 72)⟩,⟨⟨Z1288,Z7009,Z1288,Z1288⟩,(R (R Z2476 u44 44) u46 46),Z3644,(R Z5104 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5154 u36 36) u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1343,(R (R (R Z7187 u18 18) u82 82) u122 122),Z1343,Z1343⟩,(R u113 Z2530 113),Z3704⟩,⟨⟨Z300,(R Z5662 u96 96),Z300,Z300⟩,⟨(R u86 Z1544 86),(R Z7644 u98 98),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u86 Z2789 86),(R Z4017 u72 72)⟩,⟨⟨(R u79 Z657 79),(R Z5960 u74 74),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1919,Z3182,(R (R (R Z4542 u56 56) u96 96) u120 120)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z6547 u98 98) u105 105),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u108 (R u106 Z2270 106) 108),Z3458,(R (R (R (R Z4865 u36 36) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5500 u56 56) u87 87) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,(R (R (R Z7226 u18 18) u82 82) u122 122),Z1394,Z1394⟩,(R u49 Z2595 49),Z3773⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5729 u56 56) u96 96) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2921 49),(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R u110 Z717 110),(R Z6079 u105 105),(R u110 Z717 110),(R u110 Z717 110)⟩,(R u110 Z1952 110),(R u63 Z3241 63),(R (R Z4610 u56 56) u120 120)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R Z2319 u46 46),Z3555,Z4970⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5536 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1440 84),(R (R Z7246 u18 18) u82 82),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2671 u20 20) u36 36),Z3854⟩,⟨⟨(R u15 Z513 15),(R Z5774 u36 36),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1798,(R u63 Z3025 63),Z4184⟩,⟨⟨(R u79 Z749 79),(R (R Z6188 u18 18) u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2015,(R u63 Z3270 63),Z4732⟩,⟨⟨Z1264,(R (R Z6906 u18 18) u82 82),Z1264,Z1264⟩,(R u110 Z2398 110),Z3616,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5585 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,(R (R Z7270 u18 18) u82 82),Z1503,Z1503⟩,(R u113 Z2731 113),Z3886⟩,⟨⟨(R Z590 u44 44),(R (R Z5832 u56 56) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1867 u98 98),(R u108 Z3117 108),(R Z4426 u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R (R Z6212 u18 18) u82 82) u105 105),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R (R Z2080 u72 72) u120 120),Z3359,(R Z4825 u72 72)⟩,⟨⟨Z1294,(R (R (R Z7038 u18 18) u74 74) u82 82),Z1294,Z1294⟩,(R u110 (R u108 Z2491 108) 110),Z3651,(R (R Z5112 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5129,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1304,(R (R (R Z7044 u18 18) u74 74) u82 82),Z1304,Z1304⟩,(R u49 Z2510 49),Z3672⟩,⟨⟨Z247,(R (R (R Z5605 u56 56) u96 96) u120 120),Z247,Z247⟩,⟨Z1512,(R (R (R Z7277 u18 18) u82 82) u122 122),Z1512,Z1512⟩,(R u113 Z2744 113),Z3950⟩,⟨⟨(R u15 Z619 15),Z5858,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1886,(R u63 Z3140 63),Z4448⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6226 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2104 u42 42),Z3395,(R (R (R Z4849 u36 36) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5187 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1366,(R (R Z7193 u18 18) u82 82),Z1366,Z1366⟩,(R u113 Z2537 113),Z3739⟩,⟨⟨(R u15 Z320 15),(R (R Z5702 u56 56) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7695 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2806,(R Z4042 u72 72)⟩,⟨⟨Z676,Z5995,Z676,Z676⟩,Z1925,Z3199,(R Z4556 u36 36)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z6591,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u108 (R u106 Z2279 106) 108),Z3467,(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5510 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R Z7231 u18 18) u82 82),Z1401,Z1401⟩,(R u113 Z2621 113),Z3799⟩,⟨⟨(R u1 Z426 1),(R Z5748 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1734 u36 36) u42 42),Z2966,Z4120⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z1973 u98 98),(R u127 Z3252 127),Z4692⟩,⟨⟨Z1141,(R (R (R Z6754 u18 18) u82 82) u98 98),Z1141,Z1141⟩,(R u110 (R u106 Z2375 106) 110),Z3575,(R Z4981 u36 36)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5548 u36 36) u56 56) u120 120),Z194,Z194⟩,⟨Z1470,(R (R (R (R Z7251 u18 18) u82 82) u98 98) u105 105),Z1470,Z1470⟩,(R u84 Z2688 84),Z3866⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5787 u36 36) u56 56) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1814,(R u127 Z3057 127),(R (R (R Z4358 u56 56) u87 87) u120 120)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z6195 u18 18) u82 82) u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2028,Z3317,(R (R (R Z4748 u56 56) u72 72) u120 120)⟩,⟨⟨Z1274,(R (R Z6914 u18 18) u82 82),Z1274,Z1274⟩,(R u63 (R u15 Z2421 15) 63),Z3632,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5138 u36 36) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1315,(R (R (R (R Z7052 u18 18) u74 74) u82 82) u122 122),Z1315,Z1315⟩,(R u49 Z2518 49),Z3690⟩,⟨⟨(R Z270 u22 22),(R (R Z5622 u56 56) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1521 u22 22),(R (R (R Z7292 u18 18) u82 82) u122 122),(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2761,(R Z3976 u72 72)⟩,⟨⟨(R u15 Z632 15),(R (R Z5870 u56 56) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1894,(R u127 Z3154 127),Z4464⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6231 u18 18) u82 82) u122 122),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2204,Z3418,(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5428 u56 56) u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1381,(R (R (R Z7201 u18 18) u82 82) u122 122),Z1381,Z1381⟩,(R u49 Z2542 49),Z3760⟩,⟨⟨Z354,(R (R (R (R Z5714 u36 36) u56 56) u96 96) u120 120),Z354,Z354⟩,⟨(R Z1627 u24 24),(R Z7741 u98 98),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2829 u56 56),Z4070⟩,⟨⟨(R Z693 u46 46),(R Z6031 u74 74),(R Z693 u46 46),(R Z693 u46 46)⟩,Z1931,(R u110 Z3213 110),(R (R (R Z4578 u36 36) u56 56) u120 120)⟩,⟨⟨(R Z1048 u22 22),Z6622,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u108 (R u106 Z2283 106) 108),Z3506,(R Z4910 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5522 u36 36),Z139,Z139⟩,⟨Z1410,(R (R (R Z7237 u18 18) u82 82) u122 122),Z1410,Z1410⟩,(R u113 Z2633 113),Z3816⟩,⟨⟨Z470,(R Z5752 u96 96),Z470,Z470⟩,Z1765,(R Z2986 u42 42),Z4140⟩,⟨⟨(R u15 Z741 15),(R Z6159 u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,Z1989,(R u127 Z3257 127),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6761 u18 18) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u110 (R u106 Z2381 106) 110),Z3593,(R (R Z5002 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5558,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1494,(R (R Z7258 u18 18) u82 82),Z1494,Z1494⟩,Z2700,Z3875⟩,⟨⟨(R u79 Z557 79),Z5807,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1850,Z3071,(R Z4384 u36 36)⟩,⟨⟨(R u15 Z763 15),(R (R Z6202 u18 18) u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2034,Z3324,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z1285,(R Z6993 u98 98),Z1285,Z1285⟩,(R u127 (R u79 Z2447 79) 127),Z3639,(R (R Z5054 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5146 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R Z7179 u18 18) u82 82),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,(R u113 Z2527 113),Z3699⟩,⟨⟨(R u86 Z290 86),(R Z5654 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1534 86),Z7368,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R Z2778 u22 22),(R Z3996 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z5915 u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1911,(R u127 Z3166 127),Z4500⟩,⟨⟨(R Z969 u87 87),(R Z6535 u98 98),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u108 Z2224 108),Z3437,(R (R Z4859 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5477 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1390,(R (R Z7220 u18 18) u82 82),Z1390,Z1390⟩,(R u49 Z2547 49),Z3764⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5722 u56 56) u96 96) u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1659,Z2912,Z4086⟩,⟨⟨(R u110 Z707 110),(R Z6063 u98 98),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1940,(R u63 Z3235 63),(R Z4588 u36 36)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6667 u105 105),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,Z2295,Z3542,Z4966⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5531,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1429 84),(R (R Z7241 u18 18) u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2645,Z3842⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5758 u36 36) u56 56) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1789 u36 36),(R Z2991 u42 42),Z4172⟩,⟨⟨(R u79 Z745 79),(R (R Z6176 u18 18) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2004,(R u63 Z3265 63),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z1260,(R (R Z6901 u18 18) u82 82),Z1260,Z1260⟩,(R u110 (R u106 Z2391 106) 110),Z3613,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5581 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,(R (R (R Z7264 u18 18) u82 82) u122 122),Z1499,Z1499⟩,(R u49 Z2707 49),Z3881⟩,⟨⟨Z576,(R (R Z5814 u56 56) u120 120),Z576,Z576⟩,(R u108 Z1862 108),(R Z3094 u44 44),Z4418⟩,⟨⟨(R u15 Z767 15),(R (R Z6208 u18 18) u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2052 u36 36),Z3351,(R (R (R (R Z4810 u56 56) u72 72) u87 87) u120 120)⟩,⟨⟨Z1289,Z7014,Z1289,Z1289⟩,(R (R Z2477 u44 44) u46 46),Z3645,(R Z5105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5156 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1350,(R (R Z7189 u18 18) u82 82),Z1350,Z1350⟩,(R u113 Z2531 113),Z3716⟩,⟨⟨(R u15 Z308 15),(R Z5671 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1546 86),(R (R Z7651 u98 98) u122 122),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u86 Z2797 86),(R Z4020 u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z5962 u18 18) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1920,Z3188,(R (R (R Z4544 u56 56) u96 96) u120 120)⟩,⟨⟨(R u84 Z1004 84),(R Z6559 u98 98),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R u106 Z2271 106) 108),Z3460,(R (R Z4866 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5503 u56 56) u87 87) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,(R (R Z7227 u18 18) u82 82),Z1395,Z1395⟩,(R u49 Z2597 49),Z3774⟩,⟨⟨(R u1 Z411 1),(R Z5738 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2926 49),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R Z718 u74 74),Z6094,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u110 Z1958 110),(R u63 Z3242 63),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z6748 u18 18) u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u110 Z2329 110),Z3560,Z4975⟩⟩,⟨⟨⟨Z182,(R Z5538 u96 96),Z182,Z182⟩,⟨(R Z1443 u96 96),(R (R (R Z7247 u18 18) u82 82) u122 122),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R (R Z2672 u20 20) u36 36) u56 56),Z3860⟩,⟨⟨(R u15 Z518 15),(R Z5775 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1801,(R u63 Z3030 63),Z4188⟩,⟨⟨(R u79 Z750 79),(R (R Z6190 u18 18) u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2016,(R u63 Z3271 63),(R Z4733 u72 72)⟩,⟨⟨Z1265,(R (R (R Z6907 u18 18) u82 82) u98 98),Z1265,Z1265⟩,Z2401,Z3617,Z5025⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5587 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1504,(R (R (R Z7271 u18 18) u82 82) u122 122),Z1504,Z1504⟩,(R u113 Z2732 113),(R Z3894 u72 72)⟩,⟨⟨(R u108 Z610 108),Z5834,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1871,(R Z3119 u122 122),(R Z4428 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6221 u18 18) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2081 u72 72) u120 120),Z3372,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1295,(R (R (R Z7040 u18 18) u74 74) u82 82),Z1295,Z1295⟩,(R u110 (R u108 Z2492 108) 110),Z3661,Z5114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5134,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1307,(R (R (R Z7046 u18 18) u74 74) u82 82),Z1307,Z1307⟩,(R u49 Z2511 49),Z3677⟩,⟨⟨Z249,(R Z5606 u96 96),Z249,Z249⟩,⟨Z1513,(R (R (R (R Z7282 u18 18) u82 82) u105 105) u122 122),Z1513,Z1513⟩,(R u113 Z2745 113),Z3954⟩,⟨⟨(R u15 Z621 15),Z5859,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1891,(R u127 Z3151 127),Z4452⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6227 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2107 u42 42),Z3397,(R (R Z4850 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5189,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,(R (R Z7194 u18 18) u82 82),Z1369,Z1369⟩,(R u113 Z2538 113),Z3756⟩,⟨⟨(R u79 Z341 79),Z5704,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7705,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2820 63),Z4052⟩,⟨⟨Z677,(R Z6007 u105 105),Z677,Z677⟩,Z1927,(R Z3200 u46 46),(R Z4572 u36 36)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z6595,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,(R u108 (R u106 Z2280 106) 108),Z3498,(R (R (R Z4898 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5511 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,(R (R (R Z7232 u18 18) u82 82) u105 105),Z1404,Z1404⟩,(R u113 Z2622 113),Z3810⟩,⟨⟨(R u65 Z446 65),(R Z5749 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1735 u36 36),Z2976,(R Z4132 u87 87)⟩,⟨⟨(R u15 Z733 15),(R (R Z6132 u74 74) u98 98),(R u15 Z733 15),(R u15 Z733 15)⟩,Z1977,(R u127 Z3253 127),Z4696⟩,⟨⟨Z1142,(R (R Z6755 u18 18) u82 82),Z1142,Z1142⟩,(R u110 Z2378 110),Z3578,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5550 u36 36),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1471,(R (R (R Z7254 u18 18) u82 82) u98 98),Z1471,Z1471⟩,(R u84 Z2689 84),Z3868⟩,⟨⟨(R u79 Z544 79),Z5792,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1815,(R u127 Z3062 127),Z4374⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6196 u18 18) u82 82) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2029,Z3318,(R Z4749 u72 72)⟩,⟨⟨Z1277,(R (R Z6915 u18 18) u82 82),Z1277,Z1277⟩,(R u127 (R u79 Z2437 79) 127),Z3633,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5139 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z7173 u18 18) u82 82),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,(R u49 Z2520 49),Z3691⟩,⟨⟨(R Z272 u22 22),(R (R Z5647 u56 56) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1531 86),(R Z7352 u122 122),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R (R Z2775 u22 22) u56 56),(R Z3978 u72 72)⟩,⟨⟨(R u15 Z634 15),Z5871,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1896,(R u127 Z3162 127),Z4468⟩,⟨⟨(R Z941 u20 20),(R (R (R Z6232 u18 18) u82 82) u122 122),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2212 u44 44),Z3420,(R (R (R (R Z4856 u56 56) u72 72) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5440 u56 56) u87 87) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,(R (R Z7215 u18 18) u82 82),Z1382,Z1382⟩,(R u49 Z2543 49),Z3761⟩,⟨⟨Z360,(R (R Z5715 u36 36) u96 96),Z360,Z360⟩,⟨Z1629,(R Z7746 u98 98),Z1629,Z1629⟩,(R u127 Z2846 127),Z4072⟩,⟨⟨(R Z694 u46 46),(R (R Z6034 u18 18) u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1934,(R u110 Z3217 110),(R (R (R Z4580 u36 36) u56 56) u120 120)⟩,⟨⟨(R u86 Z1057 86),(R Z6632 u105 105),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u108 (R u106 Z2284 106) 108),Z3517,Z4913⟩⟩,⟨⟨⟨Z141,Z5523,Z141,Z141⟩,⟨Z1413,(R (R (R Z7238 u18 18) u82 82) u98 98),Z1413,Z1413⟩,(R u113 Z2634 113),Z3820⟩,⟨⟨Z471,(R Z5753 u36 36),Z471,Z471⟩,(R Z1786 u36 36),(R Z2988 u42 42),Z4144⟩,⟨⟨(R u79 Z742 79),(R (R Z6170 u18 18) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,Z1990,(R u127 Z3259 127),Z4716⟩,⟨⟨Z1235,(R (R Z6762 u18 18) u82 82),Z1235,Z1235⟩,(R u110 (R u106 Z2385 106) 110),Z3595,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5563 u56 56) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1495,(R (R (R Z7259 u18 18) u82 82) u105 105),Z1495,Z1495⟩,(R u49 Z2701 49),Z3878⟩,⟨⟨Z562,(R (R Z5811 u56 56) u120 120),Z562,Z562⟩,(R u108 Z1852 108),Z3073,Z4404⟩,⟨⟨(R u15 Z764 15),(R (R Z6204 u18 18) u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2039,Z3325,(R Z4764 u72 72)⟩,⟨⟨Z1286,(R Z6994 u98 98),Z1286,Z1286⟩,Z2454,Z3641,(R (R (R Z5099 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5147 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R Z7185 u18 18) u82 82),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,(R u113 Z2528 113),Z3701⟩,⟨⟨(R u86 Z293 86),(R Z5659 u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1535 86),(R Z7443 u122 122),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2779 u22 22) u56 56),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z648 79),Z5926,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1913,Z3175,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6537 u98 98),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R Z2241 u105 105),Z3452,(R (R Z4860 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5478 u56 56) u87 87) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R (R Z7224 u18 18) u82 82),Z1392,Z1392⟩,(R u49 Z2549 49),Z3765⟩,⟨⟨(R Z379 u24 24),(R Z5723 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2914 49),Z4088⟩,⟨⟨(R u110 Z712 110),Z6070,(R u110 Z712 110),(R u110 Z712 110)⟩,Z1943,(R u63 Z3237 63),Z4592⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6703,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R Z2316 u46 46),Z3543,(R Z4968 u96 96)⟩⟩,⟨⟨⟨Z176,(R (R Z5532 u36 36) u96 96),Z176,Z176⟩,⟨(R u84 Z1434 84),(R (R (R Z7242 u18 18) u82 82) u105 105),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2647,Z3847⟩,⟨⟨(R Z485 u42 42),(R Z5760 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,Z1796,Z3018,Z4176⟩,⟨⟨(R u79 Z747 79),(R (R Z6182 u18 18) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2006,(R u63 Z3267 63),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z1261,(R (R Z6904 u18 18) u82 82),Z1261,Z1261⟩,(R u110 (R u106 Z2392 106) 110),Z3614,(R (R (R Z5009 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5583,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R (R Z7265 u18 18) u82 82),Z1500,Z1500⟩,(R u49 Z2719 49),Z3882⟩,⟨⟨Z579,(R (R Z5815 u56 56) u120 120),Z579,Z579⟩,Z1863,(R Z3096 u44 44),Z4420⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6210 u18 18) u82 82) u105 105),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2057,Z3352,(R (R Z4815 u72 72) u96 96)⟩,⟨⟨Z1291,Z7020,Z1291,Z1291⟩,(R Z2478 u46 46),Z3647,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5162 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1356,(R (R Z7190 u18 18) u82 82),Z1356,Z1356⟩,(R u113 Z2534 113),Z3719⟩,⟨⟨(R u15 Z309 15),(R (R Z5677 u56 56) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1549 u96 96),(R Z7672 u122 122),(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R u86 Z2798 86),(R Z4032 u72 72)⟩,⟨⟨(R u79 Z659 79),(R (R Z5964 u18 18) u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1922,Z3192,(R Z4546 u96 96)⟩,⟨⟨(R u84 Z1006 84),(R Z6563 u98 98),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u108 (R u106 Z2272 106) 108),Z3463,(R Z4872 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5506 u56 56) u87 87) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1397,(R (R (R Z7228 u18 18) u82 82) u98 98),Z1397,Z1397⟩,(R u49 Z2598 49),Z3793⟩,⟨⟨(R u1 Z414 1),(R Z5739 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u49 Z2932 49),Z4114⟩,⟨⟨(R u15 Z728 15),Z6095,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u110 Z1959 110),(R u63 Z3247 63),Z4676⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z6749 u18 18) u82 82),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u110 Z2330 110),Z3563,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5539 u56 56) u96 96) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1447,(R (R (R Z7248 u18 18) u82 82) u98 98),Z1447,Z1447⟩,(R (R (R Z2673 u20 20) u36 36) u56 56),Z3861⟩,⟨⟨(R u15 Z519 15),(R Z5779 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1808,(R u63 Z3037 63),(R Z4316 u87 87)⟩,⟨⟨(R u79 Z751 79),(R (R Z6192 u18 18) u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2024,(R u63 Z3274 63),(R Z4737 u72 72)⟩,⟨⟨Z1267,(R (R Z6908 u18 18) u82 82),Z1267,Z1267⟩,(R u63 (R u15 Z2411 15) 63),Z3618,(R (R Z5026 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5598 u36 36) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1506,(R (R (R Z7272 u18 18) u82 82) u105 105),Z1506,Z1506⟩,(R u113 Z2733 113),Z3902⟩,⟨⟨(R u108 Z611 108),(R (R Z5835 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1873,Z3124,(R Z4430 u36 36)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6222 u18 18) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R Z2082 u72 72) u120 120),Z3378,(R (R Z4828 u36 36) u72 72)⟩,⟨⟨Z1298,(R (R (R Z7041 u18 18) u74 74) u82 82),Z1298,Z1298⟩,(R u110 (R u108 Z2493 108) 110),Z3663,(R Z5116 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15480 ok15480)
