import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s28500 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212853215260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 8043699236229295472668) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 14967079004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 115459727441956) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 113260637044800) (lf 1138699) (lf 1138699)) (node (lf 12684927117) (lf 1117002671233499194) (lf 12684927117) (lf 12684927117)) (node (lf 565269) (lf 7748515291257270468616) (lf 565269) (lf 565269)) (node (lf 1958111) (lf 118759201898546) (lf 1958111) (lf 1958111))) (node (node (lf 85772108734596) (lf 981868287690473488) (lf 85772108734596) (lf 85772108734596)) (node (lf 4362543129) (lf 1135030265761759318) (lf 4362543129) (lf 4362543129)) (node (lf 6241869901) (lf 7969876222341210996748) (lf 6241869901) (lf 6241869901)) (node (lf 3457327) (lf 111063828348996) (lf 3457327) (lf 3457327))) (node (node (lf 12550627467) (lf 1135009370879770648) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649893058) (lf 1004421475165995044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1062977070777794724) (lf 107762072190996) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309933))) (node (node (node (lf 1089541) (lf 100066497314862) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 102258876825646) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 8117197971152999383048) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153058410315186360) (lf 7231925408891845099558) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944059559941) (lf 963880284506996808) (lf 15944059559941) (lf 15944059559941)) (node (lf 837769598262853778) (lf 112157702848576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 7969939270536971042824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 8707746009480191049784) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 16643375120) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 12818907144) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053652125) (lf 8117540246923703418892) (lf 139103053652125) (lf 139103053652125)) (node (lf 3473729) (lf 8707836088069808390212) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186389) (lf 8265060162915189489688) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 860288695843356722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621357445551800392) (lf 8117513229723985657876) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 16912769070) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 138553095569454) (lf 1368201) (lf 1368201)) (node (lf 1071978770998051014) (lf 7305649318299359805448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846119099) (lf 7231925411090868355114) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 981902379597906006) (lf 13892706443) (lf 13892706443)) (node (lf 4094107669) (lf 7896125307828606435400) (lf 4094107669) (lf 4094107669)) (node (lf 119311441666201) (lf 8559955859918876213260) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440913) (lf 8707809059874974351416) (lf 3440913) (lf 3440913))) (node (node (lf 119307280507029) (lf 138551887462416) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091067) (lf 12818939916) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600517664) (lf 8117306064141126238228) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359055) (lf 127556905664586) (lf 3359055) (lf 3359055))) (node (node (lf 8117414157133615939724) (lf 85766202310684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125765) (lf 1004418177973239864) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 6936777502612443775012) (lf 16040943819) (lf 16040943819)) (lf 13086752784))) (node (node (node (lf 13355901063) (lf 900827140340645946) (lf 13355901063) (lf 13355901063)) (node (lf 12550758539) (lf 7896125297933001785398) (lf 12550758539) (lf 12550758539)) (node (lf 5973368901) (lf 8117369107938839773192) (lf 5973368901) (lf 5973368901)) (node (lf 1007735) (lf 8707691962986127622194) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 123156241973344) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 1117005970976391244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 97865930522636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522847) (lf 8707773033276978577468) (lf 3522847) (lf 3522847))) (node (node (lf 7969822190145161576596) (lf 8264843990133075312664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 9932890132) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 7305712375291212873748) (lf 1876163) (lf 1876163)) (node (lf 3490145) (lf 8117540285406610391122) (lf 3490145) (lf 3490145))) (node (node (lf 1269911) (lf 1135009371148206108) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 1004423676336767044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 7231970443788607258660) (lf 1957999) (lf 1957999)) (lf 927848735823216664)))) (node (node (node (node (lf 1335429) (lf 918820090991370268) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 1135019266753003548) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 15839256684) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 129753378816036) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033385995) (lf 123156241842240) (lf 5033385995) (lf 5033385995)) (node (lf 61026049810471) (lf 1135030263882711098) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 8707745983091911983112) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657969249) (lf 7231970454783723536440) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 85764994203664) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 136354475147360) (lf 16711622809) (lf 16711622809)) (node (lf 6510321693) (lf 108861046964236) (lf 6510321693) (lf 6510321693)) (node (lf 3359031) (lf 8707773037675025088580) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 1008889885857677336) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 1004410480183771174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 8560172037099036901396) (lf 7986798631) (lf 7986798631)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 13086752814) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 109955995140142) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 6567707497755597504520) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058409375531192) (lf 7305757421183091310630) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 112710479093899) (lf 136352865214536) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 1008923970718318656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 8707836055084459556872) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 8560181064089500958776) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 102258876825616) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 990896930509520904) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763637916) (lf 8707854071681992327180) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178821) (lf 115462009143366) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 1117005967486730264) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 12819251250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 8707854076080038838292) (lf 15638257865) (lf 15638257865)) (lf 107214597963811))) (node (node (node (lf 7231862348606289805445) (lf 900819991971561526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515685) (lf 16643915822) (lf 1515685) (lf 1515685)) (node (lf 8781650092016033906830) (lf 8560027915313891016712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141304224653533) (lf 103365502009386) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1224996691971784716) (lf 117660831318102) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 466965) (lf 1135019269705793608) (lf 466965) (lf 466965)) (node (lf 136904298930329) (lf 7231862344203410636812) (lf 136904298930329) (lf 136904298930329)) (node (lf 3375385) (lf 8707854095871248138296) (lf 3375385) (lf 3375385))) (node (node (lf 88520954912905) (lf 136353803845648) (lf 88520954912905) (lf 88520954912905)) (node (lf 532543) (lf 1004421473555382284) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 7305658332095684329492) (lf 141302345474265) (lf 141302345474265)) (node (lf 3539279) (lf 8707854105766852788298) (lf 3539279) (lf 3539279))) (node (node (lf 270359) (lf 85769423536156) (lf 270359) (lf 270359)) (node (lf 119310502125705) (lf 12819333180) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 7969795170742057713700) (lf 15772246187) (lf 15772246187)) (lf 119857706909712))) (node (node (node (lf 13745036271623) (lf 1008908582051905594) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400997) (lf 1117015865104793654) (lf 1400997) (lf 1400997)) (node (lf 761939) (lf 7305739390291907379208) (lf 761939) (lf 761939)) (node (lf 2105595) (lf 8117414167024857743410) (lf 2105595) (lf 2105595))) (node (node (lf 1946329107) (lf 138553498820704) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 1117012568046256204) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 101164465455116) (lf 138003542139083) (lf 138003542139083)) (node (lf 3309861) (lf 127555966140476) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 918817891967942680) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 990896931314827284) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8560090972305744085012) (lf 1892547) (lf 1892547)) (node (lf 3195235) (lf 8707854113463434182744) (lf 3195235) (lf 3195235))) (node (node (lf 1237135) (lf 981870486714056732) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 14966898758) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 8560136017098110894116) (lf 16040943823) (lf 16040943823)) (lf 1008913529116033048)))) (node (node (node (node (lf 1335431) (lf 1008913529384468508) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1008892085954936860) (lf 1335331) (lf 1335331)) (node (lf 59929625468997) (lf 1062972121699680338) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781943) (lf 8117540260117842952228) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 16643522595) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1008916274136809536) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 8707754990291166740488) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050849) (lf 8707709980683172020280) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893331) (lf 1008892084880637968) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 860268901815189512) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 8117477196528920117260) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440955) (lf 127556503011396) (lf 3440955) (lf 3440955))) (node (node (lf 51131384569869) (lf 7527172385566955733016) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 860285396771553322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 111060607123476) (lf 15638257863) (lf 15638257863)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 117658683621422) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 16643522606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097415308) (lf 81372987424776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980599027) (lf 107763280150566) (lf 16980599027) (lf 16980599027))) (node (node (lf 13758603405) (lf 1008918477656555596) (lf 13758603405) (lf 13758603405)) (node (lf 466995) (lf 136354072313920) (lf 466995) (lf 466995)) (node (lf 6510288969) (lf 6567707499954620760076) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 8707773031077955321912) (lf 3293449) (lf 3293449))) (node (node (lf 84626873552489231146975240) (lf 109955995140112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 860285394758287372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 6567779561946705330196) (lf 778327) (lf 778327)) (node (lf 3342661) (lf 129755660517446) (lf 3342661) (lf 3342661))) (node (node (lf 121508719763613) (lf 8265123213309972791320) (lf 121508719763613) (lf 121508719763613)) (node (lf 40136939708425) (lf 1004421476105519154) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 7969741127546529169444) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 112161125400643))) (node (node (node (lf 2617434119) (lf 981884785264377910) (lf 2617434119) (lf 2617434119)) (node (lf 1908921) (lf 900819985864589366) (lf 1908921) (lf 1908921)) (node (lf 133605092909203) (lf 93467615510536) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153060609606910140) (lf 8560172049193664806954) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422724115) (lf 138552827994198) (lf 3422724115) (lf 3422724115)) (node (lf 303125) (lf 981894677446475848) (lf 303125) (lf 303125)) (node (lf 1117015867454570648) (lf 8560027917512914272268) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3391773) (lf 7748515319844572790844) (lf 3391773) (lf 3391773))) (node (node (lf 119307280490633) (lf 16912351248) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564859) (lf 1004392886789505044) (lf 1564859) (lf 1564859)) (node (lf 1013431976714764448) (lf 7231889370199221420052) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359067) (lf 127557442535506) (lf 3359067) (lf 3359067))) (node (node (lf 188431) (lf 7527091322972686172188) (lf 188431) (lf 188431)) (node (lf 128107668906121) (lf 1062954528037240892) (lf 128107668906121) (lf 128107668906121)) (node (lf 200118431989836) (lf 6936804524210208047140) (lf 200118431989836) (lf 200118431989836)) (lf 16644595728))) (node (node (node (lf 9740205143286557491204) (lf 138550948683834) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11476967565) (lf 900822184887844922) (lf 11476967565) (lf 11476967565)) (node (lf 6241853509) (lf 7231970428395444469768) (lf 6241853509) (lf 6241853509)) (node (lf 2105535) (lf 7969876243231931924530) (lf 2105535) (lf 2105535))) (node (node (lf 237589) (lf 16912769136) (lf 237589) (lf 237589)) (node (lf 9076653869361651925158) (lf 1135030265090670668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 7453331359479384997900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3309863) (lf 8560262131081817030716) (lf 3309863) (lf 3309863))) (node (node (lf 3959644179) (lf 138548666023960) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 1004403882979688484) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 101165002326036) (lf 1990851) (lf 1990851)) (lf 3178857)) (node (node (lf 8191210140627507527822) (lf 138548934606876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 1004418179181199434) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723048) (lf 7969876235535350530084) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 136350381834264)))) (node (node (node (node (lf 1597579) (lf 136350381867036) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 138555109376028) (lf 1351843) (lf 1351843)) (node (lf 121509793849541) (lf 7231754255613330292744) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956185305) (lf 8707854084876131860516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13624369291) (lf 16912769088) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 927853678659469376) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 118756383326216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 7748515317645549535288) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 4295344144) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 860290892048072712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 120955675049996) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 8560235113882099269700) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1117002668951797784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 14966669354) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 120956211920916) (lf 16577781959) (lf 16577781959)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 10939662382) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 136353132675118) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 8707529810309797806088) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315739) (lf 129753513033766) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 138552156643404) (lf 5301739535) (lf 5301739535)) (node (lf 3422855189) (lf 138553498271808) (lf 3422855189) (lf 3422855189)) (node (lf 123709622509769) (lf 81373255860236) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 127555697705016) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210760) (lf 16643522576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 1004406080392364044) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 7305649324896429572116) (lf 1827031) (lf 1827031)) (node (lf 3342663) (lf 8707908146763358076998) (lf 3342663) (lf 3342663))) (node (node (lf 121508719730829) (lf 136349643309080) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745221) (lf 1004406083345154104) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 93469494558756) (lf 7181262891) (lf 7181262891)) (lf 100066497314832))) (node (node (node (lf 13355786375) (lf 136351656992822) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 136351656181814) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 7231925392399170682888) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153060608667254972) (lf 6936804531906789441586) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14161191059) (lf 136354072911962) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1135030264822235208) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626206978123) (lf 91268860657676) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522845) (lf 108864268189756) (lf 3522845) (lf 3522845))) (node (node (lf 119309428072601) (lf 7379400274593406222360) (lf 119309428072601) (lf 119309428072601)) (node (lf 11806492703664705601592) (lf 1004406080929234964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1594332549051072546) (lf 8707628896098669903892) (lf 1594332549051072546) (lf 1594332549051072546)) (node (lf 3375457) (lf 129756868477016) (lf 3375457) (lf 3375457))) (node (node (lf 1319063) (lf 7379535384781250838556) (lf 1319063) (lf 1319063)) (node (lf 8560262138234951729288) (lf 13154115652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 7969822192339821985828) (lf 139104127590605) (lf 139104127590605)) (lf 819744752580083736))) (node (node (node (lf 110511187370117) (lf 112155286831139) (lf 110511187370117) (lf 110511187370117)) (node (lf 1941669) (lf 102262098100282) (lf 1941669) (lf 1941669)) (node (lf 729109) (lf 8560136001704948105224) (lf 729109) (lf 729109)) (node (lf 2056383) (lf 7969885250431186681906) (lf 2056383) (lf 2056383))) (node (node (lf 702645114753925252) (lf 702645106632753168) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515577) (lf 138555109785678) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 819738702581776408) (lf 12550643867) (lf 12550643867)) (node (lf 125907840344261) (lf 12819136548) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 103364025614356) (lf 15638241477) (lf 15638241477)) (lf 3342697)) (node (node (lf 4362346525) (lf 1117002669220233244) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 14497079384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 108862657576996) (lf 16846315699) (lf 16846315699)) (lf 89620667023388))))) (node (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 1106053) (lf 1106053)) (node (lf 4362346513) (lf 8265060165114212745244) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 15570821224) (lf 1679437) (lf 1679437)) (node (lf 16712130803) (lf 118758262374436) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885787659) (lf 117658683621440) (lf 2885787659) (lf 2885787659)) (node (lf 15906349221) (lf 1135017069742981178) (lf 15906349221) (lf 15906349221)) (node (lf 1761367) (lf 7969876220142187741192) (lf 1761367) (lf 1761367)) (node (lf 1958079) (lf 120958225186866) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 1008889885857349648) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 138555109851222) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 8117450174931155845132) (lf 6241869853) (lf 6241869853)) (node (lf 3506479) (lf 7969903274725300846660) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 900803493190172696) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 990896932388569124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 7748515297854340235284) (lf 1892455) (lf 1892455)) (lf 3342701))) (node (node (node (lf 872488965) (lf 107214597963822) (lf 872488965) (lf 872488965)) (node (lf 160531180961796) (lf 1008908577555300398) (lf 160531180961796) (lf 160531180961796)) (node (lf 121509793800333) (lf 8559919828922833928200) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410315055288) (lf 8707664934791293583398) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 42333143965709) (lf 981894683016511560) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620322978) (lf 136353132675136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 8117513223126915891208) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 108863999754296) (lf 3318163) (lf 3318163))) (node (node (lf 7896026202252887867526) (lf 16911810576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393259) (lf 9127583752) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520908) (lf 8560262104693537964044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3506497) (lf 8560280149878373056580) (lf 3506497) (lf 3506497))) (node (node (lf 121506572230805) (lf 918817894384107544) (lf 121506572230805) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 1004406082942500914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 197919140266056) (lf 8560235087493820203028) (lf 197919140266056) (lf 197919140266056)) (lf 10939293712))) (node (node (node (lf 11074183301) (lf 837769597188259894) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 123152819290158) (lf 1908903) (lf 1908903)) (node (lf 999912930287337614) (lf 90169080578056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298289549712696230074) (lf 6936804527508742930474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 1008923975214694486) (lf 13892706439) (lf 13892706439)) (node (lf 499769) (lf 8043699260418551283784) (lf 499769) (lf 499769)) (node (lf 136903762043033) (lf 8707529812508821061644) (lf 136903762043033) (lf 136903762043033)) (node (lf 3457297) (lf 8117540271112959230008) (lf 3457297) (lf 3457297))) (node (node (lf 101715094462601) (lf 963882476215304208) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021021) (lf 9396019212) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537184) (lf 8560027921910960783380) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408207) (lf 129755928952906) (lf 3408207) (lf 3408207))) (node (node (lf 8117414155484147122316) (lf 900805692213280796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147973) (lf 990896933730746424) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 7231925407792333471780) (lf 16040943787) (lf 16040943787)) (lf 109964249595920))) (node (node (node (lf 13356032135) (lf 918836589504331834) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 1117004869988352054) (lf 15772115115) (lf 15772115115)) (node (lf 729171) (lf 8560090965708674318344) (lf 729171) (lf 729171)) (node (lf 1007727) (lf 7231970451485188653106) (lf 1007727) (lf 1007727))) (node (node (lf 14161436819) (lf 123158389456992) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8265105227498765598796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 7969795157547918180364) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 115461338054716) (lf 3178789) (lf 3178789))) (node (node (lf 7969822186296669536392) (lf 702645112269930520) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 14966489108) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 8560262143176444936274) (lf 3514795) (lf 3514795))) (node (node (lf 1269903) (lf 900805692213428252) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1062972120760156228) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 103365099356196) (lf 7584211023) (lf 7584211023)) (lf 963859940656201752)))) (node (node (node (node (lf 1597573) (lf 927831143905607708) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 8265105201110486532124) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 15838576735) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880279) (lf 7969939285930133831716) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 123158389325888) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 138555109621818) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 108860778528776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657969217) (lf 103366441533496) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838675991) (lf 85766202163216) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475160) (lf 138555109933152) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332555702301) (lf 8560181039900245147660) (lf 53332555702301) (lf 53332555702301)) (node (lf 3424567) (lf 115461874925636) (lf 3424567) (lf 3424567))) (node (node (lf 33537050976269) (lf 83570400428056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 1004413778718703654) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8707745989688981749780) (lf 6912794663) (lf 6912794663)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 109964249595950) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199943) (lf 112155286831150) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062962225558880396) (lf 6789068426640514777096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056315) (lf 103365233573926) (lf 2056315) (lf 2056315))) (node (node (lf 13758472331) (lf 138551887462435) (lf 13758472331) (lf 13758472331)) (node (lf 4094107699) (lf 136353803845696) (lf 4094107699) (lf 4094107699)) (node (lf 53332287348809) (lf 8707854069482969071624) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 111063023042616) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 1008908577555300368) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010609527555859234970) (lf 1044940126038065160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232406172) (lf 8707908114877520871436) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3195205) (lf 118760544075846) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638229) (lf 8265105198911463276568) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 11946156082) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 8707908119275567382548) (lf 16712016101) (lf 16712016101)) (lf 13086752803))) (node (node (node (lf 1105927) (lf 900827140072210486) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 16912351278) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 6936741458422261956616) (lf 1728595) (lf 1728595)) (node (lf 141304224522429) (lf 8560136020396645777450) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1224996691971784712) (lf 136353804476502) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4093943829) (lf 8265105225299742343240) (lf 4093943829) (lf 4093943829)) (node (lf 136903761928345) (lf 90169349013516) (lf 136903761928345) (lf 136903761928345)) (node (lf 3424537) (lf 7305793462074738245692) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 138552827101200) (lf 101715631349909) (lf 101715631349909)) (node (lf 516155) (lf 1062954524816015372) (lf 516155) (lf 516155)) (node (lf 123709890961569) (lf 91269397528596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359063) (lf 8707908148962381332554) (lf 3359063) (lf 3359063))) (node (node (lf 270351) (lf 136349911203868) (lf 270351) (lf 270351)) (node (lf 128107668906181) (lf 12617244732) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 8117369123332002562084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 123156241842192))) (node (node (node (lf 13745036271621) (lf 1008913531397734458) (lf 13745036271621) (lf 13745036271621)) (node (lf 1548459) (lf 1135030263614275638) (lf 1548459) (lf 1548459)) (node (lf 680005) (lf 101164197019656) (lf 680005) (lf 680005)) (node (lf 2105591) (lf 8707709977384637136946) (lf 2105591) (lf 2105591))) (node (node (lf 1946361877) (lf 138553499082848) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 1135026966555738188) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 7748461250260765179916) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 129754989428796) (lf 3326245) (lf 3326245))) (node (node (lf 1946378259) (lf 1008889885857529880) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 1062954525352886292) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8707664924895688933396) (lf 1892515) (lf 1892515)) (node (lf 3228003) (lf 8707908156658962727000) (lf 3228003) (lf 3228003))) (node (node (lf 1564823) (lf 1008892084880932892) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 1004421477447696454) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7305793448880598712356) (lf 16040911055) (lf 16040911055)) (lf 89620399128600)))) (node (node (node (node (lf 1597575) (lf 89620667564060) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 1117015863359963164) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 1062977068226936936) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 8560262117887677497380) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 16644333632) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 109958679560256) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 111059801817096) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018081) (lf 7305793459875714990136) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893319) (lf 136349911056400) (lf 10268893319) (lf 10268893319)) (node (lf 67623924883483) (lf 1004384089891045384) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890977949) (lf 8707773006888699510796) (lf 123709890977949) (lf 123709890977949)) (node (lf 3473723) (lf 129755526299716) (lf 3473723) (lf 3473723))) (node (node (lf 85835946946058649289785356) (lf 7896107267041817853976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 860288695306485802) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 8707773011286746021908) (lf 15638257831) (lf 15638257831)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 119857706909742) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 16911958062) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 7748299118475156291592) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 7748515307749944885286) (lf 16980599019) (lf 16980599019))) (node (node (lf 918820095354028164) (lf 112161125695564) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094058533) (lf 138553095569472) (lf 4094058533) (lf 4094058533)) (node (lf 6510288921) (lf 7231790286609372577804) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 115461069619256) (lf 3326217) (lf 3326217))) (node (node (lf 84628054144109948558278664) (lf 112155286831120) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 1004400582834143244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 6789140490831622602772) (lf 778319) (lf 778319)) (node (lf 3162439) (lf 7969939304621831503942) (lf 3162439) (lf 3162439))) (node (node (lf 103914386137229) (lf 1008889886931681304) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745223) (lf 1062954527366152242) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 6789167521225479897124) (lf 7315742795) (lf 7315742795)) (lf 107212584452112))) (node (node (node (lf 4765048839) (lf 1008913531129298998) (lf 4765048839) (lf 4765048839)) (node (lf 1908873) (lf 918834384642506806) (lf 1908873) (lf 1908873)) (node (lf 133605361344659) (lf 8560054936911655288840) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153060609606779068) (lf 8560181056392919564330) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172407341076) (lf 1135026966287302728) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1117012018962432152) (lf 8707601870102859120652) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3440925) (lf 7969876248729490063420) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007061) (lf 16913465360) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 1004393986301149204) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005191840) (lf 7453250299084138692628) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391835) (lf 129756465823826) (lf 3391835) (lf 3391835))) (node (node (lf 778263) (lf 8264961085922410414108) (lf 778263) (lf 778263)) (node (lf 1044953874296258756) (lf 1004411581708681284) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639757) (lf 7231952429390097743908) (lf 139104127639757) (lf 139104127639757)) (lf 16912769040))) (node (node (node (lf 10268778631) (lf 109955995140131) (lf 10268778631) (lf 10268778631)) (node (lf 15906201741) (lf 918836583665762362) (lf 15906201741) (lf 15906201741)) (node (lf 761945) (lf 7305757404690416893960) (lf 761945) (lf 761945)) (node (lf 2056439) (lf 8560172053591711318066) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 16913031280) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 136353132970060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 103363488743436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 7453376426261984362564) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 7379517368183718068248) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1004406082002976804) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7748461254658811691028) (lf 1990819) (lf 1990819)) (lf 3211625)) (node (node (lf 1318945) (lf 7527172387765978988572) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 1062960575552520266) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 8117450188125295378468) (lf 16577880275) (lf 16577880275)) (lf 136349642940440)))) (node (node (node (node (lf 1335443) (lf 136349911375900) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1008906378532012078) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 7305541231908302716936) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956054201) (lf 6936741474914936373286) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13624500363) (lf 16911982656) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 963882476215304256) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 120955406614536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7969876246530466807864) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 109955994992656) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 882810539452432392) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 127552744914956) (lf 139103322218701) (lf 139103322218701)) (node (lf 3375425) (lf 8707809066472044118084) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663780156267462668) (lf 1135017067461279768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 1004418177033715754) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 127553281785876) (lf 16577781927) (lf 16577781927)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 13087146030) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 138552155930670) (lf 1368229) (lf 1368229)) (node (lf 113813078204559) (lf 6567779555349635563528) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 8707836071577133973542) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 113262784806990) (lf 3154239499) (lf 3154239499)) (node (lf 417829) (lf 16643915840) (lf 417829) (lf 417829)) (node (lf 136904298930391) (lf 7748299120674179547148) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326221) (lf 129754720993336) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107194376) (lf 16911958032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 882810539720867852) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 90169885884436) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 115462277578826) (lf 3162443) (lf 3162443))) (node (node (lf 6936696433977169445004) (lf 138548666564632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166948361) (lf 12819300408) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 7969759141945038684196) (lf 16040960235) (lf 16040960235)) (lf 107214597963792))) (node (node (node (lf 11208351879) (lf 138550680248374) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 138550679437366) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 7305712368694143107080) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056891) (lf 101167015591986) (lf 1056891) (lf 1056891))) (node (node (lf 12013723795) (lf 136354073174106) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 136352864534600) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 6789203536828359393292) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359007) (lf 7969885255928744820796) (lf 3359007) (lf 3359007))) (node (node (lf 119309428007049) (lf 7526974227183351070744) (lf 119309428007049) (lf 119309428007049)) (node (lf 96718788228421268288241696) (lf 1004411578487455764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 6789203541226405904404) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 127558113624156) (lf 3408225) (lf 3408225))) (node (node (lf 1319055) (lf 7527109337371195686940) (lf 1319055) (lf 1319055)) (node (lf 1044953874296258696) (lf 14966882372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484325) (lf 8117396144929766834212) (lf 16980484325) (lf 16980484325)) (lf 837759151089598488))) (node (node (node (lf 13490004101) (lf 112161125400640) (lf 13490004101) (lf 13490004101)) (node (lf 1548429) (lf 136351924617274) (lf 1548429) (lf 1548429)) (node (lf 761925) (lf 7305793433487435923464) (lf 761925) (lf 761925)) (node (lf 2023663) (lf 8560181060790966075442) (lf 2023663) (lf 2023663))) (node (node (lf 85772108734610) (lf 819738698689216528) (lf 85772108734610) (lf 85772108734610)) (node (lf 4362543159) (lf 1135026967226826838) (lf 4362543159) (lf 4362543159)) (node (lf 6510321755) (lf 7453367388276404027404) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 8117459212916736180292) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 1116992773347000344) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342661) (lf 11006631972) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 7969840197942238478356) (lf 15638241445) (lf 15638241445)) (lf 3178861)) (node (node (lf 6509830173) (lf 1135017067729715228) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 14496292952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 7969885242734605287460) (lf 16309182643) (lf 16309182643)) (lf 819744752848519196))))) (node (node (node (node (node (lf 1138821) (lf 918820090991108124) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 918820093407363100) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 15570108511) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 120957285662756) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 119857706909760) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877562298508) (lf 1135019268766269498) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 48934106587207) (lf 8117450172732132589576) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445859000902036996286) (lf 127555295051826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910035) (lf 136349642588176) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 1135030266030194778) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 8560172032700990390284) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522863) (lf 8117477227315245695044) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 918817891968090136) (lf 14698373275) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 1044940127917113380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 7969876226739257507860) (lf 7047274567) (lf 7047274567)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 102265520603182) (lf 1409359877) (lf 1409359877)) (node (lf 1351813) (lf 136351924568110) (lf 1351813) (lf 1351813)) (node (lf 130305886822541) (lf 8707493781512778776584) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531562716496056) (lf 6936804525309719674918) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9887797112474035109892) (lf 1008916280780783688) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089971177395601554) (lf 138552155930688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288983) (lf 8560235080896750436360) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 7748524324844804292664) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 100059853537296) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 14966390792) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197264028) (lf 8707836057283482812428) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522881) (lf 8707854102468317904964) (lf 3522881) (lf 3522881))) (node (node (lf 121506572230797) (lf 1117004867975086104) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 1004410480989077554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 197919610052680) (lf 8117540251321749930004) (lf 197919610052680) (lf 197919610052680)) (lf 89620398759960))) (node (node (node (lf 13221666949) (lf 878304194132918326) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 136354475016238) (lf 15637880999) (lf 15637880999)) (node (lf 1071978770998050958) (lf 7969732104954111623176) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139105067180253) (lf 101166478721066) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 113259295359110) (lf 1008923977362178134) (lf 113259295359110) (lf 113259295359110)) (node (lf 3825508373) (lf 8265060189303468556360) (lf 3825508373) (lf 3825508373)) (node (lf 136904298930377) (lf 6125057699778824273932) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490065) (lf 8560262128882793775160) (lf 3490065) (lf 3490065))) (node (node (lf 119307280507017) (lf 136353132675088) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 14966423564) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450695200) (lf 8707601874500905631764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457359) (lf 7969939306820854759498) (lf 3457359) (lf 3457359))) (node (node (lf 8117414157133615890572) (lf 918820090991198236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 110514274869385) (lf 1062954527768805432) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 7305712384087305895972) (lf 16846250187) (lf 16846250187)) (lf 112161125400592))) (node (node (node (lf 7305658333200028598407) (lf 927843788759089210) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 1117010367546572854) (lf 15771984011) (lf 15771984011)) (node (lf 5973368853) (lf 6936804508817045258248) (lf 5973368853) (lf 5973368853)) (node (lf 974943) (lf 103366038880306) (lf 974943) (lf 974943))) (node (node (lf 7748434236364146507923) (lf 136354475565152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1117010369022967884) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 8707664920497642422284) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195173) (lf 118759872987196) (lf 3195173) (lf 3195173))) (node (node (lf 7969822190145161576584) (lf 1116978479695626264) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7748434233061047418900) (lf 1925351) (lf 1925351)) (node (lf 3539297) (lf 8707836095766389784658) (lf 3539297) (lf 3539297))) (node (node (lf 1564827) (lf 918820090991345692) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 1004413780866187334) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 7969840206738331500580) (lf 7584210991) (lf 7584210991)) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 981874339434151964) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 8265123215508996046876) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688525) (lf 15839518828) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880247) (lf 8117513238520078680100) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 10939662400) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 918844280247222336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657838145) (lf 7969840217733447778360) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691175955) (lf 900805692213133328) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 16913465456) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 111060070252556) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 118760409858116) (lf 3359035) (lf 3359035))) (node (node (lf 51129237020685) (lf 136349642915864) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 12819152934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 108861583835156) (lf 16040927463) (lf 16040927463)) (lf 3506545))) (node (node (node (lf 2483134469) (lf 112161125400622) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 123151745286190) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464460) (lf 7231790284410349322248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255266875) (lf 8707709970787567370278) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537246853) (lf 138551887462467) (lf 10537246853) (lf 10537246853)) (node (lf 3825623077) (lf 138552827101248) (lf 3825623077) (lf 3825623077)) (node (lf 53332287348761) (lf 8707908112678497615880) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 7969903268128231079992) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846101) (lf 136351924568080) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 1062954524547579912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 6125057704176870785044) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 120959567364166) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682645) (lf 1117010365533306904) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964805) (lf 14966734898) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 6936723459416915230756) (lf 15638241481) (lf 15638241481)) (lf 10939293760))) (node (node (node (lf 2617319431) (lf 918834390481076278) (lf 2617319431) (lf 2617319431)) (node (lf 1908901) (lf 16913465390) (lf 1908901) (lf 1908901)) (node (lf 6107619411) (lf 7231889363602151653384) (lf 6107619411) (lf 6107619411)) (node (lf 139104127525053) (lf 7305793452179133595690) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1224996691971768328) (lf 136353804738646) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 499749) (lf 1117010368754532424) (lf 499749) (lf 499749)) (node (lf 1117015867454570696) (lf 7969732107153134878732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3490073) (lf 7453367414664683094076) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394325) (lf 136354475016208) (lf 119307817394325) (lf 119307817394325)) (node (lf 516151) (lf 1062972117002059788) (lf 516151) (lf 516151)) (node (lf 141302345441441) (lf 7748380189865518874644) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408215) (lf 118761349382226) (lf 3408215) (lf 3408215))) (node (node (lf 221207) (lf 138548934459420) (lf 221207) (lf 221207)) (node (lf 119310502109321) (lf 14966816828) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 8560090981101837107236) (lf 1941613) (lf 1941613)) (lf 123158389325840))) (node (node (node (lf 40133852274697) (lf 102265521045562) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400973) (lf 136351656575030) (lf 1400973) (lf 1400973)) (node (lf 5570600981) (lf 7748461248061741924360) (lf 5570600981) (lf 5570600981)) (node (lf 2105583) (lf 7305793456577180106802) (lf 2105583) (lf 2105583))) (node (node (lf 1946361877) (lf 16644333680) (lf 1946361877) (lf 1946361877)) (node (lf 100617327796375) (lf 1008918474234003532) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7969822179145682452492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7969939299124273365052) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 83570400280600) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 1004400584444756004) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 6936804515414115024916) (lf 1990891) (lf 1990891)) (node (lf 3309923) (lf 8707908158857985982556) (lf 3309923) (lf 3309923))) (node (node (lf 1826967) (lf 85769423683612) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 13556768842) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877774) (lf 107763145932836) (lf 131407344877774) (lf 131407344877774)) (lf 107212585173016)))) (node (node (node (node (lf 1204363) (lf 107212853608476) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 1135030261869445148) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 5460866824533992112136) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775456473) (lf 8707836070477622345764) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624270987) (lf 16643547200) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 136352864206912) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 8707773004689676255240) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304157634784) (lf 7453367412465659838520) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12282175639) (lf 138548934311952) (lf 12282175639) (lf 12282175639)) (node (lf 94902964506261946789871642) (lf 860277697908342792) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766861) (lf 115458116829196) (lf 139103053766861) (lf 139103053766861)) (node (lf 3506491) (lf 7969939303522319876164) (lf 3506491) (lf 3506491))) (node (node (lf 85837127537679366701088780) (lf 8265042148516679974936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 1004410480452206634) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 115458653700116) (lf 16040911047) (lf 16040911047)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 123156241842222) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 1008916274136809518) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 7969660047360073564168) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599003) (lf 8117459196424061763622) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 136353133387852) (lf 1171471) (lf 1171471)) (node (lf 4094058517) (lf 123152819290176) (lf 4094058517) (lf 4094058517)) (node (lf 5973286937) (lf 7305577262904345001996) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 118759604551736) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 123151745286160) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 860288693293219852) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 6936714443421567451156) (lf 1843423) (lf 1843423)) (node (lf 3211591) (lf 8560235114981610897478) (lf 3211591) (lf 3211591))) (node (node (lf 121506572181645) (lf 1117015863091527704) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 1062972119552196658) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 6936741473815424745508) (lf 7315742763) (lf 7315742763)) (lf 89620666875920))) (node (node (node (lf 9597689991) (lf 100066497790006) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 1008906378532094006) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1089990970954113218) (lf 6789203534629336137736) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445872513899808129212) (lf 115460130095146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10403094675) (lf 119857707090010) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1008916275210747976) (lf 1499191) (lf 1499191)) (node (lf 1117015867454455960) (lf 6567788564747913576460) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3473693) (lf 8560172059089269456956) (lf 3473693) (lf 3473693))) (node (node (lf 101715631349897) (lf 6715317487938654404632) (lf 101715631349897) (lf 101715631349897)) (node (lf 70922862567481) (lf 860285395295158292) (lf 70922862567481) (lf 70922862567481)) (node (lf 1153045214564941984) (lf 8117333085738890510356) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490139) (lf 120960775323736) (lf 3490139) (lf 3490139))) (node (node (lf 86441664369572614215221262) (lf 1135007172124917788) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 1004413780731969604) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484331) (lf 101166076067876) (lf 16980484331) (lf 16980484331)) (lf 89620398587928))) (node (node (node (lf 110511187370119) (lf 109962102112320) (lf 110511187370119) (lf 110511187370119)) (node (lf 1548453) (lf 981886979388473402) (lf 1548453) (lf 1548453)) (node (lf 729157) (lf 103363220307976) (lf 729157) (lf 729157)) (node (lf 2056431) (lf 8707746006181656166450) (lf 2056431) (lf 2056431))) (node (node (lf 86321931657349) (lf 16913465507) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 138552156225612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 7969840193544191967244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 108864805060676) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 7527091320773662916632) (lf 10537361555) (lf 10537361555)) (node (lf 5167980613) (lf 1004410480049553444) (lf 5167980613) (lf 5167980613)) (node (lf 8929278100447367282850) (lf 7969822183543728963604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228009)) (node (node (lf 2214830105) (lf 8265042150715703230492) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 14093639762) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 8560172045895129923620) (lf 16577880243) (lf 16577880243)) (lf 136352529317912)))) (node (node (node (node (lf 1597587) (lf 136352529350684) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 136351656099886) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 7453115184498247565320) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835801273) (lf 93469628776486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7453250302387237781643) (lf 16913031232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 981896874993221696) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 127552476479496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 8117450199120411656248) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 123151745138704) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 1004410478170505224) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890863261) (lf 129751768203276) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408193) (lf 8117540277710028996676) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663781805736230924) (lf 7896125281440327368728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 1044940128319766570) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 129752305074196) (lf 15503777959) (lf 15503777959)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 16644333614) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 1008923970718318638) (lf 15637733541) (lf 15637733541)) (node (lf 131405532717199) (lf 6789140484234552836104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250203) (lf 6789203553321033809962) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154239495) (lf 136353267867726) (lf 3154239495) (lf 3154239495)) (node (lf 417813) (lf 16912351296) (lf 417813) (lf 417813)) (node (lf 123709622509721) (lf 7969660049559096819724) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 7969939296925250109496) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 918844280247222288) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 1004410478438940684) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 7748371182666264117268) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 118760812511306) (lf 3195211) (lf 3195211))) (node (node (lf 8117288054694580748428) (lf 138555109343256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 12348809272) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 8117333094534983532580) (lf 16846266603) (lf 16846266603)) (lf 102265520603152))) (node (node (node (lf 13355835527) (lf 102265520652346) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1117002670965063734) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 97865662087176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 7969822200036403380274) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 138553096167514) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 138551887790152) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 6936777489418304241676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473695) (lf 8560181066288524214332) (lf 3473695) (lf 3473695))) (node (node (lf 6789122479188201341064) (lf 7895909108658213191704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 9932627988) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 6936777493816350752788) (lf 1925349) (lf 1925349)) (node (lf 3440993) (lf 129757136912476) (lf 3440993) (lf 3440993))) (node (node (lf 1564833) (lf 8264979100320919928860) (lf 1564833) (lf 1564833)) (node (lf 1044953874296242312) (lf 1004418178778546244) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484301) (lf 8560118002699601379364) (lf 16980484301) (lf 16980484301)) (lf 89620398735384))) (node (node (node (lf 13490135177) (lf 112155286855744) (lf 13490135177) (lf 13490135177)) (node (lf 1941693) (lf 138550947872826) (lf 1941693) (lf 1941693)) (node (lf 6241689621) (lf 7453367386077380771848) (lf 6241689621) (lf 6241689621)) (node (lf 2023647) (lf 111062620389426) (lf 2023647) (lf 2023647))) (node (node (lf 83572884127876) (lf 83567178874896) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655833) (lf 1008923971792142422) (lf 3825655833) (lf 3825655833)) (node (lf 53332555817037) (lf 107761535320076) (lf 53332555817037) (lf 53332555817037)) (node (lf 3359023) (lf 8560181070686570725444) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 1135007171856482328) (lf 12550627475) (lf 12550627475)) (node (lf 125907571875973) (lf 14966620196) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 7305793440084505690132) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 2214797329) (lf 7600977378459460927516) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 14967046232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126035163082014898) (lf 8117459195324550135844) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 837759151358033948))))) (node (node (node (node (node (lf 1204357) (lf 918823944650850332) (lf 1204357) (lf 1204357)) (node (lf 6510092321) (lf 1117004868243521564) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 15571083368) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130775) (lf 127554355527716) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885902347) (lf 119859854393408) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 1117012566838296634) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 8560172030501967134728) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105473) (lf 8560262125584258891826) (lf 2105473) (lf 2105473))) (node (node (lf 1677910023) (lf 138548665843728) (lf 1677910023) (lf 1677910023)) (node (lf 136901614297241) (lf 138555109883994) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321741) (lf 8707745985290935238668) (lf 6510321741) (lf 6510321741)) (node (lf 3375413) (lf 8560199085085080240196) (lf 3375413) (lf 3375413))) (node (node (lf 8043618171440365453450) (lf 963853888912883736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 1062954526426628132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 8117450179329202356244) (lf 7047274535) (lf 7047274535)) (lf 3441009))) (node (node (node (lf 2483101701) (lf 10939269166) (lf 2483101701) (lf 2483101701)) (node (lf 1876133) (lf 138550947823662) (lf 1876133) (lf 1876133)) (node (lf 1062970472097464516) (lf 6051198663690790535176) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9445854497302006923448) (lf 101166210285606) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537246859) (lf 109964249923656) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376418857106) (lf 136353266909248) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973401673) (lf 8560262102494514708488) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 7969885253729721565240) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 136351656099856) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 1004421473286946824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 8560280119092047478796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567))) (node (node (lf 121508719730843) (lf 1135019266484568088) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466154191170060422) (lf 1004411580500721714) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 8560262109091584475156) (lf 16712016103) (lf 16712016103)) (lf 89620667195420))) (node (node (node (lf 13221798021) (lf 100066497396790) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 138553498271790) (lf 15637733513) (lf 15637733513)) (node (lf 1071978770998018190) (lf 8117306057544056471560) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139105067049149) (lf 7969822195638356869162) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10035172900632860393480) (lf 117658683834454) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 466981) (lf 1117004871196311624) (lf 466981) (lf 466981)) (node (lf 123709622395033) (lf 6567779557548658819084) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522833) (lf 8707836081472738623544) (lf 3522833) (lf 3522833))) (node (node (lf 119309428007063) (lf 1008923970718318608) (lf 119309428007063) (lf 119309428007063)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450662432) (lf 7231871355800711905300) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490127) (lf 8707836091368343273546) (lf 3490127) (lf 3490127))) (node (node (lf 270363) (lf 1008892084880785436) (lf 270363) (lf 270363)) (node (lf 128107668906183) (lf 1004410481660166204) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846250155) (lf 97867541135396) (lf 16846250155) (lf 16846250155)) (lf 113260637044752))) (node (node (node (lf 1122313) (lf 981886984287633466) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 1008906379606097974) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241804357) (lf 7231952413996934955016) (lf 6241804357) (lf 6241804357)) (node (lf 115457138689183988937637950) (lf 7969840214434912895026) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1220629) (lf 136354475827296) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8265123241897275113548) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 6936804511016068513804) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227941) (lf 120958896275516) (lf 3227941) (lf 3227941))) (node (node (lf 7969822190145161560200) (lf 1134992878205108248) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 614467) (lf 1004421474092253204) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 7969795161945964691476) (lf 1990887) (lf 1990887)) (node (lf 3162467) (lf 8560280157574954451026) (lf 3162467) (lf 3162467))) (node (node (lf 1826971) (lf 963856087936139292) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 13288333382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 8117414159328276348964) (lf 7449731119) (lf 7449731119)) (lf 981891931351760920)))) (node (node (node (node (lf 1204359) (lf 1008895937198424092) (lf 1204359) (lf 1204359)) (node (lf 123156108116120) (lf 1135026963334512668) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928551710733) (lf 1004421478253002834) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781975) (lf 8707809048879858073636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403029131) (lf 13087146048) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 963880277192015936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415315) (lf 8560181037701221892104) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050873) (lf 8117414170323392626744) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 918820090991050768) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 860264503768612872) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977997) (lf 7969903243938975268876) (lf 123709890977997) (lf 123709890977997)) (node (lf 3391803) (lf 120959433146436) (lf 3391803) (lf 3391803))) (node (node (lf 51131384569877) (lf 138548666171416) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 14966636582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 8560181044298291658772) (lf 16577798375) (lf 16577798375)) (lf 3539313))) (node (node (node (lf 4630618117) (lf 113262784528430) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7516717102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 7305577260705321746440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255135803) (lf 7453367402570055188518) (lf 8255135803) (lf 8255135803))) (node (node (lf 112710479093893) (lf 138551888470088) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825623061) (lf 1008926169741606976) (lf 3825623061) (lf 3825623061)) (node (lf 48934106505241) (lf 6051198665889813790732) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 8117477220718175928376) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846089) (lf 138550947823632) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 860268902083624972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 6272631656766815633428) (lf 778331) (lf 778331)) (node (lf 3293509) (lf 127556637229126) (lf 3293509) (lf 3293509))) (node (node (lf 121506840682637) (lf 1135024764042788888) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259987013) (lf 1004418177570586674) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 91270471270436) (lf 16712016073) (lf 16712016073)) (lf 109964249595939))) (node (node (node (lf 4764803079) (lf 963870386754863158) (lf 4764803079) (lf 4764803079)) (node (lf 1515657) (lf 8264979114614571089974) (lf 1515657) (lf 1515657)) (node (lf 133605361377491) (lf 7305676339897124077576) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153060609606910172) (lf 107763548586026) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1204243) (lf 138552827732054) (lf 1204243) (lf 1204243)) (node (lf 499733) (lf 1135024767264014408) (lf 499733) (lf 499733)) (node (lf 1008925627905540248) (lf 8117306059743079727116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375389) (lf 107764756545596) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 138553498271760) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 860277698713649172) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 6567806583544469602324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424599) (lf 120960372670546) (lf 3424599) (lf 3424599))) (node (node (lf 221199) (lf 819740898383806492) (lf 221199) (lf 221199)) (node (lf 128106595131529) (lf 1044940129527726140) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 8707664933691781955620) (lf 62129722712141) (lf 62129722712141)) (lf 13087146000))) (node (node (node (lf 9739988966106397196292) (lf 136351925428282) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1941675) (lf 138555109589046) (lf 1941675) (lf 1941675)) (node (lf 679957) (lf 8560117987306438590472) (lf 679957) (lf 679957)) (node (lf 2105567) (lf 107764085456946) (lf 2105567) (lf 2105567))) (node (node (lf 204821) (lf 16644595824) (lf 204821) (lf 204821)) (node (lf 7010591510958326464662) (lf 1117015866581188684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 7231970430594467725324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 8117540273311982485564) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 136349642768408) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 860288694903832612) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 7231952420594004721684) (lf 1925315) (lf 1925315)) (lf 3342691)) (node (node (lf 1564815) (lf 136349911351324) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 14966931530) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 7748515306650433257508) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 136349642678296)))) (node (node (node (node (lf 1335435) (lf 136349911113756) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 136349911744540) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 6051162634893771505672) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905775325369) (lf 8560280132286187012132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476885643) (lf 16911958051) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 138551887462464) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 115457848393736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 107764488110136) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 102258474074128) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 860280996443275272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 118756651761676) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522875) (lf 8117513256112264724548) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663781805736280084) (lf 900803495874592792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 12819185706) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 118757188632596) (lf 16040911015) (lf 16040911015)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 123158389325870) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 138551887462446) (lf 15503515783) (lf 15503515783)) (node (lf 12322920488879339913230) (lf 8559955857719852957704) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598971) (lf 115459861659686) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 136353133649996) (lf 3154255887) (lf 3154255887)) (node (lf 499763) (lf 136354475016256) (lf 499763) (lf 499763)) (node (lf 53332287234073) (lf 7453151215494289850380) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 120958627840056) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252196339615170568) (lf 7516717072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575931) (lf 860290892316508172) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 7231862348601457147924) (lf 1827035) (lf 1827035)) (node (lf 3293511) (lf 8560262136579375169606) (lf 3293511) (lf 3293511))) (node (node (lf 121508719730837) (lf 1135030261601009688) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259986953) (lf 860290895269298232) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266859) (lf 7231889378995314442276) (lf 8255266859) (lf 8255266859)) (lf 13086605328))) (node (node (node (lf 10134560903) (lf 107214598438966) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 100063074844726) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 6936777487219280986120) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1139548160517701820) (lf 127554758180906) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013707411) (lf 119859854573658) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1117015866312753224) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 6936723446222775697420) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 8707746011679214305340) (lf 3490077) (lf 3490077))) (node (node (lf 119307817394313) (lf 702645109048705048) (lf 119307817394313) (lf 119307817394313)) (node (lf 11806208975238779568160) (lf 1004400583371014164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564909216) (lf 8560054943508725055508) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 837755296893321244) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 13154902084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 7748461263454904713252) (lf 15906726093) (lf 15906726093)) (lf 107212584632344))) (node (node (node (lf 10268778629) (lf 109955995164736) (lf 10268778629) (lf 10268778629)) (node (lf 1351821) (lf 1008908577555349562) (lf 1351821) (lf 1351821)) (node (lf 5973254165) (lf 7969840191345168711688) (lf 5973254165) (lf 5973254165)) (node (lf 2056415) (lf 108863597101106) (lf 2056415) (lf 2056415))) (node (node (lf 702645114753925252) (lf 16913465539) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 138555109769292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 8707709956493916209164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 7748524331441874059332) (lf 3195179) (lf 3195179))) (node (node (lf 10537361547) (lf 8264961083723387158552) (lf 10537361547) (lf 10537361547)) (node (lf 11953832472922519257092) (lf 909832139095752740) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 7231970434992514236436) (lf 15906709733) (lf 15906709733)) (lf 3309929)) (node (node (lf 2214830097) (lf 900805694897848348) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 14966997074) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 8707745998485074772004) (lf 16846315731) (lf 16846315731)) (lf 138549405089816)))) (node (node (node (node (lf 7158066364012550996100) (lf 138549405122588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 138550679355438) (lf 1466531) (lf 1466531)) (node (lf 130306960629963) (lf 76974940848136) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153058410315186392) (lf 6936777503711955402790) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 1008918473160097856) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 129751499767816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 8560172056890246201400) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 7516569616) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 1004413776705437704) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218653) (lf 7969939272735994298380) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440961) (lf 8560262135479863541828) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 8043699234030272217112) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 1062954526829281322) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 7969939277134040809492) (lf 1908841) (lf 1908841)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 16644595758) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 138552827101230) (lf 1515687) (lf 1515687)) (node (lf 131405532684431) (lf 7231862342004387381256) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 138552290861134) (lf 5301985295) (lf 5301985295)) (node (lf 4094107685) (lf 16913465408) (lf 4094107685) (lf 4094107685)) (node (lf 136903762043081) (lf 8117234002149041668108) (lf 136903762043081) (lf 136903762043081)) (node (lf 3408145) (lf 8117513249515194957880) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462613) (lf 136352864206864) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107357) (lf 909832137485139980) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695256) (lf 7969732111551181389844) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3342667) (lf 120959835799626) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939732) (lf 837755296490569756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745161) (lf 14966784056) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 6789203550022498926628) (lf 15906726091) (lf 15906726091)) (lf 10939269136))) (node (node (node (lf 11208417415) (lf 107214866481210) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1135017069474545718) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241853523) (lf 7969795155348894924808) (lf 6241853523) (lf 6241853523)) (node (lf 1056863) (lf 8117396152626348228658) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 138553096429658) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 138555109736520) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 7231925394598193938444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490079) (lf 7969903270327254335548) (lf 3490079) (lf 3490079))) (node (node (lf 7969714099905612644488) (lf 8043483061248158040088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11806492703664705568800) (lf 12819005460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 7231925398996240449556) (lf 1990885) (lf 1990885)) (node (lf 3473761) (lf 129757942218856) (lf 3473761) (lf 3473761))) (node (node (lf 1826977) (lf 1116994972638724124) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1004421477313478724) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 8707691955289546227748) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 900827138058944536))) (node (node (node (lf 900803497552822404) (lf 112163272884288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1941645) (lf 7527172404258653405242) (lf 1941645) (lf 1941645)) (node (lf 761877) (lf 107761266884616) (lf 761877) (lf 761877)) (node (lf 2023615) (lf 115460666966066) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 918817891967762448) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 1117015867252277334) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 7748515293456293724172) (lf 53332555816989) (lf 53332555816989)) (node (lf 3408175) (lf 8707755023276515573828) (lf 3408175) (lf 3408175))) (node (node (lf 14698111123) (lf 1116994972370288664) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 1004418176631062564) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 7453367392674450538516) (lf 15369543845) (lf 15369543845)) (lf 3244397)) (node (node (lf 4362346521) (lf 7896125283639350624284) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 14764728412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543)) (lf 89620667170844))))))
set_option maxRecDepth 524288 in
private def p28500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9610f82a488bb0dc422e445786e2115a1d3c36d074d128629c84a0893f14e424f449d8a721272177c35305dd0bce1a982f28553087c15442a3843e0a8a153c21f054d099e10e826687530db41d443a586da0e921d0c36d07410e8e1b683a287fb0dbc1fe43ff86de0ffa22dc37108b5126629c8498893714e424d45538a6a154a27bc53709ed13ce29b84f289e314dc27844f58a6e13d27c6c36f1f19154629a85508a9f14d42a745558a6a1552829c36d20a5414618390509f8314e47e041c5843e07127e3c3531f8d41860db80faa0bf04d482ec75d0d971e4c365505b834207c2385c7930e1541660bc81baa0af166c2c986208ee715f43b95055841a131c0b2505380c616741d4505186a6182408a82f2a09f14b434685429f0706047c14d9f9b3e4136231847908ea360a825c3392091367e6cf846f08d636126cfcd9f09023c52719c6350a32194a22cc37108b135368258d4d090238ca825c46f08d6351a824c5092065411e0fc833902da065a822c46f1e2d410e240846f1e311b660fd8765032e1c9c36c5033840e40ca26ec1730c5e113426e50418c6e0cb22a3c52d0a8d0e1e01e8386a07f14e429a84cca07b0d4c08a82eea07714b40fd85090a8540e633586730c9d11662fd8458a06f05dc05381ba88b3038c22c50358a12143457750338a5a1a342a18fd906b940c629a84c7041a1a442a9432f86a20cba817c1d703c205721c4c419071140b60238388a057409c10481e1037d40a606c845a8b2f166c2cb8684a04f08240ae502586e2036422c50238c6e0cba810c5b5042e3f4280fc37108b140762c2804f2037168c7dbc0710eef1ddc358c7570d613cde2f886fd9f6e1bf23b7c0b705191a962c482dd0ab208c4352876e86630d441984d2986a218dc1984d1382f20702688c2170106097a683cd071e3e0edc77c4d07877a0ec479b4d03895a12bc56b4cfb99f6341c68184071a51341e67d8d11080a341a688c40b19f7344c688841119f5406602180f6a02f19cc3348626a02b045c24e4f25881a1024792501383ae07840af5011842e022c12f472f8eae1cba807c1d703c20592651cca308d63212806c411082630923b5c5650ace190a37cc0f1032d1b0e10286890bca0d3c05b830d0eb21d7c3ce878b0dfa1b0c3c4900b051a03242f785f10b0e020c2da825f0df21e443b58558a01717941a780b70515402629686890a89196605880a70cb2016c00f50078dea1b8a0b3cfed0d1e1a120b1c16303b2059a802c0e308b90b8e1a682e2a00718a43954fd786923f5a800c02906ed0a7600f8f99053a0bca7ffcf0d082a345a7fec09107f53fee0bd817707f53fe638d8ff78f3a1bf27fac75b0da31e643684ff3822e05927f8c6890a5a178c21b8fef8be23edc3a04fed8c6618c42ba4feb8b8217b27f3cd1d1e263f9c7804d1d9fd610242038d1c9fd73d0c20a8d0c9fd3073c0644fe7881e101c67e4fe581220ffa7f1c519068a195a7f0cc7f193e105460f4fdf9fbe3c4c2098d1c9fbf104420b8cfc9fbb34647ae84151e1d3f6e29682071fae15147ecc7230ec31d8c3b04fd7840e0d7a7eac62f02e60c5a0e2c5fb01c60a920e1c1c303ae07127e8c5591fa217423cbc58b00a60e42356c6e50c531e5c35646258c5219ac312474b8efe1b9a364c74b0f3a1b227e9c03f036a02ca7e8c77b0f2a1d9a7e7c20902c13f361bb872d8ba21cb43bfc7910efd3f2e2e785a08d471cbc3518fc98dd2088a7e3c61302420bca7e2c149027a07c27e1c5f90c820a9a7e0c61302421272080c63509e503ee080800701f5155e29a85569f7f185430c86849f770dbc7dd4fbd8b66102c2e84fbb8b92026c1fe4fb386d60f2c1c34f778c7e0cb2379c0d501a607c2376c5a31f661bb21c1c36b070519660cf81a9014e07c406986f28caf195c33486588de7086c059801f033e06a47bb44458a761112352c6a50de51cde3ab87369f73199c2f8879b1f6f1e743c2473b8f2a1cea399c36b07111a6634c87329f6b1ccc7d9c7950ee11bd63ca86f49f63005407f4faf8e6a1cf27d4c5b51f513eb608b81f08ee710841c4469d8d3a1dca39ac69d0e693eae1b583869f531dec2e84fa78ba21cec3ca877a8ddf1e5c3774fa581ae03fa37bc6ef0f2e1bda7d1c7950dd93e862c385a29f3f036407f40cd819a3e763af8f9b8f161b0a08fc11b023e007a7ccc11d0232007a7cbc1130222007a354c63502f613ca353c0b701950d761a4835c89bf1794344852f016e08142a287590ebe1aa435387510d861e2426f80c9081e17ba7cac09304cd296606b82a492f725ec52c82fd131925ee17d830112f53e4e25984a51359117e7c9845f08e23a627c9ce9b08ce3af27c8c1d903c20702572c9a515de12b45724f8f841204540b24f8d82ee05ec1ff4ecd882a3b327c5c6710cde068c0d681f09f133e2416182b71cb53e2673282b11d153e1e0ed81e3038132361d783bd07723232111c21304453e1610d8567053608e27bdcf7b1eff0b0c7bf4f838ce219a413083309efb0b0c7be4f818ce219a40bc832e9eff0ac41638dc09efb0adc1668dbe9ef7396c6ea82b31d153de602d8f7780be07c27bac03f01fd3dce23084711b413dc67b88f730046009c6574f739ee2309c0168c149ee300940158031182d3da67b88d2508263da27b8c415082234827b7c20706b5) (ReplayFast.packedGroup 6 0x6ea070ccfb0ede3c1420a8f4881bb038406e81f09e8f3d1c69284091e413da67b48f1c94c304240858a60a2b30d440bc81f0a2af144c2aa515582f20cc28a9c4c71f550fc60bd83f109e943de03690f6a10f03048435125821e44928a8d12d1ef5453e02280fca29b1cac1bb50ef868643ba83ec20720f9430e28a90c2a04705e481146ff85f6249a18dd00b0dfe0c6a8a5c15302a209528a4c20320161a2c7fb871b06bd451e0b785030df143ce3b390f29fd307dc36286d71fd145167ce80c88dbb1b7406450f183ee03ac03690f1027544fe89f817f0541450e0268230a28301b409c513f838a0a8c2fc84f2a27b19cc7e182f2a27700e403f411982320bba21ac4350e8b1d143af5139816244de19f8d12a26b0bbc30682a6a26702c40dd513185263f52897c293062d44b606b82a0a257048424f5129822e127a893c37106de13c2892c60105c5448e1f9818309e943d62f186bd0d8a1d043c690f4a24301fc88fc00f01ed446e1f5911aa23b019c0655065a0ca032a88dc6690cda13d40f184448e1f1b5c38a46ff8e1e1bfa88cc15301f5445e34e8558a22b1aec398511384be013400086faa2230bf485d472b8b461a74395510f807203f2886c63f04c60cc2870c35121c1442e01c8f6f003d44266bd84811da5441e01e8382a20b1b2c38f835ea11318d4844510382f6144c0e051018a36155287fc7530eb543f636b8722a1f702e406450f982ea05dc00f50f7821204e287ac437076617c236ecf9b0db943ce3c285eea1e31b0406550ef82f234a2876c54720ba04ea26fc1730c5e137a32ac66b0ce61952875c6bb0f0543a61338284a1cf182c34250e587c2438e2f38434a1c318ec19790df8bea1a1286ec5e70515436e2d190d98d3a1b9286bc7230ec2151a86ac02f0149434e2e38266a1a318fc19850cf8c6a144432a50cd816e17943d050cb816e03227d6c5391f59432607a80f3003d431e25e8ff2a1271a4484950c580da032a861c635218305ec84450bf840e41e285ec207066a41e2835d06b0bdd42ee102806d096e151c82e8138a1730f7c21a50b780820e0a360c6cb0d8142d67ce8546a1673fdc35e50b183d20572857c20d0aa542b67cc82f4a15702fc21b50a98c8213da853c11505e541de2f19076a14b02e421b83b70be1428e05b909ea14300fc059509f86ba41fc064509d8bca420c83785ee8ea31d44367509b8332400680080c8a133076c0f4815ea12f045417a4fe99fd2066284ac57d0701424e105851f0aa94246105851d0aa9423e0bd84f4a11b11bc785508b8b3a0e9a844c3eb09e91d2e3a585d0a10f0fbc04e5085830a190427a508383f24206345835ca0ff1b14391507d8d1a0d7283dc7610e0541e6346835d1fb2151283bc0b9086941d613e827b086141ce7cd80caa0e31db42f84ff583323fd42a2506f8e4a1e3a836c20d098e155a835d0670a8d1b363668722a0d31514833c7610f1941963a086bca03b179c14650019f361b527efc1e902c93f768048fdb9f3a032a7e6c43108560fac2934f6f80aa015c0f84f2580021b7a066c0cd20111da60ea87688f4303242f7879f8d8e1e3a3cec393093d1e6e05c80ca8f33038c2fd82a68f2b000c00780fe8cb300fc32c429d86a60a723c9c3631f99137e27e84de8d4b08543524791876e40723c5c3491fb51e267ef8fdc89bb14bc26e476f881e3c921c4c36f07111d8e1a7876e8eaf0d8c800435f86920d7a145c34f0515097e10b825e84bb085c12e475584061a9a2a2c52d0a890e361b2838c87230d941c84231842a08c2117c215045d0a361a7828c87cf0d9c1f342e1869a0b82147c34f051d1c9e1a48f6e86b70d241ad435986920d621abc34906ad0dde1b18376871f0d941c744358a6610d236dc7270db51c9639387248e2f1c9c38b47058e4e1c12363c7270d8d07563b181d48daf1d8c36b47478ec61d1a38cc7630ea91b163b186c48d9b1d8c36646eb8e321baa35dc7190d751ace38c86b280031d5c00046b98eae1ae23b6c78b0f111d163c587448e031e2c380474f8f261d3a3a9c7990ea51c3e3cc870e8ecf1e743b346a18f3a1a823a8c79d0ea11d063ce87408e1b1e7438647098f3a1c2235bc7910d6d1b863ca86e08d2f1e5434b46678f42199a3b4c79f0ccd1d9e3cd86668ab31da42ac46e18ece156236fc76d0ab1075636f81d48dbb1b740ea46db8dc20752350c6db03a9000635080008d3f1a7c000469b8d36000234bc6970001418e022873286370d2c18d431586960c5218bc34b062d0c661a5831889c314bc270448b8a62122a21bc533086d0fa61b383e88a8714b42a1453f8a5a14fa2a0c52d0a813dce23b8f728ee70dac3b9504f840e413a820c35120810e1e1b58386820314dc080502d86d640b280ac5392029408e1a89022a0530dc48145009840a40227ebc68d1fad40462dc90109ff70dbc7fd4ffd86de3ff2802c5fb20093f961b78fe49f87087c7e14fd586963f523cbc3650f2d3ece2bc8fb29eef0d447bb46a98a321aa2224c53b08910e161b5838489df14dc277438186d60e02200c36f08010fee1b783fa87f30dbc1fc4a59843e2962221c53b0885110629d8440888f14ec22342f186a60bc217ac35305e90bde1a982f688ab0dc422a433386a20cca196c35106590cae1a8832a8473086c11c4f95843a3e52150c21f0541)) (q (ReplayFast.packedGroup 6 0x1cc435d819101492e3e5b18c07181a16e45c78bdb246a2e6c20a802f0d461cb62da84150e592e6e90e846b17352e3e9188be4963f2c7c5c78c0c974b005407b4b8f971e16e45cc8417082a30049188bda973300b43c1c783172b16d42e84b8f8b7248d45cc4b1f8b724854201802d180e2e3c39886a3163d2e3e01691b6963f14dc2dc853b0b7e100404092150836107c0168be11f92100c01680a5032209f45e3474b81ae03da2dcc5b9163e30345f785b3081e1d2c5be921704452e2e1de8756963f2e2c58f8b630b7230342d9921d171e2e2c5d28415242e1cb45f84b8b96c616e45c78c0d180e2e2c1b3840f17aa301c923826920422e525eacc070b72303420785b3242e0ef43c94b8b97162f54914c415077a1cac3ab4b8fa42e30341258b2517de010c2bf8733080602142d985d10f021ac435c80a50312010c2bf8fab075603ec11d812523aa2e3a58fc24b163d485e016802316fa092c592503f829e03f25fec3bd0e552fde29a8537242d2fa6017802316ea2e961258b1c8b732fdc5b185b904f248ec90e92488b7348742dc46a386ee0ef41d783b917d22c949148bfc8b7300b491d85b90d462fc22dcc5b924760aec5d245b9a476301c916827904de4924109802d24861b8c374872f17e22f549238b9506ce16e43704bf1a07e11ac5f8503f980e19bc29a85390cfa102481f83770c3e18841d58153099d49265ba846b16fd40fe204924b06ee49241d5903ea49710241dc8376a09f081c346835f1fb2413a924cbdf08d6303a88ad11506ed2fde5b18be5a43a2fdc2348c00971714e429d85870b0a2e2c8298be4a45314e429d9228a16b42d406552478a7214ec2c385851712414c5e952458a6a14dc281850915cd490e0168222a483035c153441f883e48528cac0410afa465291ec0410ee648f291fc0d7008603f291ec6770cde14d429b84230a4614940dc8650a477108491cc57d20c548de0038456a46b14dc29d9233813617242005231883248be29b853b07f60fe4002855d0e6548b629c8537200948ae06b80fca1bb02fc86e52298792484a913d0670a89489635b86aea4471a2c2f18203244341c41af521f8d124024833d0670be10d663458358a0e341c4390521d8a7214dc90c521b81ae406290cc0d908ad40161b89004a42f19340db8526a42b14dc29d85bf07f1484e02c83a2a4231a4428f9162a41f19040c28330a117018c845520d86060bd2905c3b90b4508be029822e985330a415d82bd184d30a661482d1187548262c883a49f931ae47e45205807a01149028c30a40f18d4277520585a2011c01e8c42a3f317241ff437d808200f4023804500420014001857d06fe0df42bc846f1b3647e461851fb82b2051c0f851f9997247e42ae855b1a7647ec6c852038a4605ec29552018a4614ac8ffc17b09ed47ee1ff83fd04461b8c34c8433071e11a423191fb1b1947f626a8607099d47ee29b83a7087610e45af8d991b2e13ac2748495092607c4342854b23fa14ac0d891faa3fb192c8fdc2cd1af147e66ce8d3b081e47de2d991f58e96088a8f9c2bb1ac50f9e04285b307cd47c615e8dc6871f16141db804f071d47be2c39142a3db16141db85a287cf103c1f351eb9b3647a61688e06a00f16d411190071a21479e20a8376a2bb184c8ae4fa7810a16cc2078fa707cd479601680271831478e13081810655478637786e496ab138c8144b2f96aa2de459d827b16620ae45974b4b880e2d2a5aacbc916f22cec5aa51df825601c25aac2cb05662d528e9c3bd00e12cee8e98b7923b22cec13b8b2e9677120413b8b3aa3bb092459a51db8ace157c2d851a1806e46828ecc35106a644b28ebcb8d045209528eac04d00e1474e1a88353225a47461688b5ea39f001c00a80b28f0746dc3c151cd804e088a58dcb1b0052008c59d4b1b963600bc58751cb8b0a16828e4c0a521d63ef237dc6fb0d72462a5d0c56d04cd2e365c6823b1741471e34e85a297432e845c651c58aca177a8e1d1750dfa1d8a8e0c3d709a546fe2718454a37b000c00780fc97432de48de82bb058e08fc5d045cf8b9e1b828dec35106a60a8c1508567001e08e28ddc6a306ed46e62b28238a36f1bac11151b586a246ce2e4809b04cd445e88b85a2a36316d437051af8b720f9a8d6c0070e6546ae2b283fca353090c1ed46ad8d5a088a8d3c533017e07528d2c7350d35468e2ce80630471468603f800d0165467e87e8196a33b15e4831438d8b0a0e328cdc059074d466604585b907d1465e04280a4a32b10943995193879646462bc8380a31f16fc2ef518d807a0e127d9c0451f651e460948790a317020c05251898b6a34428c3c6b70dcd46160da8f74a3070edc2c28391809e0e428c0c48d204945fe24683c722fb16441d3517b81b203f28bcc3cd070d45de1e78579070d45d62f285eea267076c0f19132a2e71a2c84fc203213d11462b383a508a2128286fc5f921bd45c66b882d11ba945be2f285f0a1c702fc871516d822e057a21ac205017210d42a3516b830a190427951698d26188a8b3c69322c5459610691018d22440283fd07f06bd34a61a08d28a2c7082c2a951618d1a457a87dc20521f5457e10285469a0726d46818afea2b712c44cc4f499e92456a0c7c18f032232f27a4c4b71e91457609084a0a2b72b3425689989e9312ac4d64f0582ea) (ReplayFast.packedGroup 6 0x1bfc49c4f4b9e96155a990c03700fd245619e8914a63f082c2ab531d8012005c059531b872e019298cc1d905e94c5e6b88ec5859e3a2a147c0bf051d3a9e7538ec5075e3a6a98ac33b14f529c619d8a70a53b1a0c34080db25394bfe04b92fea627135475a53119bc60aec732530f81b203e2986ccf51dbe4c2e2048ed2a61312341eb53078b2a0ea2982c4091b15373e6a282bd1b9d4c0e27f8ab0a49703c49254f57857635aa795cc991e560edc7ab4e71857639c2980d30107720efc63853019daa0eec63c4c779de23b4c1de8c76935b12d425389aca5ff170c13352fd99323c341d88f2aa5f7326478683bd1ead4be62ca83a09e9327c427f8ab29a073d24681429d823a0a724f0c337067a278297bcf0d1e9a119c7aa52d38aee4b4a543c16f02da2a1a87ec1f9067a4b8487e8192a5eb0cf450c49df867a0cdc4ef52f3867a2732973c6830cea1a0433692e6a5e3023c04681f0a5df000c00280c4a5db037c18f82a0a5d701741d252e985264492973c59704714b960788960a5c712cc25a8ad6a5af0764179505d8a124b5a816c33d228d073628480ed096607f4036854120ba1d6c0e6902ca5c307e419e835aa5bf483c29252dd8ace15b42f6529383ea0d6c38f87230d961b5c94952db82da0cec37c52d98436087c17852d783ea150c3ae875b0d961b44949d29302694b4e2c685b0a46b17ac91a505d8a1203b42a08ee1a0ba04ca76bc12125a6457267bcee119ee3b5a141c301050544a6894925d218d4b567638e9b082a33b2141c1ff05054b4e2fd82f69a0f0bec683428381d60cf414152d1807e03e2967c37106da1262966c5af0c4d417e15e8dc8a07712cc10080ed20be40ea965cdff076237d2964c17b03794b1e06281f0a58b07ec48552c38a2a13d2960c3430ca14afe20b8d00a57b3d5c78683af1e5540b6368902ca5771c2c17152b99d723a8c1d78e96a56f146484752b5802a003c06252b39cae0ef472752b182420bda957cd691ac20edc61452ab821e122a36cc6d90a8935a69558d68a3e347cc8f88d3aa55b307c68d83bd19f94aae15e82d11b9908be39b822ea4af312415d8c628d37381c92b8dec8c5318a434d52a98d9a1f92953d0292029371634485468a7f1a2429f4d699ad2350a6b0cd611b894a9682983d69a0f0cf43934c8d9a0e3232951c3bd076e37aa950cc431bda0ef4703529f864e07c294ec0df03e14a6e0c2817d08b54a6609082f4a52f12ec3135295801e01fa72ac46b1ca93ce66568f2707623ce28ddc03523753cc61d88f30845f162c1174f4b83b2127a691ce9718d60ec475141c9876a3cba0e3cf4b1a561024793419d9ed6348c20a8f1e833718742c0413b8336071c0ce41378276072409b5293839a065a672c2bb19c94a4621183829b8b34e415e8dc4a51f015c250528d8a2a193a945ce031bda0eec6215289931a12cc55b5287830a0cca942c411199149ee26284c70615329e621927b1bd932366538c8d19054a0e0308495074d456e259915aa2230424888528189f2193a93fc2b11b8d49f620387568e6f1bc439b87968e4f081c3935275800a49d2894c4bd225149ee1d88df8a4f3009461f5277a0be151a77fc3b7077a3bfa393c68d21ae1c9a801d0030ead33c6678840719dd33de2048cf6a4eb003403f525d80b20e9232cc21b0cb101be013806ea1db0804876429d8ae20a7292ad2551e2143fe27d90fea38717948e150f783fa43da84ec68b2139428e10190a28d5b4954356525381be494a918c2052461482e2c3920aa34f0d3c8d350e5817e4392865c203219541e61029078823b047492e52458a1a4912906c1152419479601a91e4a2af082c8ab43f18a2e0fc2881c20b2205422628a9088a18f083486350c18a2e4302393c68d0e4d1aa629b86a8a4e700d41bb527189c60ffa937c04324db06dc07f526b8de603fa934c03902a203f2895c6132255499e2c6858f0d0949960bd84f2a4c7082c2a8444f8c72113a930c1e103b206f2227c17b089e145c2794451801e046c228525f80ba07c292ec23305e9496e15a8ad9096a26da15ac4b10966266a159c2b51ace0acc69f42b585960ad46e45259a4b2496c92a83b71e21496e3568c7ea4b349643568c7aa4b3495477a5257875e37e28f9c2d123e5358615d82d11ac135a615d82d11ad149561de83b11e5d1ab664e83af191501be356806ea4a7079c0f29251a1be0a9a3f2c1ff02691f8e3f187e50ae9493e0fc820303fe23e2926c8cb095a2392925c0ef12c9492607880ef12ad3e4e7c989b51f2612a457f52478b92026c290851907fd42962f180b90e461c8436287470eda429406552358bd215d288dc50f07d6446c2aa81d703b613d433a8444a46302dc8a290088f171a343c544378172178c21b522d813213ac1ff52178cda19d432751b18d1e187a8d6c5e3243d43fe25284dd21fe1502816c1fb032d40860fd81989f93115c603c55f23592fc62bf902c97d30b4415e8b6c97cb157c0038faa97c31cdc3744bd5802a10022dcc57f008e16e25e6d1b70ef12f1e03e81649737009c0268b8f8d5a01c258fc0d7007e03f2359c6b30e711a8e13b8081168916e61e08faa819b0814066441f842e46c2141c1350d9a0d6a040c5b9163e2e3c90a841b17d214dc29d85bf0802020490a841b0806107c6038b7d18022f6c14186a3179a))) (q (q (ReplayFast.packedGroup 6 0x1b6aa18c0b922e5419605c9065086d19863308316a85f1824313542d896e151aa15c5e520cf1a2483393b489cb139422a4d6fa6c635baa14d32922b9509e1e69106a84b21fc43d801e934b0c044d2510583fe4412a11cf11082a3d7aa10c5bf07fd507e4c282fd14a550762d385ab0ae9506e339832ea833087410c8284a82f105470454159eb23cf42078d16a82715942ae85b0a8231824179540f8cea0cbaa06d0f90375502e03e8162870b011c2bf8384a813462437a86e32485501e379803924d603f40d18fc4a80b07fc1018902a807085c0418696a737011c9cd4053842a014aa00c5390a760f0c9fe4d65890211ac6b2518f8afa463a9eec41d27b943668e690d923d93f669da8fd926991d4e0bd820b0a2606fa3a8c503228e1d4426e474d8ea61d329ffc0b108614ff62c883a0a7d71a44288854e8307060c9f553d5806e4f529fdc11727f308240af53f780fa0f729facfc726523f029f9c24f07b94fc6136920ea7df0d1c854916b07d614aa9f6c1850c820cba3cec607097e1e729dcc66d0cd64ee29f5c17f003d4eb69d68574a7d3078c27b50a9830a42a29f3c6390c7a15d29f2c0451f554f8e004801b01f12e960028ba4a7c31a4c2a741718e6a05c29efc6910a9d4f7602080b2a7b7181c30f52eb88764baa9ecc05907924f5e01c815100fd2f865f08170a7ab024400f408f811e3f14990438d82a24cca0b8c5330a620e32043c6f5010e097c0b88696a70f14849c353d3801e08cc15043e98b660fa29e8c6e323991ce639c86eb23992ff62c38bfca79b130c9d553cba3661112965c3530c121a128fcc09b23f13de603193cc9ca308342a84e4d8c0e18826e1cf790471357e6e182d10576357a626ce4d1ca20edc62652a3a7964a8c96553cf82b6054c95753cd8b3a0e929e5cc49187e0ebc6204d619ad20ecc6b04dc39a6e0af46e153c9a1be0a8a2f9c5f70be61a129e3c4691bdd38362358e0ca1af0a4c387501d9fca18fc2e48330817f02fc80e46c98d1a435a245c5770b6104d607684a9026a1b2424553c58da21c741ab50d7840e435a9e1c6050c0615d29e0c68b0eaa1e7c8b750f784060bfc88290f6a65719442ea932aa77f178c2f7507f840641fa75ecebd08d63a6a9dec609060e45a29ddc307212d4ee61c9879d03d2111a83fd07f01954ede38f8fd6a28307f48a046cd8d9a4d329dac68922bd4ece1298624a7631a3c32753af995e0af466353ad802e0ffa9d5c607093d114e22984f6a7531a4c262854ea74f15e47d553a58b7e100297cc3a125f24e8e2cc8684a743404c0de539f885a10a49cec57d1f554e6e2bf8faaa733131c2a853958406308a583c68b157d1386105851d09c21542545c3031f1d138628e9387098e12f426480b10a3a082c2aa868722724e6419a827d085a0f7c270471984060d72270ca8b12a62afc58193950406446c1ae8b070e4618bc0b9844d0e3213829ccc1c302a63e1c10585550cda19ac26384bd27323e24223912d211648328c3d18723154e6626384c927294e5e54b833715054e565458953157e2b7c57c8b0d066e4296101868b214a0d7237ec5e50bde1bf414653938cd642429c8d07f01914e3e08a815ca71b0dac1b69258a6e74dcc6cd538b8b2216c29c4c51d24c54e1e1a293858bba195a9c1c04507054e062e283f8a6ff08fc17b537d8e8e1c0a9bdc20d26f313249bbc6930aad4dd62be84210bbd4dce6c083af1b194dc61b69370a6c31a2455e5333836a4d8295bc1fd26653b5e3098ed6a157179c85544518c16114294cc635256d408e309929887e318f41f843438686408a947c059251d2b3656b84a515994d4e9a98dc4a6e316542ba536f9d7633a420a8e969dc30804770524da49a1fc29b6c8c9089a235a797cf2f1dea0ecc7884f2f875a0ee479745ed9a2e3cf42048f0c8b1b16342f6536b872644aa9b4c13926cf1b341ab4d0d880a3432980c46f19fd46be23584811a7941a67a88f29076e325a792c68920d217ba6b9cd73269931de9808c76984735cc8404c1b98360ebc6114d73a0de4d2a045c08b235d014e0298f249a8338342378d409adf35bc2358d72a6cb108c3275363890211bc74c4c33a6c630b42358c32a6c712042378c80a6c300fc987535f9bde11bc69b4acb89aa133408b84a0932b2b2c2548994a44f1a24913535d9d2e31ac1de8eb8a5674acc628535b98ea3ba41de8ecea6b334fc0948dd8a6af10e47f54f659f2e059278dcf651e42118c78d4f6588ea11ac7b253298bf64ca29aac03118594b8e4d692e2a6a71a2483350718d1641c4841535189823fca9a7c4b312b5037606e8456a5c726642548acc9b4336842358d86a2b7456c97189b4a69b1a2c1af534b8d1617ba86bd0d71fad342e1d88d0aa6934b8c8ad8988a0d71a248355347840e4d1634685471fb241f29a1d06f21014d061b6836b07b14cfe1b6836b07a93fd650c833915151c3e19d8fd50e1e451a784d1ff0a4533ee0f081e9013a3e5a340c6830d02170c13392ff012607c23b7c2051fe9038667d80e10ede105c2098f089feb028c2858ff4a67b014c118533b867627c299cc03701654cde25e8160a66b1284269533383fe07d448553318b76177a997c2070a8d4cb60bc833f065d4cae2ed8574a653038c22d53278a22193a992c93906022412991c2c7194d287617d8a1c8dff) (ReplayFast.packedGroup 6 0x3c7e03e93409e0701f499f4ef9894a12a43f44ef18d2641b276fc6910aad3b6e25487f49d5b02d42214e9ba33e1c6272ec0a32461343e1b5836d1a1d391e25188bda91e0db41b8849b259e33b43fa81d90cd612cc2ab88e69177179445d43e186da128c1b8849b03d20dbc967867b0892078433984f719da523c00e800b0966236c45e88e72422146c07c881d116e1f4407680a307c232da687c5af07a534063048622832f07e40b7819699db0db41b8949297fb347c68048df8c120bc2394c7a104961ca2447c1790655217e76d83af1de11ca63948bfd06d60db495e47298e52343c42f8f550a0e51fc46f947f24221404469485f9c060b344478d0f037213e4394836b10be3b4a447c72906d60dbc2f647ab9e8e223c781840f1a011ca66768e03003a002c39480fd0f551ca63d08729029e1eaa687c01d001603fc3d5442f84f610ba394c2c70ae200741b5836f1c8e3a6c1539273061a0c7439486f51a1d391e15d8e5c9a1f3ab48088e4699db380c67687a1003a002c16382d11d1a40fc6bd4ced859a380a5c5cb8b1e992ff612987a0971711b46cb488f880e223a42fc36b06de0dc476f8eed1dde217c0da846d1af5223e20a8d0e8f430dac1b692fd0f41222e5fe8b8a8f434cfc1b5888b0f42320c6f8836b06da3be40ca888f21b23c7a447c36b04a2090c4478e9a8f434cfc3d08371111622762358e0a8f43400c99f836d06e2222c44e8ced215e45744508571003a0a9c186949b06de0dc48dd82230dd2113445381950f8620ac3978f450d16080c05b85e524fa10243d050af8ae20074152900385763a02763c693215d33b62b8801d188a33b41528ec699db31146768ec78576317a676d33f06da0dc48ae88a1194215c400e82a7061a1134a4d489d805200d4622488b86d6092411d827704f2229c0ca87c310561a2c05b888f19da3a6c445802320fd223e18082fb0fbe212c9dd88a891170dac1b78ec725aa3ab4443c5b30f2521fe2f2883e90bf4c2c67a4829a00601c2400c6730cd2188a3e0c58b26791eae1b583711b3d1afe31084fd8ce6194226fc515240d065644e836b06de065426f85dd084d137e27e888b09be227400c800b212602ca27ec89d032a481c44384df013e223c41487c1003a004c00c800b246213f427f9425016220020cac4df013e223c3e0882909f20654918888a89bf1f0444e84df11161afc3d5851b0a3e52aa3d5c6bf113a137c44587c10f5621fc051909310011eaea4f85dd11391afe44e84df11160654a4f85dd0d7e137c445889d2946221c280887e8d7f137c4458d19032b2274a51888710521f0405b84f90a3e20040fb816f01921afc36880f10329137e44787c11052529427c92310f8222741b884df110e1aa428a94aa89bf1f0444782051052179427c8f252012487c3ac8ff70ec6161c80585b50f560d8426f84031fa1137e26b8829111e1f0427c90090eb23fdc80582570a7a227443f852509be43bc42f54ab90fe028c40054a5911e2274903949f110e173427d94a4a953081406454a7813e03228a2c205228a1512a52c8290bca52743e054a38a22481aa50c4cf23fa1282a4fc36b06de10bc070887ea93b081479253418b5e4d02a4dc36f06e2218485488a2a933239c34488eea92f101c79f54959b960ac46ed520786de0dc49035493822e126aa48c4bf291f181c967548d8a2651faa45c1170982126aa44c60709764b3aa43c1e103b206fa7b0c14f0c493c767b0846b1e3952161b884b1096a129c3f488e7289a2312a41d051099d52061068554a8ff05ec89348df8a02237aa3ecf23190a0edc77d547ba1f642cc86e4dc9859a3722a3cc5f708a951de85b9383037951d61049158a59308249645473800e00140d38186a8e30b3416782b71a61191632486450d0951be19f9058a8db0bd42cc8613233551ae78684811b2d2fce20a840917e54b1e34784cf0c4d16ee2dd85bd0d094a7e97892c69acf34fc15d8d6685db0bb494f496381de03c44b154698cd217f2a33cee728cb3b3c2098cf2a8c71824a30c68f0c4d517e0da9262a8bb101c755498b8d264c7a4bcc97905fa262aa2dc11b28ad0fde06083f693170bec4c55109a21211e423a8d7694af118c74c497992f20c0452b4d1f88ea11ac68f5423a846346aa2cc3a90aca1002a2bc607093951561068556a8a71a4428d854ea8a3029c5d2541b81aa506a1fbc3f70889513e3cc8fc686fb0e0c1be8380a89b045c30384c30939512e0fd84ff0a894ac630992b0a893138c99446fb8df6462273bc4151cee39baa23c5c509d20ffa9e8d1b304d60cba7e5c5f308b539f627581a30a4939dea238e771ac6100c9c14e779cee0d94a23840f082e100c1d58e831ac639f4831919d0abe15fc7428b551b8e161473f821308c63a041e68c5d239a4f4437286e10d3a3f2a73bc403082e103ca2394491d06358c73e8e7720c60f042af8e8108c62d5473f5449a706358aa23c0e7080651165f891f0a887138c22d544185760b341688d5ca87f132ca054bc7841a04541818bc6a77718249dd543d8a121e2a866c1f70146433279bc5e51e6e402aa1dc339210550e605881c0a86f15b422d50b98e461d1c2f180b9217202e439187210d8a1db406493bf013e173421650e78a72439aa1ac55f0bbd125e24b83a8a0b71bcc07e80ff0282416aa19c34d0212)) (q (ReplayFast.packedGroup 6 0x742b0856f0ad2002c21387cf098a132c07e847d118a1f8c46084fb01de366223ec00b003a0f843948019099603f426283d306c20f8423e844d11a61f9c34487cc88fb0dac1b88f0b1e9e11f46ca47cf86e22284451889f089a14047a7442786de0dac21347cd82161eee07788bc8f6f0f4c344836107c203bc87647af876e3a4a1e9c7af024a004c00583d300fe1edc3e7806d0f411ebe0ca887f00321fb426487af11c51ede45383d387c21ca400c84c511c600642658edb07a60d841f0836f10ae23243f6810f032a1a34827903b09f62054479929911ad1e861f087a106c200641b5836d24b2187463547af86c20f8436447a98a0e1e2a1e9c019060a0f4a26fc36106da3a8a1e9c4df0fda0db41b8915d1192042c0ca81ff003218241b083e10026002c3e783d300ce01fc09c88ef0d964edc47143d389be1fb41b6837122ba2324085819506c200641b583d311c61a3485d8e53114d0f4e26f87ed10fe0db41b8915d06c2006400e836b0016131445383d300da4db4633948d08da03e46b8478f98d20ebc637478787620ef475444df89be1e1c03e88a68f0f137c00c93bb060e0db41b083e106d61e1c1238ea68f0f0d841b5837102a235ba26fc01920a20c1c1b6837122ba0f842b8801d06de1e8426588a707a64db485482a687a70d841b5836d06e23a9474c83b118d90d8600c83e106d60db41e981950e521ebc264836111c6081c41d87cf22c21d7c9a28f9b0eaa019c3c787a910ad0d860ca83e10d161e1c1038dc50ebe1db43db84df06c217c23dbc78707c20f4c0ca82071b8a1d7c3b68f9b268a1a2c3d7801906d60db41b783610be217842f287b7089202d406580670f1e208c3d4d3bb0476090c3d4436186c20f4c2cf83e10f0e0654103934506d60db4120823b0f530afc951436180321ebc9dd83e10f0e065410393451b8a0d843c788230f761ea4361833710891e3e17d81948f0f1f5c1f0872900321ebc2648edf06e2513446281950d1620dc3e6916f0f0e1e143c7874f1fee234c3b182292776214c3e8c6010fa11f5e1e9836b06da167c92c83e10e5200643d784c9032a09049dd82fb10a51e3e3c7872507c21ca400c87af0992238c0ca836f06e242a4435943b10224a6447547af87a60eac009800b00fe1ebc2cf88bb0fae1fb40ca83d306d60db43d993c124aa1f0e12693228f5f4e341e946a98a363b1a1e9c8bb07a61f7c0ca801910fe13244528371289a228445783e10f860814346854706e21ebc451949b0d52200a3d7c7c3040a1ebc1b090ff10c220ac36188a687a700641e984cb1e3d0f4e00c85af06d60db41eb88bb07a61fa403388bb0f661fb43f0c20507c20db41b78689276a1d7c7238f9b0fc23ab406543d3803216bc1b5836d098a0f4a401d04b10053b6ea4880189ca716bc1eb48e78bca239a723c0b92169361e1de8e5291ef3e743aa48ef8d26131496648e784520a3245dc301032922de30482f4905300a4414481d9a2a207243fc3e10e5120be339865289bf137c45d882e8c5318a4038483f83fe4d323e8c44d25551ede2f287b689bf178c2f3883a803320fc3e8887f0032239c26f88b70a0e0f8410285410ebe1db40ca868d22ea23ba43fc7d111de0064473887f09be22dc283883f243e1a241f082050a821d7c7cd836b06da0dbc91880b7082a103c06584351de60e3c46dcfb523d9137e00c88e706d60dbc477949909be236c27d88f70ebe1db441f87d12462361c8ba48f78032239c47783e1276a1f4226fc4df11ed361e2e6809f085534562358d80903b0dc46ca401980320dac00583711b0e22dc47b9093103a1f4405980a31a2a11ac67e4d879e8e0dac1b78d87084f109c13f84289b0f006400588b711ee528c84988db103a02cc3e8850101463462466c6c50ea922f61009276915334bc15d8d4e8feb042c3f24465840a3f6a1f0c4a3117a128c1f087f511523b1c6c388eb1b0e128c1f087f511523b1c4668811003a002c90388d30a0603fc2324d87894a3d12468d2bb0e2111961f0836b06e23dcc6c384651e2d233625188a90fea0f848b3919f09460f848b384a3094a129c78f88a491531fd446684a511520f84473903111ed1fd61f084a31db61fd4462927322ce23321f0ce4711a212941f08f6107c2128c77c904d1e3e239a77cc3e11c8e3be4468504d9c8e129446843e1a15e100c1f0801906d6002c1b880b3036a4132454c4a7115142be93e8e47215e234293ec8b71e8f146c47b48d191a249f476d8f47118949f64689273894600741b5800b06e203e46cf48d1a4e60f84251801900162344908851b0165295e23a8a56a4e7128c466919f9e3e467a676c209037607840b043e187c233b28cfd48511413b6e29e85710ac215bc2b48ef909661f8a676cced1db542be9bd87f49db7128c76d88c5291e239a76dcedb1df140fe184943e9db7239ca4288a509460dac1b8904d0b5e3b6a1f0c4a507c13d86a4288a49e071a2c2f84edf8bca20da76dc36b06da3d841ec4ced89460f843fa8f0319d9343e1068ede99db0f843fa84a726f622a23fac7f50952129c3ef47f59db6128c68743e19e8a128ca4788f7094633b4a4783e10fe93d1e251921111a13d1625185710ac215bc2b48f450fc612d44668d0f11413d167a288c526f623327a2c4a30ae215842b78569096612c43f188cd1142) (ReplayFast.packedGroup 6 0x87c10d92b1118614c40fc821d10064104434816d04ba08642ee8285013e1f2c05b81990e460d5c17c88df11c90666401825d069e087c10d86d703aa066408182da8397087c10e8803208208640e581690cc60c642ee8285013e41f439186c50c5a1ff43da817321f62034844880a8c5b05a410f821d100641040b6816f0f7a219c87d908910c90c6610f821d1006410418c886302da201a18cc21f043a200c82086630d1a073c18c909f217e028c20b862c8cc721740b687fe8cab1a3484f80a30c590c6618c816d0f690c6610f821d100641043de41cb84ba0c6405b87bf04ba0c6405b87b504ba0a5c18c907d0e461b5c14380bb017a02dc0e580d10cc2097405b87c481a3086c10c8dad043e387c4018211043a100c2ee82851c5a027c2da81930f46174406880310efe1a7a18cc803063217342ee86550cc61ffc446887b0d121dbc3df46638fce087c10d92b10c5a40cc33087cf06062b92316c2070c5a097232ac803063217742e6825d0caa081c331862d8c5a204a331c25d0a16427445946558ffe142c43d43199006086410e8285013e0c6427c865686330c6432a87ff20f21ed232ac52d043e086c958825d069e07ec0cc86a10da2040c38e82ef20fa0c0c441810b0fb90c66367871b20420c62316c5e518450c6683e87fe85b70bdc27c865485af097405b834f043e086c66b8cdd05b61b7214bc6df052e2224407825d0f9623848058ff928750a5e36f825d0432087414b87bf0ffe223405b81f70d12402c3818ff70d8a1e1406487d722e90a5e12e8219043a081c14b87b5102602dc2f2900b0e063fdc362878501921f5c9a542979006097410f821b043a0ce40b68e1b1c7e41f438d8ff70e1a0c64331862f0c5a0a2c05b80bd01761e8c3e482970cc2390c3e282d70bba14543dc865505e11b7e10f821d1006410412e87fd10d221740fd87bd016e21b42f2900b0e0620443b086c520fa40240c880c8852f087410c8db5043e38fc10d8e1b042209441278e4b1896161c01386df0ab2000437782972285207639183569007097440182f9113223c43e985e50d16080c40e48218bca204240ec81106bd205642187e710dd2046390876d0e461b1412e8219043a4d2c3eb90ca9007087c10c8f7a8ff31c6c7fb8723069e02dc10187630feb0b7c0ea47ed841614743f446a5862e1a9418c47e98d2615523f3c21f04360c1446f47e38e461d1c87147e1805e462a3efc5cd05091f5e2e6809f05091a9612d86a48fab4c7414247cf843e086c958903d11be49323e6c11727991eee25987dc8f6f17c403387698b3e0952354c21904361aa21a6c34d043e086c10e8e651c9238ac18782dd86220b6c16e87688f6702e483f42af9b8e37541578d3a8f43142485f47938f7e1ef419c87b48e9b080c9a645b7a562134a282c51d1f0d137640f80a3117e50c444c42838e9a137212ec84104ba1fe4141909310690a0e413879305061e2a18acde7057639a2141c84104ba1fe41a29387105a141c280883510661a44719425d81e2209c19e81f910721a2c3c9835b0e421db438d870d0e461b5c420853f104a05b4823828321fa0c5c18a862b0cc616dc041850504ba20d437a850b0ef62e549a5453f843e08741a090408507209c19e81f910721a2c3c9835b0e461b5c420821f0436411c14984f9104214fc41a86910a0a19cc17b810303b204542a987d509460a0a29fc21f04364ac441884f9104e0cf40fc88390d161e4c1ad871f0d962104285853f105a1f542ee811520720bda282c827067a07e441c868b0f260d6c39186d7208e141427c88410d2209f4327450589f2210441386570bba20b43308505106a20cc34886350ca51e4e413821b06020bec3ea883d27762082394c21f043a0cfc44746a9861216bc12a46618a1642fa2c5c5dd016250622b8c66105c50db60c2836c8ad323dc8b04561891a422a29fc4ad0fe913de33d866d0c3d137e13d81be88fb4bf4213c47d084e0eb464544d784d60cca029c58b00a511f663f8427876a0eec77a43e180521e4a1e9c47508c63c5a1b8c5030a122c121b7c1fb03f207dc49a436d843e0874320833286d713dc27886350a550d863459220832b15dc2ef401d803a31c41db8ed4803b0ec41d78c78803307fc36687e480271324354400b832a0eac1f0872906c200741b5837100321e8493484d70016056c9b1400b8026002c03f401986c200641b5836d00ce496430e84df07623a5a0cac3d300160f84394801908fa0654213836f0996007407e80ef09af0dac40e43d387c21ca400c847d032a109c1b784cb098a0f4c1b5836d0fd215841eb80670ad10dbe2b8801d06e20dbc85482a709ae13e41e9836100320f84450949b0f66229429f875d0e164ba4a41884a8f67528c457442788fa0f843948019003a002c1b88427098a132445088a301fa1ecc3ef442788fa0f843948019003a002c1b88427118a234c45284cb01fa1fa43d9c0ef0adf11346ca442788fa0f8439483d300320dac1b68427099615841eb80670f6e15a63f087b28ac316bc00c44279142228c267844d06c200641b883091d65065623e8195084d11f61f0872907a60d8400c836d06e2457425f9489289a212c45287df02121a243dd419586e20dbc2778669224e075c2aa920728fe42a41b083e1032a278439388ea884f0f8439480190ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x1794009833510721ffc345939522e61c642e6809f0e461d1c83b83df081e201c28d842c907b20d400987b5068a1f4a41ac189106920ee084810b0e6d0db61b6853f11b920e61a28012906f20cc41ac06f043e08648f8483380260d144784831843e006c10c800909c203f48f8482d8cbe057a415c06124bd209e0518fe8904b0614320916b08b20cba411c7a30379073e0e781d10ae12086104902f037520461538f7a90070af46e047fd8186007a3efc1d102711f6e1028fdc89331264895860b05491f5e0ed80551fe50c9619283468bcf18d4328428f8bce0a3a3eac67b0cda18823e7c0ef060212a408592a906ad1f2e25293468f93032c064804f00460214038922501491f161a281c28f8301148bd47378e6e1f023dec02523bd1eee2ca93a285070a0c3e8400b801650723dcc00b27a91ec6005932a8f5b002c9d647a780164f9a0c1c00b03051e96005940c8f47002c87c479380164f0a383c00b21591bbe0058f648dbf002c67d46d9801648d2367c00b21911aa6005910a8cb3002c32c41678016059a34fc00b1fd91a5e0058f988cbf002c7cb411f8016047a00fc00b003d15d600585748cab08349cc45718e3e1c6c385857085a705b414982d30e0e1c242b8c70d0ae118b6009853f068a1ff22c5c33f01ed040608083468ae707fc9b4405180a210aa272c20306bd0f4e23983d2892f17947814453840250b21fbc2071fb1072e2b981ca869b1a3499743198b32125a188c5f709c90b6e2638bc685b318d496142d7840e5012048c09127b90a7620d918e852f13249de417f82fe114a144c6032361096e3469360845717a41fb41fb83f61b620e5c60d0539034619b933a817b030c98d40bb83f240b2028c4310a2e1002009c0d10456004c3df87c50176072c3e5401380a2004c40180bd045622cc84980d111c2072e28390be817b080c06880bc80a308ac4468051040a072a115c0130b16200a028c25d0bca086410e887b00a20a142e680bb1112141c792405190f6097405b8803013e09fc06486bd0e1a08ac028852d0a5e22240cc8884845708ac06880131006087c7ea88850a32066473485071111014612e85e51fee1d8c805870d0f5a02dc11580d1069e0c3c18886a100a21a943b380bb0d122222116ce751cee337a068c0d1066e08ae068821f043a200c820825d0f7a21b410185e510224d3417d881481a3223440187bf002608ac908888901a208b4258889310ea096603e86a8845b1eec444422b8f7e128c06881cb81762222068c20504ba179405b8219043a4ed4835875f0b9a3e6ca5382848177004c84988028027004c3da80bb04ba204c2f287ff040608b205dc21f043a200c82080130ffa0cdc3ff406f8036002407f40138026087c00d8219001203fc0788d5d057634d2009c013043e087440190410f25004e06880bb100601bc3488013039608aa009c21f0436004c12e80d1017607dc05b8803043a41041a7852f02de09642f2868b21021c8c38d81d502060bdc2ff86090ece18bc437425984ba02dc10f821b04b20d5c17c88df11d9096610f821b2562231c297825d069e1c8c0ea810302160bbc18187ea8027034405d8013039623b2116c811210108ae46a86350a22194a009c0d10176200c10f821d2082006c00480130b9a08ac436885501fe0a4c0788d5c8457427412e401381a201bc40181990456004c46a422b81a202ec0e5c1f7017b02f48404013839605b40fb852f0026435c42a41cb900601bc0cc821f043a410443688670a5e05bc00941998d22433a05ec82104b9004e0fb80bb04ba42043918013016e0d3c0ea81990179004e03788030432087400987d4817b09742f281f70176420438d8ff70ec602dc145868b043e08744019041069e08443ed87d90f4a096c11682dd1cd602f47e8419980de087440182190212042c42784bb050a514c98e40d18176200c037821f043a4104331888d01a209fc98e851b0cad03460fb880304ba086410e82850b9a177443d90cd0146197c16b88930fce211a05ec25d0432087420190cd263a1f7a05dc21f043a200c820833b067a2172037c0bb0ffe01bc10f821d1006410419d885c817701bc10f821d1006410405d83370ff902ee19e806f8332072c03787fb108e1a34401825d04320874330884d0bba0a1404f90a30f7101be0e5862d052e087c10e8803208201bc3fe822b10ba097405d82870d1a087c10e88032082086433088630bba0a1404f909f0f7902ee10f821d1006410412e907d0cc204343918863039e02dc05e80bb0dae0342115c21f043a200c820825d0bca21b2037c21f043601bc1498e1e821b41f47fc828c80df0a5c12e825904b6072c3168803043e08441448287045a0b6c1a6806f063205b420185dd0f4e3f44735406fa0fa1c8c10f82191b820974115862d0a5a200c1a7821103aa042408682d91cb21a7c2e685dd04fe3374127802d18ae473403786e30caa1ec434b469f843e08646e0821d050a027c346824f18ae427c037434d8c5a14b4446868906990b6e12e8287051214b41a7830f05b60b72316c20703f61ffa16dc68d0d1222320e5c80f0396097444487cb11c202dc8b941cb9006086410e809f050a177445880a30f9506660e587cb0396222440781991162087c10e8803208221a414b825d0436028c98e8cd705122384408943a8333) (ReplayFast.packedGroup 6 0x13ec57543e985a22dfa1f1cbe916a20aec5ab431b86b214dc18d836d8a1213ec500435986b22fbc2028bdb06da0d645f7840d232a2d121acd21506b10db61ac8c0d08162fba1acc5370a763ff4917835917c6105c59e43598822104c5a6431b8a6a14dc9228a030a02283218bc45b0c62194a189c3510a6a1a4431b87ba85a70e0c1c080030ab60e9212ec0b1038509666e782d11ead08662e985d90f25074e259896e82e7236c8c1410f8932046c24d406f838a42a200dc3a724b1004641e801100de0c4c42a83eb04b2004c10f821904fa09ec00d83e9021e0a4c2448dbe821f21b429f88f08037204c0098335043e006c10c821d0012093c12883090fd603dc08480eb185235a4454806d0b4a1dc43bc86f50dd647346e793af05a64622037c83300230c4c41e825d0026087c10c827d04f6043c18680110cb61a2c423889905260d1433187ff00de0c6c07886b08023043c009825d04fa17941f5831304b220f400d8011002e00240b9884705260c5ca1281d3068a22620e9c30d04ba02dc0098335068e198c3ff868f03ee028c0e9909b0c564a0218bc293061a004c44c83450d1e198c3ff84db03ee221431781d384ba02dc0098335069e0c5c38887150e261c5c38587010ec60d640e9866505c50d663fa866682e7043c009827d07d60c4c12c833506b21c6c386836d0a5e216c009810f061a20f412c831307d609f419a83590e361c341b6852f068e1c843b6827b02e60a4c89885d11172237428b83e28ba3004c19a825d043e45d473b90a28a5f004c19a83450d1e1fec898880d0c6a136c32788070a221ea4407436d84b2004c19a83590e361c3439186d7107a080c186827d062606242e883470d1e0db442684db228e21421b6c16d00260cd414983170c56193c27c86f8821f004c13e83eb04b220f419a810f068218b4347885d0ba20d64431836d10ce136e31a928c86db1c8c36b81f700260cd48a3410f84ba17941f5831304b220f405b8013066a0d3c10f821d1132216c43882030d160d64394836d0e461c6c40f852f02de1fe40ea87670212043c31587f7119e0ccc18484c32766403a1f5c3eb09b621ba1f5c31310b223b412c883d02e6004c19a827d04f6224c1ac871b0e1a44c446c88f5068a20642e888b507d6145421645d18d16004c19a825d0146428a296c6b523150c4e12c825d107a02dc0098335069e087c10d92b10fce14b447688cb1126179429882030d160d648a487230e3617440ea83130ece17fc90687cf0fe1174610d821f25621f9c465810302160bbc18187f08a5b0b543f3881509b714fc47a4259843e086c17c825911be40f43f883011125096612c82fd0602211a12cc4db002609f413d852d0ba209641a2889904ba179417c883d00260cd410c821b04061a2c84087230e421b143b687b70ea9174644682fb10a914b63ee82fb0fb109662e8852d107a087c00d82190ac6002412c8fab01fe357c352821f04320874423829301e2353c358cd311ad6121c65846a584ba17940fb8013066a0bec840907110921c8c1de88cc8ba31ffc17d87fa8a5b216417d889289b7136c17d885d0a7e226226ec6070c45136e40a853f10b5136686d91cc89130aec7308cdb090f39dc5cc43e9843e086410e8e3d057636ca1f2d2b106150f8e1f5842c85bf1a242f84211816e1f6a0b9c013066a097441b85e502e61ed405b82df04224e548b990bf268e41f408684170e461c6c39086c51fee1db43aa900b092e16d42c383bf0dba174216fc205016e1a2429685e50e921d0438286c70eb21e14805828d019603249da854522ea17c40268023082e16d41df85d10ef61e0437a8fa30d621ae48c491ef00e2462c0b69432842320dc3da888102e6081412e86890a5a179483b843707d243941088f2520d6136426d84dc84230f8c1b3821105be46b42c28fd085bf09741f2820509fe136426d82df21f612247cd875f1b890b7e1b3820504ba02dc344852d0bca004c19a834f05be371472387590046013c7fb870d0ece1bec352828c85bf0e2c344852d04ba17941a7821f0436128c3be85f11f721e343c285ff090e469c7fb810305be0a323bec58507663ef436ed1c70ef90f961f28205016e1a24805947b0e063fdc3b086c50f0a1514a2580cb22ea008c8e444dd89460e2c12e85e5069e087c10d91c30bde43cc3c685ff090e469c08182df85be0bdc24f884e8913081412e80b70d1214b42f2834f21f61b7435e90f509123fdc3b3828d05be1cda1f4c7b5106e220483b817304ba1a241f487030f1a402c8ba84dd0816103c91847bf8a1639721f4c25d1102081405b86c50192032c34487610a8a4ed483b8437010a10341da84a5016e17941f487851fee402c14691991f5e1e5a1f4c5e522ea17c41f48faf23051ed63df87d30f8e05cc12e88370bca004c19a90bf20fa081c61187230e361d1c7fb90e321ba102c41c87b509fe13768cc873b1f5105ce42088e91082097441e80b7106e20d42f28013066a0d3c3f1880b0ffe1374299868b272a45cc1018719214a201c391871b0d8a1d1c7fb875520ee10dc805828d21721f24011883b0a1e1bec0ea817310191f8e4208837107a20c412e80b70bca004c19a88bf113222e4345939522e61c6420787e2908320d4009884310820d14405484380260d14407484184ba20f405b8837106a)) (q (ReplayFast.packedGroup 6 0x330c2038cb690f706c42a5820e90eb08240de48718ee20e92437c86f1b1230dc1d88d8e90df21bc1de83af185d21be61683b71af921b66358eb9076e3a8a308c6110c1a15d22e2c5c50a6d21ae770845290d3384c6f883af1bf5219e6228e13077a37c2432cd5f18520ef46b4486385763382122c2451521218630b861b0a6d217604980c490b708240dd485990b23b541d98eca90b30eb41dc8edc90af2f5c58c83bd179d21567678ee9075e3b62429cf391dfe32241d78c9090a331344288d87189d21461d783b118a521060a0814d03e1007600e88411d95213e7dd8fe6909b1824310436b86d61492425c229171a07c434b86b290931a3c328484783c6076c0df48458ce619a43104843859234ea420cedd077a31ca41ec2d11ad920ee76c8c7507623b3a41cc79302cd20de24a83a282ab05540a181f0906b18ec1974833828a055c0f848318f4607c2415c0d7003d207e07780f111f1206632f8fce902b060c279481383ca07740de44ef8f4e13ba407c8b705ea163c2d8480d81320254342480ba006380a403c31f064e0a12401c2d11af11ffe6cb82d11c051fee33782a48ff312bc58047f78b8a100227ac7a709e90fce0c183f301391fd61688d668fe31fc416282ad1ac51fc66b882b91cb506060c087eb82fa007a3f3c6230c060a923f1c09907fd1f7679792bc8fb312dc36447d383b642c23e4c353022a07c231ed441100634d21fac3f50c7a4fa422447c7896603bc180868d067a41723ddc20d022e4cda3dbc05f00b607c23dac1e31ff63e342f484468f2f40f481184588f03005407e411b893a405408d80fc8efb3684234847b1b051dee04b81f08ef30c240b1412f87fa0fec2e284f2825b181c25f862682571de4096812f025634ca096cc3d025a309a3bcd35918890206040882a8ee302043dd472981024f2238bc081253d16ee04085ba8e2b02047e54713810251d2322c0810c890bb604082ec8e23020482d470581023efa380c08123f5023e040808e8df70204a0340dd81020372379c08124a11bae04092f08be702042f946b581024be2359c0811b851ac604092ca8d530204935468581023f1233ec08124cd19be04090de8cc702048ac465981021aa22e8c08121c1165e0408f6e8a7f02042cb453b810219620b3c08102cd14e604086f28a6f020434241f1810207c229ac1f9067a4f1405d452f841249840b04485810220ac1d2444d8d2612ec9ed43e98dca1a748e543e3932a0d6625284b31325091654784ad130507b62d4857483cf02c429140818cc60924358866303ce3004040835903bf06dc88c408196fa09140ef8081089a14d429c81ed07c614bc2d78f9287c70b445ad41ed810207b422642458d62020438841df81021ac40f38c0103be41841f141df889a1c1429f844d0102077c0f6c66f0a6a14e433e861f1f25077e04086b103ce30048308245089a12140ef866305a207b21acc6fb16c5091604086b103ce300483081df0e0a0b4439c8b1283db09145a941df8ba21132040c6b103ce30040f681df0e0a057c0db80e7089a0d641f4853701ae461407f800308ea2cf45e9853b010114de22686b50a6d0fa635881e7180206dc07383e9008a48f407f80d716662e9ca00808086b31ac40f38c0103da077c382815f036e113435a83e90ba20d6402280ff01ae2eb22e8c6b508c62dfa1acc38b0ba21acc1ac85368d6719bc29a85390cfa187c1ec8acc8a6f0fa42318bae86b31ac40f38c0103da077c0af8bf7024a198c06b9185048a0fa429b835908c22f8a29bc6b30a6e2d1c2308b3c8d6711d45c445378ba21b7458e8bdd0dd61acc242444d8e0a1ac41f481e7180214d429b8bb117021c045b381b701ae14948c280ff08062d240018045010214ec5f585d108991c460f3906118011c1612786628e030b445c046fb85a22df236ec41523751ac636e86b104a2198a375c02723a91ac61f48ba30d622dcc1688b5901ae079c6008081230a2ce236ec6b1059a2df235ac44b243a0f8a358c2490cc7198c5df46a381ae49b21f4c2b705220fa433182bb0d4609d45b846a385761a8a352c003223d1a8e1248b7c87d3198c5dc83e904922dca333c8fb05f623f2331c663049a198c16486a28cc7079c6008667243a198c06b82c716fe0b0c5b981b701fe01142358b748cef00e403e874a8cc70ac43314667858e0b245a84665807203fa29dc5390a7618ba331c2c716d918be2c883a88c5b0bf452a45d18ba22c9c1d88bde8ba700e407b44d789ae0d1a2e8c3b5075a2c722d2cad90636266a29fc3b5164914be29c853b27f912162428796889b46ec5ef43e985760b345d143e38a6e14e41f1900507d22d921acc5390a6e2ed48028c10863712b425b8ace83cf19bc33b84f903ce0c6c32741e783ce14d429b837106b213ec50a43598a6e14d41b88a0e8637177418d41e786b20c6c27c81df03ce02c40de4359889a0d1490e844d0366039c29785350a720d645a380810a7e2f042398c0f02a61874268453f8a6a2ae40f6867d05f20bec535824305e914be226853709f614fc2978345156514fe29c8537068a2bea297c44d066a1f2a226c31b09f2077c0f3943886b314d429c853716021134582431b89f219dc337831b0ca60d6218dc31b068a0d6224cc9a515450d661ac85350a6e0fae1f58af089131294259899c87d7) (ReplayFast.packedGroup 6 0x2040f884850182007a67cc08103e2024c00f4a69956e0bec5344cf18cbe0192672c611212d337672a8e4e982302b4053865f204d1dee049877a815f174460840a9815e02a432f4cd781ae1bca66ac607252d1ebe18f82ee8f1f214c4528417082a51f23c3c7af0f0e1e3a612c46b192d11b67a9846d1b39294600780c501b5260e3028c2492e725cc4c182fd14a1331e80f8d6e99870e541cd84ce8b8f0ca42e34cbba7da148a642d023099d319e20a8c849333266454a4c35890230d248ac91512751ebe74f87af18cd32de04a83fe813b07a404e4cb3812a07c2654c9b506022ada63dd155241e4e02247c48f1e112ace295878894fb0adc1678d5a930f261c63d84111565261e7508ec9080a3ac2122c24514fa12dc25589868b433edc2d04c95a39e4b42648d1e123dd1c1e05680a70e0d31ee74e840b1d2931e637580b294af295c75e4c2b85a230aa639c5f308a931c6769846b1dd931be131857498db3aec75b841719d12c065808e9698d33a248dd8dd08c873fd455f45c78b8e190a5fbcbf71cb52fae02286a897d32fac5f44c57877e31ea629c50920f1313e0ee81eb02c931360ed8fde9897164445c4c398bca043261bc61105e930be178831905dd309630383a6984713a43b54c1d988a0edc6fd4c1b89f240ca608d0d10ae9303e8429328981b01149d34c01859a3a2a5fbc2bb1ba92fbe2f2906a97d70b1c1618de4907b20f46e84be99bb20b347464a6b81b60a9a256ca6b095923661b888d8950b0cdc5424bdd97ba2a5a535c3ab14d52f8e1a38bdb0a4d2f7e562904f15192f7619e89fa97472e8c1d34bdb918209ac9f64bd38772381a5d0c8031bc510368d7935e881310245d0840c979b118c23c8d3c978f16ec0ca4a5599ca334a141ca55155e2aa41418a76978b382c2378d3e978311ac7004bbf81e203bc4ad4bb985ce0c7c0f84bb5856e331a5d8c46319fd2ebe6f884631bdd2eb623a84631da118f6a38863c974f2a9419e8a0897471dac3b84ba1882634321f6c39507da15d2593c1e1164d2e260d881a703e1172e33d85ca970350a426848a3854e4b743794451803e036e06d8450914314e407e477d914611fc3be4869914221a25bfc693285d220633f86710c4121fe43f8881081e10546bf4b7da1b6088a5bad2710ada510a471c0df01b6238c15145c18b820ffa5b9cded282e332a5adcb5b1c05171634786208b8317042e24b7181d604da5b6c4e308ad2d9e6d791bb1c61103667e840d1e012d9615b82cd1b8d2d8e5e68fa0895b12b45624b5ba3763c325acc4430882076c0f4868096af156c8e24b35966a10545e24b5399aa39dc711450b8a1627ea5a8c68f0ca5062e690818b1b492d3628c81c285530c9c5d082a894d712b453589a0969319cc334861e968f47e49f691b2968b111c36cc67b0cea17f436c4053810616d40294b3d83ba06ea59cc6d9088d2cce2b69434964f07640dd408f811a023a3d2c0130f4904d60fa8134918707ac46148f58bf223d231cc04125210fd62f483f48633018418c417f8c7205fa592c4e3083215741ff80150abe116a29fc2290a7d2c760fb8e9a811f00340474087842e021a09ac10b02690bb61a982ec8ea30cec3a84b1984124e82427c403109d2c4e7ff8f589603517475d4843908645c257dce97090235c2575c2cd056e372a1acc4b106b12b9e17992d90d2d2b9600986cf10b5102679f8d1908123c3a531ca15067a2ae22fdc5fb25361e62383d2d90e0d2666180899894bb2a5417d8a5c92ef2bbc5318aa31a0e281a316c62d06020bec4bb497385f60c044b94ab3880e3aba228c0df03e10ae6150845105450ace1598d7b1bca0ae47334a8f9ac21fd253ec989095e2aa2535c4af15c5283e4b084b513e928062588a9481a3034453e411f823e12724d2c339150526564ca8c1d080e30924cac41508123252451c8a3208a1df24c9c5070a122822256c4ad095612dc4ce44ad895a264247dc60728c1183e307853691ef4a7415048f586420a8a479c09907f523c67758cf3082a3b3a477c48108de3b4229fcb8d0a7d23b63b888b891d701149cf48e987b6235c0af47cf83fe1f3a278c3b71885060e0c184f0813b078404e8696865b11646cf417d866205f43fd832c91cb0db4573850314050db6283836c91c70d440f848e1807e1aa246ecad911b714244fd48d989f6283a46bc061022e0ea2256c4ad15812356027804d1c51014e1b2805291a7234c6784837810220dc0f848d3881e3b322f3c5250bce14aa467ce9119ce105474448cd958a42fc5464843858e210a465c611214d224e022939c8c7742346c04333866618ec44948c982de29d2463c67b0cda188a31fc63b0c7e002a462c63b0665172e33985cb0c21230e06d87fa9183190494348bf8be6407a45ec3ef088922eea278fc0917302041d348b5802a0312459c0431f3e0daa441c647110522c6339832105e522be26093fa914b229460d83bd1a1522a61d38c8c914f32a479083bd1ed5229667c8d05076e3062087c1c5021d228e240877c8c5b18b44c4460fa1ce183c2ba47f59ace1fd482f48a1914237ac1d98df491430ee41d68dfe913f0ef41db8ef708d23bea44cca9100da2622100c20111f9224e31f8574911b36ac6c583bd18712226267868f1c992216659846b1975220e325853691034c146c9487f9966))) (q (q (ReplayFast.packedGroup 6 0x3b8a71ac351054138ce5d2930f023d22f600f87fd11790c961a38351064938be0ed8556865b0cb400e4e2d85a221ba1d7c3af18b50c960f883250a6d383670681c29c5336046cd83bd1861388e15d8c5880df01bc1514b59a3662d6270ec05d01890f965c083e499e333c400f4d639ac635e415e8e64943328642848b0a9bd3013c71a4d678026359c58c4dcd9b9a0adc6f448b58f2a1aa445a80fe87b3131c1ec4e1b975a4c32706c0fd01aa07026fdc0290066309a6f7cc910d4937ae05380ad003d379e05380ad04121b3c41648e5a1163f048d1436d86da239227ad0252432159c27a4dd9891a11626e8c1532455358e15b82cf1ac50f961f284d09b9f078c0ed81ba9b874c544f742f78f0203f434b80d705ed27ee97d89fb07720efc63f49fb9e220eec64e49a5934a27ea6e0c35101a1278697a8abe9303263c19b898081a32784068443988720f5a6d2c68916191ff606087fc9ab7279419d8a7293b30cdc4ec4d078e2e490428f4aff951a0cf44f9482f8cd620ba506c6df02bd16de2db830a8c93129c57f4317849e09f413c8d5b062e4a2c12882cd18ed139e5eb8bf907760ee4595432d859a4a8a18bcd5b141a0cb418b824f04fa09bc13c84e7047e09443248309131603ec6d24649861651543248ade89cf09e413e871709ce0c2409f8d5b141a0cb418b8d0715be09f4009826f04f2176c2ee85d50c92370456687e31b1e4b7c8964dc18c1e1272683c26f04f209f4575851e89cf0cb413e826f04f21c5c68380fa86230c442d088ed09ce037247bc52b24062f7a15cc729057210fc47b4d5d9b1e223a6adc27d04f209bc196851f0e2e363c88c4d4d9922057a506ca0d065a09bc13c827d0e2e341e6c7851e97bf054c42d4a0d84a2093c6e183dc82ff05fc15045ed827e07c228fcb6526210cb628f8a0d049e09f41378251065a08fc18283031b7e4b8c97d432d8bda147c506826f04f209f411f8305060636fc56f921101f60cb22f6c2510bda147c506824f060a0c0c8ad92fa8bdb147c506831705f20c14181915b1a0e2b7c2f6878128d517b627c827f0bba14642f68bde9a0f456c07d946a992306b40d181f08a3f0c14506851f0606134a28fc61306a60c5c6e784bd09760484506825105aa093c137827904fa09fc11f92b115d612846a6839b0a3e341c2a5801322321e0406b851d0a26068ca108cfb16660084920830d15be4a8495982230dc61bd47d19011192231f478391ef1c5d147e13e8dcf04f20c5c28f8dc09a9b356c683cf711aba4a8411186e31f4630cc68391ef1a99373e506830506061352506ca0d0bed36fe9588d8b95d63f02506c30507560c5c127827904fa08fc12883031b16093c137827904fa28346d2cdbf1ab928362e682f92232424c4a989bd03fa2c345268a0d157d1e0600287809b170f5c1a984d1256204841c98d5b0e2d35766a68d071866103426cc58709b1356e88c81ad01ae068c07e92ef03e119162c7864499271e2c50045eda84217b2648cf41077a324a5b3cf1108d63d4218bc31704fa09bc1e98aeb04fa09e46c583148bef09449f9431784a208fc127826f04f209f413f8dc30386054c2fb8b67060a186c6c783170416155218bc27d04de09fc13c84cf111e0c5c6ad8da3059a4d6a18bc3150386036418b848d24b24e5c23d8da496cf070c0a98f8703120c2c26a84d305aa0d4c1059103256214e49948d5d01fa00848498b330806368c11186e90d723244959918b255917de13e827f1b86094411f824f04de09e41d58b670c3612fc2fb8d5b9b4635fc16694651ab536966f082bb1cc5363e8968a5919df17e48aa45f78386004c06c8317243240940bd85670abe2ccc2fb81c109ea43040ee8feb1b492d9e1d581c302a63e1c7c8818906160b541a98b670972082c88180dd0a7203f401090930aaa19ac17b8d5d1666100c648cda3044646ec37186e91f461ae46bf8cef190234348c591ef1c392d9e16a83ab0386134495880d715d603f46c7915d000a00841c993a508122d9c6d18d7f044632046488d0c9b9709f46e4c2790e2d371e2468c729b8709e413e8dc1a2321c5a6dfcaeb0c7936d631a947899df0b346774da39b4611ec9e34da58be64092686c47b1b490f4e68683d29b4b11a478c49a5934a2a5a6d1ce0d1be53686791846b1ecd320623d84691901363e7e192649a1b11cc23d8d0c9b1709f46c5827908e63462544cab9066e2a226c5c47308f63b4a6c3cfc11f250c5e719831687a70f4c78e4a0d8bca35ca472c8e50a0214345064d7f9e9e11ac7874d7d8a0e2a926b6c6370e5135ae2348f0a9acf07040bb86ce9ac32964152811102bd2bae57593289abb070c689924091872964461815e95d7483c3cc431595d60c526add1bb1d9d30ee15b8c3a9a9f0b3c6a14d3185464b743944bd397a637b2690c02f19951f8e3f18d19856e37223f1ce6705763792307c6730cf619fc30745bf8b7e1f8a471c8e3054934362348f14865b0cb431e4d0b8806508429284088e2f2e8416682cf1a7502fe83d80be835f06bc0d287169197156c2b285672482232a608d00d1912105c60c482198222082683d0431b4611ac6c44885836e40e22e8c88509024c022d0c1e303de23b2227c04d0b0e16821f8c3f1089e15d2057c5d118de02ba67fc09310811a7e34f865094cb299417d8aaa99f7) (ReplayFast.packedGroup 6 0x1e8c67f4d7b836e498a030c49500c133d602a80c4991f016472943ad87760eb4647489f8b42227c59c4c49983a37fc6244c5d8cd651a252ac41314a9063e0268dae831b317474283bd1cdd062e0c6818f031506366bd8cf5031a3bba31dc3750c7535b63478baf1ada21224d8c5351361109621293648b2b16549ab41239cce3962030c061024537fe1da8dfe9bfb385c1db8dfc9d93181c8d84ebd89a24c2426a45c78cde171c29b42318b0e08c2749c6cf02c117b60d085ec8c2318445344cbb868632ea5d7c66d0cea194218ec31d05ed21fe43f84811d25227675e889d175d388e8dd8e229d8f078c97f93ca9a3f18dc34886509763347c5d84ebd88ea2eba60cc771074d29c61dd83b918912766538833d13b126564ca8c188c97192c34a4c65809a3192685c5251a161e22758c63710913abe9918bf69d1f50a47e34d278756349a734ce8f056239a2756c21b00c6007a754cecf1dd231d44458e2a8fe31fc41524ea795b24d1c54b4ea5a0464eec2664ea393ea4d1c4f14ea18a1207ea307c60f094129c653889e29beb0ec46c64c3b859a30ea695c9fb22fa11f2693c25521164962536c2fb14d91fc696e87fa855f1fc41574d058f0e0b1c95148f389d623ca67bcc3f077e37d2469c8d319ed317e62f8d051a5610446934c5f98be3c9c2098f6c98bf105c20a8f22820345ac0804c5b98b6317a73cd08b04a9316e62d9257076a3a8262fcc5f1d0e384a62fcc1d0576317c1db8e789d4337fc15d8e7a98b70ecc1df8c1d0576316a743c2bb1d0d31063c58a96983b30741df83b318813a6e1df920488bb07145ed88c508b93a6633c865081b707c406d80969d2b098432f4d77a60627ba100c2d7040131f616b8c7d03fa24d215ece63057a35da749c2bd04592a165428aa498fb0b5c1008988818f07440634c19991231f42078c18821f44ac0874e8d8fc6296412e4e3599960b4465c4d7d9afa2ae2100c20504011fee71a87fa81ef068407b4e75a49e255a630cc4705763182671cc5f05763112666cce305763332735c27d11d514fe29f82389b433adc23d8e969a1b0bf452d47eb8656478c3f5462f81e614ea1eac62f07a92ce66868da09073175441c4395872a2ce2723c0951671379654484b3130133562d78624960b3cb464d8e0521b23d6a280c5070a022c1263dd15110790aa67dd8c7a812f025c154482b8d2633521a5c21f10550b761a582dc9b9707dc84d486b896e21aa425c21b10951ec600987b091b3236450a4dc9858e3a226e1c60b205136fe12a91a307b50e5e1cb88bc89eb13d42af90249b1720f49158f7a9a6b20f43a58f7a9a6720f452c8f7a872f0e5c7234c8184963202683c7a3038132ce124871699471ff42224c81849a0f5a2dfc5bf19665082600c303271d2cce9208a59022a1c4a532c24104864a9229dc229171a14ea47bc4a3201d20f641e82c705860b2469a483d907a0b341678d3291d705f432a477380f201d400f460f8cd6183a32ac2790b7918462528a648b7b16f416182c71bc5175e4ef8dc28b7b30046ea45bb840a4b122d0cc81194515f61219022891f010c35444219b163f1a20dc5a9046a09521ccc3d72346095217bc0db054109766f282cd059e34fa0bec011062e15f413f827d02fa0e6410582f708361084282938904ba3e440e0804522f24e7c3d183c1047e01921ccc27d04f21c5c18b848f0842106c1cc827f11d5123e1cc9095062d0e660be827904fa0c5c17b84210caa03ec38b42f7862e09e413e857d20c61c5a175c1ef0d0611120ddc1db0b4105f618b857d04fa09e40be8fab008a1c5a0bec27d04f21c5c0be831704f209f40228dd10a3d05f613e8dc9062e06ec1bd817d04de09f417580d701fe03f41838d8e85d70c5c2be817d002206ec2eb8793084209bc13c827d04fe0bac447825107322d242fe8d0685d705f418480fa837705f418b8e750afa2ccc8318733000e06ec18282a482fb05f46e5429d872a17ac22041bb84fa09e431e417d862e05f41bd85d7002215f41758153062e15f4008817d0bae0dec175814f037609f413f829d0cf619d4128839907b64dc430885fc853b0c5c2be801102fa175c1bd82eb027e052c0dd8e750d2a09e413e827f053a3e1c38981c124a6147a175c30b047e0bda14ec26f04fa03fc06b80d50656190c50c8ee682fb39d434a826f04f209f418b857d2662177c5998e6b02fa18f474682a282fb16f41a88f771d1a05f20ddce750d2a0c5c14e827d04fe108491d93750b7a0bac295920311ee06ec26881dd091e16ea175ce75062e10849ba8b330d2a0a742de923b084209bc13e827f0ee614ac9018523000e06ec42d91ff03ba0c2c80f85bb05d636fa746c35305d216ea73ac27d1cea37226f2cd7b05a2379273ac5dd1cd748e418b4443888a110c2f583a6981f303c3cc4cb5a1b232d260acc1705a23052733c47f08d23652732c689157500ae732802b0062332a732cd3b005a32e272dcd3b08de380272ccf4f08de366227ad21902f613d26b3cc971c023ca486c8f508c23035c07e80ff02960c0c89c82a0873301143e080d9029e052c0a98fab01fe0f6c0e08d6702f60e6490c42f78c220bda72ac60b0235217e7aa84691e99216642c885f1da506ae0d581a10b2d394e01c814f00fd393600392949c970ba419085369c8f1ff42234e3f88d6)) (q (ReplayFast.packedGroup 6 0x42a40bf464589764eaa027c04f234a460a2d8cf3319420edc7b1440f881e3d02285c50b15b115de2bb92d30b6219145ab4b8b83c63e342214991860226425a6c3251fa600fc0da85cb28a121767bb88c1036e14a23f8c1e303b606f23b9c3bd192d1bb618089068beb06d432b427384e60caa29dce890562398a224c35106a631ea192c277064a027c212cb7916760aec5d4432583d619e434181ef0ce2077433f84491eea473c2128dc1064a2f22224d1d9036602c45f8851e872f0f3403f432983d619fc5fc8f9322b60f1424f42a9a372099a14fc6ed23dd09ce1a881d703c605e42474247846a339210fc20926f106ee0088de682870824008807900ea050c5c48822811b0824008885b1e0a1dcc809405184120234028830902c2026e1048011067e51bc81b80ad0cbd023618480f501e601440bc83510412026c05481bb0d0a023419f8f86837706ec0288f8f067e35720ddc20906a205e402880f301ea0984054c0110cb21bba04dc0f501e601440bc8351041200440db80a901363574400832f038a0a9472a8625118e06ec3fe83970cc6312c089821f089106ee0db8d5d01ea082400880931d2a198a049cc4d012633d2054c0f501e601440bc8351041200449dd8f8f0f921edc3fe885d048e405c8aa409b836e03d40798051041200440dd87fd0cc6197c8f181b706a20a946c788c70ace157c2fa809b015106ee00881b706a20aa40dd82a51b1e231c2b3855f0bea02a60b380a88377262c65d40a9838a0a9419485f522d24802028c17906a2004426484c300a202a407980f510821ff40dd81b719760aa422c90a90a461a3c877801f00b64eec3f841bb802202a4079817906a2210407a87fd04120cfc689853b277609cc0dd867525ba296419742738cd209b419841bb867e1fec136888e8153014426184c902f2082419f946f037e32ec22c80a9055242a4291863721de09cc42440a98022082419f903728de02b432f8713098605e40df8051099232ec22c84cb0ffa0a7c05481bb27e2148a0ddc1790d1e146431b901d037502a633686750bd610f43d8920080a308240088051169a198c054946e970311bc6c64b4d80a20cfc8994051899605e41a88209002205440a0815301e603d442087fd169a06d45c0801f0ef6016c131826f00a24e6c60682549703004419f815322aa18fc4224b4d841244e20ddc1bb088103de06a80f688a33194712421f843e46d404d845095cf00b45b149db88062fc22c5c0d70b1644b24d4c66b05d21fea454cd5b067a0cdc4ed400b801621123bac09f04ae0a1239cc1db03d205822e5c14d028231e204ec09d0b960bd232ac03902a24c3a1f4d1cd076e0fa2309c3b7009e2e3a210c7750efe2e521c7c79925610d0e39c838e856746ec6ea4271868a01ec2de9317247e3e220d7c4a327ea3e4a090c781206d01ee32a8eed068a01ec4bd868f0d7d0476518830112dd038e3838f9105e901ee1a98655175e0d14849807b04e213542688fc70242184c811811d051e148428c849917020e4c0d7884f01c50a3e1a286550cad09c677681198d1e2132071c23b050901ee7769463068a424c654807b22b63e4c259936b0842408c89589a912de095c114838b051e4df4855407b81c63f0403d8ae7175e3bb45c580fd2456046411a8241237a09c203dcbaf1dda0d1400180ad044a0acc01c807b04822c9c4cc946d0fb90ace12a823504e30f74454899881c719545d7834501c600140568225050a09c415993290a323494218849885670d0c7e382670ada4092138c225015a2ebc1a28049169a2c9c120932905dd038e32a834522f609c4159879901c62bac22c826120463ab4895427184e23f8c22a8457002a072a138c34508423f1c1388b4d26512b9e5738baf068a3b4c1128d849be341ec8054ae7975e19541a28ae69b0b0afc6f84ae79da636143c0922b09fa2b9a6c2c2c11b093bd68ad8e028cab2ebc18b83450ca93bbe726910e975f39ac1a28657270e3bbc831855d008a4e0c0d181ad17e23bd41428eed00262ebc0f481ef01263e541a180d7069633e432c805b07b6374412a4baf868a195c9c38eef20c6156c9c181a317e23bd41429247175e3bb42228e9903d63bdc09e884111ae0f6a77bceef068a3a64069914e9d33195c6488f8b1d313bbe1a293871ddd3bd69c38bf1068a195c0da8ef3868a1c5a34fc0130d1e169c2d5869e9ddf2fc438b4eed868a093412885bc9dc309341424edf85ae0d7a27ec66b09f92cf60f28b3c9dbb456c9894943892623b23e7c94311fe1f3c4994e1f8c9e387c76c4edba6fe0c2a76cc8450c9d387e319863100152ff68c590eb17292ec65d88bfc9b5b36b415d8e1e9dab407c1e94ebf838a45ac89f441f86d2107a717cebf1c5d3b3653582a7002a33d2765c75f03a241ca761c4f9275135d62548d749c5f12e41c993b91c5e111a75fc3930cda19ec25c8f4a9d3b2b548278a9287ab0f541ee425f8b6a097a742c02f222a43522b9c3010ae5399e9a1849697e7125c837907c96972a7c18089a0967f2fcc5a58b3e9a4b34947b44e599e263c042058f0e88231044a4b445f88be3a7475f84611d85394e8be8e789a4b349495f8f209a4b104c2088d249bff144c8b14acd8a6e0ba43944649959a12c43244cff80fe4a3c97184d317f12e3e0138b8e803f03d4079821d003e) (q (ReplayFast.packedGroup 6 0x31c099429f805a2ff20f7c045007e10c20f5c1e10f5d07960fe86cd22810776021912d01ae03fc9158209226d03a62c3829e802f0d440f2801708420d4c19480e903d61a0c0f7867f27064f9444084190ab61114243925d03ba054432a933483bb0ca40f7868301d2005c9c18419088a4f942ad848724ba10841a9888103d619c40ee867f17f2155c24f864883cb005c224842106a206dc2de401783ba079400b832509be204a192c353084219c433f86210ce207742aa86710cf203a41948325090e00f49ce864f1431121e1a984210892475a192c01716d210845e18449058a2e0a00bc4210892005c5c182c71785005e00b80e9065219c433c88930c9e10841a98881008a11245c6822903ba19fc12a83250aa6054432a8cfe864b10841a988811431005e2108353064a11245c6822903ba07940e0826b04aa03a419493e50ac6157c210835311024e0c022832503d607bc33f8ae509c205445fc864900e61274367801720511126194939b01d110861248420884b009c1df8b6288432de416882bb16be47645d44407a7ca157c8c043cfa20a1f921a9c351065230340744351a3a203a4194939b16f10ca61948351049209445c683ab180613645bc43518652019c1a880e903d619fc1a983c3079616bc24f8bf9189e3e4a1a9c32900ce39ac0748b8d045209541348c0918062e5c1a989db08410d4e5c683ab1f410ca659080e9079e0f341a886710cfe01f4127862106510d46203867101d207742ab83cb079a1314836835324f6077433880e9171a08a41a8835304aa2fc4848910112f603445db44078ce203a40ee855707960f345c68229080e09d412a440786a619c40ee927b0aad07d60fa92b71ce90d8e20c840681d303a46018425049e0d8c2438449162a0b445884363884a11241b1824f09ce09f459644e78892121c212824f162a1b941b180e917ae1b7427381df08f62ca2372c425090e11245978325049e2c3a212cbbb090e221c42b8bd7084a2de40178b8d04461b9434e920b17f205448e8488781d20d4c440897a890f09d41b1444986c609d42128bd701d20d8c6018b8d0b0e09f42249229170d11261de86dd18110d8e1b18449062e2eea224c48705f2112242bc0e923ad121e13c836386c62cec243827716620ac48ee448796f22cbc19282cd166d0d8e074835106c646cc134848710ae2e1c1668bd090af2f5c04f8b3f005e221c16688572375221e5c28b77162a0ef4443448786c609a4127844886c7027c142824b17ae03a433886790ca20d8c5c68215090e10544458b2b162e161c2da8fd091171054017835111162e745e78bfd03120342445c41511162e32243c09f050a19c433c865106a2304c5968bd1173e0ef404180d103122cf474291d917660ac41248b3481d32c6c12880e904421122074cb1b01d209445a791d91a4a09ac5a0848717ae00d411186e70efe0ab45c984151729121e2438b90969f09f46044b1b849a2de2074c0e9049a09445a782c916dd03a613e8bd7049a2cbc6928253163609445b580e904d62e5a074d2430dce1dfc37486b90dc60d8c3f08b9501d22e325b5cb35082a0b145b540e9965a2dac02680e92805349604f8325049a2cba5efc68b25c12b96726914e8f7b08245ef8ae501020f6a3bbc04d09da0efc3de44ed8eee3e820bac17509da50dc7c64d0787964e6a67ccdf51861330e2d98d52968f10645a34c7da032486c0699410851b17941464b75860a23d44304b25a07246c2205cd1b082e100c2058d9b008a3d6c831857f1c0e0b3477481b71f4a0aec73b440b88062fc48f44407964a1ccc002800716e90ff604a87fd07f90fce1f9840b080e088420191eb036a473c8c2440b9e82102c7ad44079e82101c788840317e2381a4d4c24b02c5103e5d280b287e7103c68d4017802e0fca2e1c5c30b190b4e1e082d2811f0c9404745bb8d22330a100c67b135101ee17c807a81bf31f429e8200812f037c04b430f840e16ea16ec30f05b9232e9f18e3288db1054236421d843a33e2057c013015d0fce00683f28ad715ac4654cf58a364e12661c635264d328600982091a0d323e184862498f302dc051816d1b9531962018828986f01147cf4bc9a79e316a1fcc3ff1c8e0fe20f6c5ad03d907d60fa81f703f223f2278ce0709e237e257acd4108d211fc69e479f9f0a15d411a82a48bd708748b591b303050e7e24e849b0b320e921cbc03d072d0e1e03e93f885bf032c3cf82de85d7009c0188c30853b2b5c3468a9482ff0a742ad838702fe0bac2f58441073e164414e83170c4a4f5c42142eb82fe17ac220839f0b220a7412782eb095a4c82175c5eb088216440bf824f05d612b642181510c490bae14e855b0bd6110412782eb231a3f9c2c8817f073616647268af5095a0a742f58441073616442cc92c70ace330c80f901724024bda57ac6930c411cfe552868b15e90bae2ad8387085505fe17585eb088a07a4220839b0b3a0a74219824f02fe167413e85650ab615ac61b86598ace34ca0bfc5650ab615ac61b856702fe09ec699417f870e13343248f3d1c063c3468b8f59005e05fc1f342eb8ab60a742f58441073e111406081e903b6078c2ce82eb0ad6159c2b2873f191e44ec32c8c3702a21b3c06b8d330aae343c5abc66909ad1cfe127884282ff46dc39f406f8a56149c20c81c500de) (ReplayFast.packedGroup 6 0x15943f2801109c203cc07a87b7043e13249c1815302a205042aa94130cd249642798ac707fa109e3c485bf08110ff613b862f04a908ae00884e1011a03cc07a87b721261324263938302a608241fe822b0aaa19ac57b8409036609dc31787071a6508ae270808d098e03cc07a87b7041212f42b387e500220ff42af84e1011a131c9c1815302a2132484982090aaa177c8ed866b24b22b1c7f389870c5e1c1c52e421fa04a13d42b683fc811b087c03e822b02c6094410f82db09c208ac03e8209011a0cfc84c82f7288a0f721eac25107b508ae305808d843e023403e8225072a08ac83643958412004481b882c845719b40468225044e087c03e82db09c2082400880f304ee418c8818249201e31340b28ff30152044c3ae8f8305420f542228c5d04560e543d6408d811a517c21346eb84064e42213c011011a02b4053865f070e087a046c21f0412109c81b808c884f138410f8e6b050a082407a8e51034601f44068733233a156c37586ef084e1dea377c21f09c2082407a8e51034601f4406919d00221ef4377480d901a087c27090931cd60a1488191f911a63bc457b480d843e13848498e6b050a39440d1807d220647e4406885904c23f9c542485981ea087c10480110dde1b3c128808107b1203627080f50e6603cc881855f08b64674270821f212639ac16d8c8f14b22bdc40682cd1c1e118c70a480d901a0b345da480d856e39da375c2db0d65182e0db8e50876b2fc41ee439f91a62bda10fc39f049e0ed428986eb073e138410480110c1622e40f48055018205840da81b70d9e4864406821f10b20b0c52b4859a426386c563825310b125d612987dc917308241cf83b51172220c289860b01ba1bac6cf48b98022000c0068113116a2062441c01101ea04f422440c1841200440f4805501823a4a3ebc01100ee01cc22446eb873e13848834427827e09520ddc209002206ec05380ad0102067c41643ad875a32321cfc39f076b08242a8439f8a26109c08b839f0dd50eb61da83b907590ed63eb83b50766321a3ebcc571df9109e4ba88b909c22c449c188830fae109a441c4e116224e0c4ba820911060592588c97511720824289875d09c24fe480981131a560e0c1c0919106fa156c3f28e9b1e6a0ed465248b9917225d2587c30915bd25d684988bda6f62b7a45cc4e1041222e40d19383117a21044fd48bd89c222e49c1847c91730824289875d09c2404c45c888327f122e61c0919106fa156c3f285b09107044c69547f794ba3ad23ebc209002204fc07980f5034622d43fe87bb81020e8a3aed21921320372375c49f2926370c9fd439f822e004410493f912ea03cc07a81a300ba1ff4441839f0ace40a2305c5130022082408b8ff30f7603cc07a86eb0fae1ff41cf90290ace182c894413980da07f43ae875f0d963e6c09c81d10cfd17662658447861233521cec07d07b50dfe040920883af460c6c640158a361a4400a854f0972075c6da85dd0c9d075e849916501f6146c0914015802a3eac003909322ca146c34881d70bba136c90b870483af03ec09140e581f647c203fc24100fd005658785d90a361a4432786370cae485c81c84db0afe0dfc1bc85790abe156c008827b0a9e52042aa842d03ae07640ed80e5073a00543cc8122873b134c182884481cb0a8c8f84015802a111c45c839d01ca22f200ac7f7001a00541d2870509412c3e849916501f501fe906807e959b484c8cd856502fe48b421d87ae94d7336420a8e38802f005c5ba47bd802e1ef20aac01702a9228600b88a08153005c0544143802e050a2bbc0170aed203600b880c8b97005c2e541ab802e06aa3bdc0170ef5250e00b894294b7005c7664a51802e35b250cc0171599276e00b8c1893ab005c5dc401f802e007a2f6c0170bd926ae00b8bea863b005c18e48e1802e2382247c017091d171e00b85c692eb005c6a642f7802e0bda476c0171c95236600b8d3081b7005c06d4839802e20e22dfc0170b7d0c4600b8310917f005c6f748b9802e371a15cc017057122d600b8c909147005c45a488b802e335a443c01718e5087600b821c9107005c67d4881802e2e8a438c017178d218600b88be90af005c5354841802e312a2e0c0170b8120de00b8b889067005c4764831802e20da409c01711051f9600b88b88f6f005c42047af802e20ca3b8c01710e11d2e00b88608e53005c3db4485802e1212040c01701011c5600b87708e23005c3944705802e1c52380c0170e211bee00b87048de7005c38046eb802e1bea06ec01701b91b9600b86f28dab005c37546b5802e1ad2359c0170d651aa600b86a88d0b005c7d6467d802e1a12337c0170cf9165e00b866e8a73005c2cb4167802e059a29bc0170a71129e00b853683e3005c0f843e387c612d425389aa83930efc0e446d396721df489d85a1077a35ac6bf437186e22362366d2a3114a21445cc88528be7005c96e85f28d07005c451801514a119fe0fe90c48cf300147d8467180723e922b1c017237a0314450455782a627ea2a9c4c90a45139e0fb81f91265127617d8974890f0c04a0f4449802e0824418442183122efa208c2090f490cc600b866b0ce619ec1988cd6880b468c7e0905280370eac00d435388223d0c2028f5c86a342cc0644329808a1d2a192c9d5067a296a063c1f702761b4c36a86cb1f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc086876311523fdc3618785174e4ed424b868f0946167c313408993ca274417d8a07140a013c29e873d13fe243c25283f6809f28145038a0313ca1a2c9bd895b100a202448781e513e604b417c8305107e274438f87230e42042438587470eda013c89282e305c227fc2c48e2f13fa41dc21b93bf0f6616cc1c8822e809f281c501937b12b628144f2812d05f220fc39187470e3e1b2c18289d10212243c0f289f303fe0d244028809052a0bfc07784a9026227fc0358e2f13fa02e49119077086e0754044804e85ff0be44f2937b12b603bc00c412d940e281448781e513e616bc262937b12b62794349812d16fe27fc4e882ff12b603ec0778d7483cb07943ae937b12b6279434583050ecd1d763ae89c48ecf274425a90f68ebb4dec4ad806d13ca1a2c05b93c120fe167c17f8b7f13a107969bd895b13ca128c25d89ff02160c040f2473d94061cf43b28725121e1a2c38c88a9100a202436189c48e7b045c48784c30f9a0e2c501875d13fa1e7439e89f28ebb02e421b8ff10e92167c392874d05f223ec504473d89620d3239ac45920460712360c0490d8203ea352c6a52275015e735828480ab054402a8057117d04be7fd812e8e671ccc1dd83b919591cce79383bf19111cae5388cf68c0f19cc30389da8e27129c3d385c0816700fc0598c948ddf009c9aa435386a6396202fc05b00bd1b6e10687c88d831edc3d780488d6b128c6c346a193f62c4c5ad469d9f3a4ed2165ce2925420b2c9ad42dd8006003400780a92379069e8159487034d05c60b882dc8cdb05c4a1941d582e2075232ac1710d4118ee0b886da8beb05c43b345b98d1e387a2d1c5870e5515ee31b92c08aef221427e4559879a4e0a29cc057227514ce07a84488a630454224440f836617d2203cddb0576397a1f3d397111e2f721cbc3050ff50d8e26180fa86871e5404691bc833f144c0bd8173841606f2059c0b3027e052c36a417182e22d0c0b9834317ea067c5ec847509022fec5b0933302a609dc5de82c716f5067e0b88b43033e05ca1a1c46b08c611bc5ec8bfb16c2010421181b50353172c207419f884601045f88b7b05a22d840da8fa506c505ce5ff8577181605c45a1846908f611cc23f8bf517b22fec5b0827716f605cc591865502a2067c0d48539072d05ce0b990632706157c81284c10f8105ce0138403083a47dc5f641718aee14c4605817117fe11ec5ec834316f615fc23f8b6108e62fec7d985b922f230145f3817316450d0e1a182d116c10d0e2398bfb08f62f6431d8bf506862f9c1e08406868718ec5fa847b17b20d0c2398bfa868714cc7d985a3180a0d0c59141718aee302c31d8bf502e22dec336855917d90d8e15d8baa82e315dc605863b17ea1ad45fd85330d3a15ec5ec8363273616e45f683ab07962f9c1f38c0502e21cf22bdc3730af51a762bb8c0b0c762fd42998b610d3a2f2c7d38bed28920adc5d546b58d6a11d45ec45598576156235ac63b17ea14cc1b18fa717d91a7606c926e8c7711ac5ec866d17da11a45ff863b08c62fea31dc4190c7519b62998fa68c77464ca138bf1180a0df45918b7b07560f048e68be117cd168e06c92688af712045ec457784f209f45e582cd16f51566a248baa89eb12ec34984dc89e700bc8f3413380da19fc3608132872315642f287350d3a0e442d18fef2155138673582630509036e5358e3080bf017c11980da89bf0e9c21d868487f30a8460382a284573f2422a421f899633520d3c8470fad02360d38277011a08ac10f815b1085069e04684e10992424c57b84e1011a08ac0a2942707f2056c0d3821f098e132484987d71b9e09f49b782c926e62b7a1fcc2530457023426484e121262bdc27984df043e082404684c7099208ac60084e12126504c0ca919123b6069c0088fe715be1ed41fc8cb70af61bcc4718eae89e7138426f808d098e132411594131fca476c25e84552126087c10484c9098e3004a0981952322094457b8b010c76297226fc21f09bd08ae10f822b09bf144c3a9827b25910b4e13d82770c7908ae2709093011a132425e84c7034e2b7c92c822b246e0e0a115d25906fa41a20d3c08d098e138410484bd034e1f942ad83811082132484982d302b608ac2a48311043e137c12482d10819137e7148ade85a7023425e84c704560b4c0f484e1043e409c213c24b15990b4e04684c7041212f40d3822b0a92424c28980811102087c04d8712834f087c0f08209011a131c1158549097a424c2898179110201640ae84e100060e0c1698ec7034a069c18b83a184920a12169c7bb07421ad40bc876a8457023426384bd09c2082411582d328ee0e0c1c081e302ee05ec001855d07fe110a115c21f011a12f4104822b037a4b240f180dd0ef908ae046822b00ba12f4104808102f6037410f877c8457023426384bd09c20e8c1d385651716082426f821f811a131c264909309c208240a09383043e068c0cf817b084e2bda10fc4e1011a131c9c180f501e6054c0a884bd0992424c10480110f6e1ff410f8513036e06d43dd84f50aee1b3c00f809522aa08ac2798fe68aef003439483fb07fa15dc305c27904a913d6046821f036a03cc07a80110f6e1ff427084c72706424c26481510a264e041fe84f38aee111692c8ade87fb3f9c57b422b950a20ec563421f8412023425e84c70456) (ReplayFast.packedGroup 6 0x261c16b80f50a4a0894022803f1cd6015c8fc8657174e0e7a1b1c009000e000c2ba879f10690b5e16b82ed06c62bdc13e8045007e0f6407a8ab286c70b5c13e82a9044a0bb4022803f15ee0d8c1ecd0610f110d8e17c8039008a000c16d90c71ca6111216bc26b04fa0cd415482ed05f200e4022803f044a000c1a0834501f607ec16d90c71ca60b5c3668ac685af0b1c5b941fb81ce0d8c0fd82d70a1a284a16bc0e707b20b5c24487230dae284c09d9047014624aa244d08116110f6653b89eb145a31e449a41fb86c6141c0fd90bf13dd07ee330850707b205b473281fa87b324a45108e5d14f10d8e0278aa3206a42fc57742a985f200e4112825505da000c11c92e70ace166c1548a5912f629a407a8363066a0f644098489009e1e8455144898a0e20221ecc97b01ea29a44c9852b10110d8e00182f90a450aa617c8039044a095400182390b36468c97382ed008a00fc002848905520d8c2b28039008a00fc002827d12f6142c1ec85bb102629741ff80e10d99142e445897a891308e42b385650ab6468c24485df06c609ac52c833f118225ec81483ff0a520f64070889f158d122634886370a7d0d8e2b38a591efd0bb617c8039044a000c176836304aa08e428584890d26415a285c0030072089412a83a50471122600182ed05f200e4112836304aa08e4244850b0ace468c2518a590b560cd413585b9111618b49a387928b730cfc4608371160916ae00185238072089412a86590471142e0018039044a095411c85670aca156c01f8005074a177c291852b036e29645ed90e8874b18142e2436385f208941b1827d0b790d8e022803f044a25642d783a50912185430c85ab0b4e0bb417c8039008a089400480050b860d8c2dc850b15921c4c2ca932286c716bc30c8039008a089400184f90a56179c19a834106c62334896917d1d5d170e07a84868a1716ac2d384a305f200e40228009000616e42858e051e1e326c8dd83b11afe45fc796450b8e7e039c0048d7d07d60b5c84287a7211e22a44d743a58912132430a861905da011401f800501f6121c03d915710e217047f342ed89120be401f8225000a000c30482ed048616ac2d78619101e408c9dd88df03b207a4267855520c203ec03d915710e2170414284430b86171a176c60905f2188417c8039044a095411a84890946011401f80030cd21a3c34989c50a1603ec4e88e6b07ae16041d289e50f123f9c8309203035a10ec176805693cb03ec5a59347007e0894004800700060cd45428f8109c21e7a4e8c95915920b1c950450b8072011400180f50986132c295801b1592142c7298b0485af07e4103820305ae03d448849c5808a00fc1128959154926be9a3835d0e462bc44d78a150dae209c823892a935f143450a47939afa2022176d1b305da4f422eac5d50bb61e4a24ec5af07b9122617c822519aa18941218987135e0be401c80450006271407a898b090e2d2c81184890939271607d8ac91a564a2ca268735121d26be31285ab0b4e20044638cd50072011400480030d1e20e477684dd0c9e194407d8d2b09f20cd49bd88cc930f011401f822512b1256e9bd80fa92b30be42de82c704fa2dca24ecd2b16b5121ea0f8487093922c64b2830113dd222e07a8346909b1a4c42641678c1216ac0b342f38ce622c444582f291474bbc451490f858e2fda47dc8fb006a00b467e48fb9a4237b2475c13f029607c20f2c1e523ca30fc0118cc891a70b0c6f048bf8d1e08642534539827a14e245cc24f04a61f520bfc0c3087605fc1d347a58b0a4532006c005001a1e043d244079012101a2f9c04f01f610846bc43a5874a12fc1d440198216006222dc5f308b52216561875115811eae1df87aa818305b48974093812600f4125807d049e362a049c24f273620f401e939b012644840a780c101fd20663bd82848183035c7bd4093807a0e0c058803d1f56157c9ce939b15ca053c0a880731032030404982849033053c5998f7a81830304170403b8076010c0b146a78bca02dc35390b3051500de0b1801319da00dc40c4777877e1dda0eec0d700863e94915926f151607723fdc5910ff51b6636c8ca29103054c3be48598c9a23aa42bc5af023120fe07d81311ae120b613c864d0b792036187836f13d5202617c82c72929201636193b48dcb19ac339867b22aa1b923fdc3c725051ef66d087b5858e368a3d9c335268d1eb62d78b7e806700d46fd4031806600c493c44ab935e12ac4db479d8406399a3bec0d7229d1d9e4ea88568ebb186c34a41a997e206a23a3c2a119de0a9237dc4a706421b920d4c04103521bec0d9873d8a3e37442de41a98df601040d446fb84f61c5a31fc3b71b3518a61e0838506fa0e042ad838300060e9c24693831b2a0b4470045899b4a151a24bc0b50dd5104623984631e9d0e4631f86fa8693013431442df840a0b7a17fccb91b0210546ce42e388563f9c02742e19106104214ad36f19d2391474b80831d09091e008855b0aca091a117d1190c7907960178029006a305a0eac1d5058e30aa0eacc3d0592309a098c0ef01e22562096cf4d08de365a044c0110b71013e027812d269e02241848a06825b243c04482f9009e28141fb89e4811304b4044895b009e279418086c8825b013c9a78089940a013c50388051012243c04486092776279411489c50bca)) (q (ReplayFast.packedGroup 6 0x3a621bfc0f306570d141348747068a3e22054c0a7175e0f72053ceed014e082403e825106fe313480780f301ea02a41268a8b011a16bc2ba912d11c60cfc130832a8aeb3df42cf8bf714d20d541318bf3157d11261f7842a817b03cc07a80110ffa02f4224437f814e16bc7768e6b1f66164c0db81b320ea07a63c48af6814f0dfc0f48277014e054c2de40a781e607a40538575041203d42dc41e98aea03d4079820903d216ac2dcc251015116ae1bf859382a616820f4c59306fe082407a81e9274e1dec77083170b4309342de459386fe3bb42ba80f5274e03cc10488eb0f9219f42c9824d15be01441508f7a86ff09f40d981b71dda15d407a93a701e6082400884310f12094412682531592164c3fe837f0b374c8c69145938f6e1a14420847c8aeb078c0f087d702f20684046820904a2090c12681651d4a31ea2b0c1a10bf63e2219dc7ed12b5030619d80c0874b164c1d2453f860a215a244c6730911148e1618a7c8a171a2c5864035806a1bba123c303048d0cae8aa81790bf20caa283c21b0f3d139e2018d0a89c3165c46144898cd6250a243c68f1db111de2518c488027004c3f544718bb620e2222c72b10cd0f6601f85ca873f052c2f640bb8176269a1b6c499051f013c07d836c8177261405d827111fe268c027833d21061c843b6871b1fee1c8c362868b12d217943b1916f0eaa08a42cf806704aa09d42f940bb851e261417c89a32126013c5ef87230dae39ac05d85bb133d0a3e4c282f913421e2c27c839f051e013a1cfc98513420be4a1e435d97e20d721b6c4211ae10d76421835d024a01148a7922b01a650442438bf686bb0d742de833506da189426584bf098a26844ce87cb13090db68ce884286c7058c8bb862486bb0e149c1884286a3181c30f42db8c7e36320cac24f044209ec2de410d9d6a11dc6b840e3952a0cf44fc401b81ea01ec00d8971060203d400d807b1465006e1128045007203d4071810d003601ec17c82db0dda14f417c80b7032a128c24e925a85b7263c49d84b305af02dc0ca42a98d8640220cad42b276a167c16d87588037089401f8039001203d4071810d00f60be40ca82a905ae0bb418083351302006c4db42ed816e080c34587191cce1c6c2cf82db9fee239c12a42d786021fb44b542a9832a002407a80e306021fb44814195801203d4071807b0fda2ae208ec5e50d7a1b147fb878d051a17c41148768821b01ec55e807b060226ea071c0f5020203d408e9325016e01ec4bd800905f200e4022803f044a17940ca868b0602038c65482a90b3e09541148235021a1bf419a89810b9a05e42c0910d06c50aa665482030bca01ec1548e672856489c19f847106a1038e34585e50416147489c89810e321c6c7fb876304520954811859f01c5065607a811d0bca4c9405b800905f200e4022803f044a06542cf825504520a343818ff70ec21e1416b851d086242442e686870bdd0b5e94493b51951065607a897b264a047400482f9008a00fc0ca820b0a3a44e416b80e3a0ea440c07142d7a0463f1c12187991671038e28e92191672090c9c980e2832b4a24a158ca88037082c28e8d12801300fc11282ed0036167c00480f500f64c9408e810105ae0cfc0bc910d032a0a1412b8b071e6d0b5e55f82a98406399c180898082032aec18089b88013002400d824305f203ec080909703f740f430692408203006c2cf82ed01ce1bfc1aa8101066a07ec131ca6d157507ee05b879d13de2a8c0fb850d0146400409d4101844a002400382f9007e001473590e90ada2042004c01b04860bb417c8039008a00fc0738225000a0c340fd833504fa09ac1a080fb04c61bfc1aa82a914ba002416b873525da040429584c7113a2ec478d940919b90406092810107a6368c2d083c7098e2e3c5cd836d1bd10b5e2b682f917b6231429483ff02d207840709055009e1cfc551836d1639002600d82ed03f6089401f80450072090c13e826b068203ec1318005066a0d541548a5d001229640f68bdb10ba40a43da42a98b3e0eaca0991db14b22f6c29483ff01c2013c27382a884c70be4001902303d640f414d8263075645f4991426f875634aa131c2f9022a408c0038263000a000c36080c504de0b6c56f426f85f21e5c9f78d0b15ed098e17c8165041a14ac76a41fb808a00fc11281fb01f6098c02b826f11e1098e0fd801b04860bb417c8045007e089400482d7212e091c33586730c1a1ec402b826303da2f741ba8351857e234a16bc59f0dfe0d5416b825700ad0b5e16b835103ee27ba1aaca1d14610d4605b82d713de028c55d835120150b5e1aa8f3714d907ee00d824305da0be401f82250012013c07d8a3909ce07ec563805709c216b412b8ce515462bcc37f868b20163fdc38d833d06b907ee02782ed003603ec2738a390b3e07ec154caa31cce2bca0fdc3ab04862e9c0fd866b0d22483453484b112ed07ee8ed8ba70c6e19bc3d8401b85da0be401c8045044a000c12a82a9046a261c0fd82d705b6431c00d8ac685af261c176849883f7261c1768499130e0b5c17c8039044a09541768045007e0024003800301ea0e7c1ec852b105a0a140fd826317b616043cf43d9873e03d44c382d705f200e4112825505da01141ec81fb104a13041ee41fb81ea22a40fd43d9958e49649ad89fb0ac245ac454439f85da) (ReplayFast.packedGroup 6 0x8240df413fa01e313436d411b8ec6444c14540f58d1e148430f8219207103ce00f882081c3023455b80f3003e0c240d384f901ea01440708209011a40dc05880370aa6128c2618eed02320a0a08bc01f207d03d60bd8051003e082404680f5066a2a2428c81be81eb05ec00f820901e606fc28b903f011a2a7c0708a91216e0dd476740f384f603860468ab9068a007c42d820920b2023407081c30a422a7c5d780f31e0a0b0c15b80f51ade39ac08b83030541045e6b2822c81eb05d42fd887f062e148a079cd7908de120415e87991da103860468ab880ff304403f40cb9c060b3477240bf8b5e3032056c01f007e06cc13b80a9a456147a053c41110bd01fe6108c671955018e18b828480bf007c104815f072a02b4593405da26a425a00fc01101e603d400f813f00be22d43fe81a3230a01740a7830302a60c24053808d041205f41d0821d00c6148428b9185074248cc124869508b6126c21583db27ca19242af8e8c80c7017c0d180f5041203cc00f813f00ba461404680a70612054c0a788b500221ff40be83a1043a13e417c824907b64e0c1d6884f0d42324c562405f803e05f402f805d003e04fc0a781530612029c104806303760f6c85b83ad0cae2b7a031cd131f0e07041d08e9902f647e40bb82670aba418c0708af680bf017400f82091cd644e4058842d23660e8202ec01f041200440db81b303420e7c02e80810d9e025402f8e6b0859017e04680a7003e0c240a9814f036e06cc008839f0342082402e80810d9e025402f833524720d1457b941508e62c2c85f8abe80bf10a420489fb07ba2b1a02ec01f068a0c2402e814f0606054c05383db067e44b462d8ade80bb092400f405783f60bd200fc0a700ae323c02b84c309960544053805f00a203cc07a808d0412017403f801f2736018c9cb82c326b9018e0a884a3011a4d6c753401f82a2029c7bd8255003e018a03fc4a300220cd40d087010ffa1eec753827510da0b1c278405d84fa029c02b805f04f2015c2658151014e182c08b827f1126128c028808d1a0a01749cb8a9718362b62031c151014e0954317828480bf00442e285d50aed017607a82091ef6328468993d2803f082402f801e80af017416e807f00ae02341048adf157e2c2c9a88b03094a1b2202ec057011a2c2c00880f301ea018c02e82330a621ff403f8f8f094608a402b8da515f2254c0548a4c817b081c1028938815302fc8af406380ae2afc17d8a6e80bb0b7403f8057014e02341048189024a0954031826904ea02a46c7805d06aa184437f8a6904c602dca1585e5040a36949da8bef0eb21d7c7fb8f9b20161d8c06580c90106013401180710d561abc052c6f51f461adc12f91ef014a05c473b405d80fe029c12a826904ea0174054c0f3207a1b9484b405d80fe029c12a827700ba09a413a8d8f19ce0adc66d405d814e01fc12a860b031201745f8826904ea100c6c780a9017a390c15b8e3c817b3a2c15b8c5500462ff2054ce61056e3a4202ec209014e015c03f82dd00ba018c1eb832a80bb0b7403f805704120174031d35115bd017602e80a901ea082408a859d0022018c3d186b280bb017419582dd00fe015c05380f5011a095430582770d2a02f40a0811b04d2004432f81e1210e0ed208dc1150226050413b80f50412004446b93070e2a138413482750dbe004c6118f90817b03cc07a8209031205941e080bd03c6087414a40bda6de1c0445a866308622a14754405d865601fc19881410236091c05480bd207a425c1d4860d00ba2cca054c0f301ea004403180a920a5046e8d1808d14d21bfc102832b06620f040a084a3071601fc02b80a704aa182c05e827704c616243ac8741086e046c218878915c1046e07980f50412068c0db821d02350cc603f80a701ea08240088a8b02ca0cc48d1825504ee2fc413482750dbe10647c8433180fe0cac05383dc86570b7403f808d099a192454587f685bb01fc053808d07560b7408b825527360cac26689fa86570eac16e807f014e045c12a902304d209d408dcd8f1f11045e845811702350b761d5807f014e023416e832b27ca157c19884cd1516296462d433187560cac9f2855d0ab64e0c07a939d00fe029c16e8255041218bc19886b3034205dc0bc90e88663045c079801104663a3c367913d0a2e448a195c07f014e496216ec3ab014e4e6c92c411b81e603d400880631ef202a63fe853280ff054403e808d00ae01cc00886cf110614e4104877b01e603d43fe811b0f46090403f80a9207a0cfc198411b80ce2b7c08d8eb509622c2a08dc6ff14d20d542588569157d015e07980f5011a0824008805700ce054403e80730a721b3c441877b012a02d43fe90ef253202a416e811b0c923ad437f8a6906aa15a410280cb1f361d7c2a084fb1561046e08d849f2052159c92e42dd8a7219ac339867b0ee21c1424d86491d6a15dc52e889312e902a6039824100fa01fc81e860d14b5015e0548057014e182c2bb909680af02a47c7823b00ad02a605380f301520b741bf832b04a90dfe04684cd23460dfc0d181a1105e1584565437fa346050410480110f6e1ca435986cf0ab615942b380950c1e4a6481442dd8152029c0468209201e0b747f986491d6a29741bf8e531e550dfe9cd89fa8153029c054837f04aa015e31781411cd60d1402b801f00b6))) (q (q (ReplayFast.packedGroup 6 0x327216dc3ab0d5a02a416d8c30846b159c11a8a5880b30f24253849300b109fe13f871882970d8c0a5814d0a663034312453386c605340a58cd486c70c241b14531877e41fa1b1c363207e0d8c08b80450d520d8c265807d18990d8e9cd8171072a0c241b184cb08ed0d8e1848362820f0c2429885af020d14c608384cb0c4911de9cd8842820f4e6c1b980a9108504161b980a880030414083800088d32f345e2442991de35e2205c40b185a11e46414413890238a2205c475186910161688d9c87e72f4c70143f186e608b48dd8e070f4a37e21c0c46b1e510ace172936f05650da60988d7886b70d1c0688d78869313ec3c5924885bb0d0475842a781f613ec6b8428195aa12cc74e421b9c32333c20a8df2842f26dc9a3898e83bb156c1c041c79c32334c2098df6835f18248b4410f87e6071a07fcc1d08ee384a07cc06d06b5004e0228013003e48ac7c44013804e01147d2879501a209a4009409385ca00b40548027008a024c5d78fa51f11024e1248045175e03fc06b8b64804f39ac087809318ea0eac12882491bc6009c77480f916f9043e0d78269021d06be1d58e491dd6024c63a810f0afe09dc0d78cf30312008c5fe840320c506be10b809318ea09dc67980230106024c63a804508223b8c11d83691c5603ec07f8125019e0d22087cde3058e3a2a07cc587047e38aa07bc2491f1102a601682e5008a02a49cd873c817f1edc5d240a9817e03dc0228c0d27363eac2af80a9012631d47158ee905ba03a416a8a590a3d02a6022939b01f20c2405440f9a73601141c180cb02fa03e4087865681f306bc915915b25c64e2432180f92836232a0d7c01f13c1043e0228fab0abe0e0c27e80150a2a456c953864881ef08fc05fd39b0b7900b6016823f054d029e016824105ca00b40538eb50a620a040ee8532814f08fc12080a7017e03dc2518f931af603ea07bc4a3008a03dc9f291a90726043c9878404821f4f94251821b23521674831938907e206bc8d140f78afe011407e80d702e102fe022801f1f4a043a053c4a3017e1892016c2e5085200b420884631c6d00b613a8411005a118c700402d805a109420882750946029c1278463192d029e20881710816029a016c27501ee381c016817d08d1102e02286a2805b03dc7af82751c0e09ac13d8e571a3616d4016840b23e911a61638eb888530b941538249082210a429c81df0a9e38042348e048a9f10442a782bb1cfd153e23482bb1d0514e64058429882222047a6839520c211a47aa4395808a10a2153c2e5008a06cc087c27502e103de12880f7003e10447d98045017e45dc9d38fa501fe0e54626948b207a14dc29c8eb508c63aca07bc251054e41840228fb3049a03dc05f83951f26043c0b840f781ee14642a7926327be162c5ab42a784a23ecc75a824d0a61086610c8c6f054d0b961728e4f04d615d22b2c5711bda09442bc42e585ca3c4c2b2827d1d9d15961728f1302fa1592172c5711bda0b941668ece85cb0b942b88ded04f633f447d90068aeb3b3c2b882cd1bd90b9618685711bda15d46c085771cde15ec89682d505ca38c41278c7f239a1b8c7d191ef04a23c422bdc5711bda15e61638e968aef15c415d8dec8aeb15c41688dec8ae309d476782490acb0b0c74b4561a0ee1d1480445518a9e154433592d68abb3d442378d9a8aa72e047944539841a1844299c2b11d0114c61638e028a5f053c1258039003e3e940b84523927e028c4fc4409a8d6102423c8d80859f0b3c1668c26889311244ab82fb12a9112618082fd139d02ae05584488a33153c2a8866b26310f8e8cb918b1aa5099e05b84e50dd6099c38d42df8bca02dc16f435986b20f8a27dc0ef25c91386413881c806300c469b44df95ae2a54540904b13f112ae0078795198d129607d814d0a6d127e2408cf8893716bc226448b899e3ad2239c521003e114e05887c486b708142298ecb10d507e607d89631ae103060b6830103f20cf408482930ae20d6c32d865d11a2030222dc01f204d10d647681c486371694255831b0ff110a600f8fa488231f0400f8c3687ab093c1ea440988ea51aa1dace03188634ec70387771b5d016602c89da875f378c767946726b646ea1cfc4a91b2d0e562bc83c32715075617c81d5058e0b2469c83b11a6d0dfe170817d00220dfc005834516a1002e319863100150dfe41682e186fe0924170437f9de60dfc1288089036e0cc21bfcef30aee1714347857b060a44b41a2851e86631a3c34f86be85c31a3c1a28eed0d7d01e600f8b1880eb01d403c82e08657007c457431789764f8217ac20d097a45b2176cd3b1b1a366c3098c3085bb31d477483bf1dc90b1604084de857b466c80787e4856f0adc1d78c62856f0ec41de8e7a852b007c3bc4037803e082481b80368517007c3324283803e14ba13fc72305da1b1488e42679fee1dd414542478c0617f202ac05527ad08b63ee9259048e056c0a892b926e6092c1164247a4b2093c95c824b048e1a6a12fc5e30d1210d2123d25907560afc162885503564dca116c2c50d3508767d2801f245508662b6829b04cd081e00f93f883f7143c2a741e1975a31c20d5ce4d227606ac2e941c18b1e122a0ddc4c108b106ce06b914f003e03fa0d3c20b0fd1068625e8d0e82ef09442be4175841612ec9bb417197ee243c93f415f803e) (ReplayFast.packedGroup 6 0x4e6347851b0b3a193a075c00b066a073429e83ab00160cd425b934701d60dfc34789ed096e04949da868902720edc680844881d704ec063c323026e128c06382f921e202dc51640c786461a3c09b80eb00da04941bf8035094639ac0058335011213e407d80c71ae2028c1588a9f09b60d04557870f14ed0c8e09b813b1312130c554837f006a39ac005868f068229dc3a88aaf09b62a7c012c375004904ee09b837f006a128c73585090a821d6c36892db05ba002c19a868f01e2451c09d8a750146136c539413786fe00d4735800b0d1e0d0409b832313c6242c4eb89ed0d120edc04484f9066201b44ab84c3020e279c87f89e909b6176c027433193da242c10889c0864704dc25187b3001504de1bf803500160cd44fa89eb122204dc1bf800b066a0c8c384871b21022842191c37f06460be417d89d31d4a090c08c432386fe130c505800b0682277497489d30c120c1c75282430b8904de251896100da0c041ab871f0d9613ec09b400b80160924182817d14a218f41988323001609240be83090f02212431b863321d10cc6005817d060a13f434f91b114a20924117400b8d1e0cc400588590ca500ce345803287d747d45ca8cc283b71b0c2a2405d822a01720a1c1db114501d60a1807487cf226449a43d9860a1eb21d0c17d07410e7628083ea83bb19a40ee4387803e0e1a1c2c0ad1ee9066e0be819a80230d1400840b3815a02ca191ce6b081d026e00f809a863b007c1ec4319803e216a179ce6b1fc50b2e1d586d2858b39ac7e6413383fa04ca149c0d70fcd08be1178f7a84e70cd41f34143829e050a0eec67505e5072616284848387010c13941678b4e059a0d2c209003e42649fd80790a2e03740d281071b3d06960d2815500f2148456f41a584a20c2403c8521011a1a5410480790a2e007c84c93fb01ba14841038b2702260454088839d07ba0de420c837b0afa0c742c9831911d24c1c25383230ed50556128824902aa0eac104801f034a070c127901327f607240ee87e48387093c4fd41a58412007c058946f034a070c00f8d688387082400f80b128de06940aa801f0fea0efc1278c28834b093c0aa8209003e426418182f682ab0554128815b003e11cc12481a5068a0b2a0ded42305ca0ef47f041a58c5206e20aac15b034a094414980b1003e08240aa81bd03860c0c976824923e10a4e1d58629070a06e627882d105b50696128824902b6007c0d24155861209440aa41a59c520b449504155811a1a540ad81470412007c092830302aa0694124883728de47c438888d9087e0bb416884f0834b007c0aa8dcf0606082482c82f71ac505560ad83ab037218e4128815505264d6a0aac01f05f20c2412d8497034a0554379805e892f02d46e78847013e13e43c5914512710a4e19a82f9011a082400f80e11512014482c850b013e253c24b8209003e026c33141cf8526073a2f1c01f02c5177e3d589948bb70dd4172446ba05212342b240258146009485b82e486df0b945b3846b0ee50c3e34e94a8806b0dbc18780351019175622c840c8acb094c1d8449f811a19c40b0405980b208b2232c46527690ec624f856487030e041d88c2485fb199c18082fd1249174e27d9249268e0b0436445cb89da0b922e3c24f0496039c42145c38496210a2dcc27b005116ae28f8b1f0e2d12467f391bf0f1102fe2718b55243215b4248922d24e232dc45a80be86d32f74140426781e235e201ac203122100ce2f28266806300cc01a8030802300441b4421980220862005c011001503d600880f48b4b0044678459d802222fa0b3c01102cd0e4600883908b27004436c458f802237aa079c01101e5162e0088b4483db00440f641818022060204ec0110139060e00881828b13004440a4471802211c22bec01114190fb600883ec86670044199457b8022339208fc011023d15e6008882289df0044277457780221ee22bac0110f4514e600886968a6b3afc1b8448b86b2122a299c02b1ef50ede1828309139e44444ab428b81b200e4145917a8087010c10e436981e609c215bc2b71ce639b41db8c5885230a44996428181f60da20fccadd152614cc8498535132e0a0418081f88a6b2b6c9bd853395b614cc549428195b614e417c853515aa14241408adb0612265a29aca9305f215d44fb817d0a6a2b442dd8adc8aeb424c56e42e1a1260b8426a45718ef6434c340874a8ac7222426a448189020bfa2a7c57f27c9114e290845289db11ac2408d948393072479541b387722c4a014c1b319d2093c27681b319d200a42a744ed8366094467441b380520b1c665417f82fe484a014c24d1a3606cc0128373049608ec60f92ad19b200a402684ed23a506ce0d9824f036633a4163824b199506ce0d98ccb0ac60b1c6744563836609442a7c025183e00a41b992ad1a36332c11f8b6319b106ce1248125183e33a40948cb919d2010c158922b19c100960098d17004a11e465c4025805a33cc01282c319d100960168cf304920b3466540138366332c1248cfd0366332c0128093015200b40094025997233f401281b31996092c60f8d0727360f0468482491a361e4467441b3844233f44318e35005701140d9402581ce00ac012824b183d14ce299853993ee0dfc56e453395aa0cf43d0427f840602dc13f44938f02158a1d9c0a3116107260e48c8b0766)) (q (ReplayFast.packedGroup 6 0x4e0c18e809929021a4473581e8813304242a4834326f6028486380a9023a02fc04c851109d2276c1c08ade81330c74014937b011a02642918ac6813308340a085bf063a00a40548343270602848638099037a3f8420a917d1e610266046852906860284863811b024e0e9c18980d50132061a08ec31d01520d0c9bd80a1218e110c0f1811d0a2204cc0938ac682674e0c7358fe6824f028486392192706083408d884106dd04767358d1d15ed04261a1831d26f602848638e6b074602a40848d1d0236144457b411b81524dec05090c724320e045634109811a23cc0a187b68143092c1068151029e04f424f817080d70af42c885990c4d01a6551800100d201ac54640918b4e1814313406980024dec515893300d22a6c05d84af021602dc077813280d30004499806901222a345518297004a0c1405d873f14562a84811882b016e094c11e811d0cfd0246551800100d702440009093154901a6000806902ea2a8a034caa3009e24cc51580b714a600040488a8d26f602ec08480ed096a04ca000ca2b153e028405d893310fa21e455084b30bca02dc1a782051b8a11945f7942b061e1d643b2806900d63fdc80587630b6a020c0008087023614b2000c66d0caa47bc00086f0823702dc0b6816b023502860508a9f024e2a8451585e5126602dc092820510f221f46e2846517de50ac18787591fee402c3b18587009a04d41de8aa305ca0c241ae41358b6a008c03886e10d55049e2518127151a2a8c81f814b0939049e2588a9e81432a8454f893300ce01f45468a2b05be02dc127846515460ee41ae82e481234ea426285af0c4a16bc24d937b01f6492409384c50d260be4050852906b6187c2ff893b13e2263c55680a3026a12a42258cbd1b3e024485440a18b5e126c9bd80fb2492049c2628e6b0d26002c1448511169209ec27b84551b3e2fc423482bb01420d0450c40a184b239dc0504127a6f6013c07884c501f602ec093839f1535049e07d804f01e2131409d81271b2d04ee2629376824f38bc5508933153202e405d8e6b027603c40fb84c503b21914a2b8b5d071610dc83287430e92049c368863b07b24b6c0b781c514e62f6c54e413b8a062a742dd8aa4826f135c1974075803e0a0c3f8807500f103ae00f820902ba044c088858e818f1a3c94640a199620aec657402587561a3c06380eb027606cc012910723220e0c1be8ec909ee000c003835910c20d442d84025814203ac0d980bb0016009413d80c702fa04da0d9c37f01d603ec063802502fa1a3c26d81b304a21a3c76484f7110e367a0d9c3ab06fe03ac07d813b018e4e6c0d98ec906b21ffa0d9c251004904de0d9813705ca0eec58941b3814203ac05d800b004a09ec063817d05ca06cca11413b81d6031c01283ab06fe03ec09d8015273646441c191b10006001c4c18201151d04ee1bf813981f6102209bc2531fc103ae1848024818f0094184802502fa02841bf800b018e16ec0e680fb0976128c19a80bb04f603ac9248957014632e2075c0bb03ea0be41ab871f0e9e03ac4ae895f0fa20c144aa40eb8a1a1382063c0a10756002c09b80c701d602ea063c3ab01420c8c01282f900160cd42518727026e05f434784db1361009601280c7099239ac09c8487020e13e434786210c06046405083ab064604dc261837f01e204ec17d8d71095605444c18786827713241d5813700160cd425180a1064603c48248a670d162c740b68341149d04e605083ab018e00942648323026e0dfc01a8e6b0986002c19a868f020e04e4323813b05f618542cf84c30946412415382b104a60752158c4c309920eac84590971436399c53341d5849a0752153c3ab02a21e544ed87c28277002c06383ab004a130c2648e6b026e03c408381390c8e0dfc3478d7102a21e544ed8d228273002c347864f1b6a09d43de4025818e028409c80252326176c05d40eb814616e2012c0c7014204e405d80eb09760eac1bf800b0d1e04643108603027619342888455004a3acc1be827b26dd00961d58025089104ee34786210c0a1f5423890388273002c0e680eb818e02841d5800b066a04dc19191fd0ac6167c07584f91026178409c9071136504e605083ab064642f400540eb9cd60222063c0c702721a3c31186030c4a39ac40088c709ba0eac1bf80fb01d60eac1bf80fb2322102209cc0670d1e13741bf81070271031e34780c7020e189426e837f04a604e60b1879504dd031e34786230c0618947358801118e13741d5837f01f6031c075c4db027211541ac812c818f03ec1d58253027502861d5837f00da031c07580a10c4a094c09280fb0277464420540a1801601b409d8e6b04f600a413a826b049e02840518c4318a21e0c64f40eb818e03ac036812506fe514c153824f096a3262153c68f1002231c358862d054d04ee06380eb00da0eac1bf812500160cd409d9453142227ac345830120fe0744507857282770dfc02780eb00da04ec50889eb0d160c0483f80b7138d04ee1d5800b04f639ac036813b089a094c8c88fe0818f0ac40634331821604ca063c4a301d601b41d5837f256e002c19a8137018e0c049b38b708563002c25d813b039b146c00a90748277002c13a827b04fa01b41d5837f0d1e16ec09d9205070504ee09280fb00da0b9409d82ff05a22dca09dc04f01da13b461888b9110d) (ReplayFast.packedGroup 6 0x1648498d0f0271016684980bd01f6016417284ed00b2424c05e80fb014639ac2dd932905a612041724059a12602f407d8e6b17e216ec02c932923e1016684980bd01f601645f891930c52028c7358e5b0aba154c6b380bf08de30c205fc36503aa101205ec6912902144483680b30342049402c80bd17e20df4314822b1c023ca464b8613017e157205ec69120da424c73580a3034252040598511017a0b948e7845709d902f63c48fe70a9602e424880dd0ada32da05cc5d108da0b92051c0a30a9608340f99093009e39ac05c93a9062e4ec40d985bb0f9e18dc012888514fd02e6051820d212603ec02784210a9639ac05c85bb15d102e62818d988147016434890930aaa144406480a326f6068483680b3017246443fd83b1158d02e605c80bc81930324051c11b098a424c34885550226144427c84a31cd60db417c80bb2126013c03480a31a3e0cd4949868b15e5046e84980fb0d221554089851109f2047408d84d30c3a0a3c0a2899100d105168c88d151b2a0c442b2411ba32212ec08d91db08d6172a08ed09301f61a442aa81130a2213e402c811b1c5218a416d411b809e2b0c0b7811c81730df405c40c98d221554288805921264dec0d0906d01660574064837d232202e6314822b20d202e2064c251017b2b1c20982e481730764561856f15810166348909304a601649bd820d03425204687906d220e109c0a2822d017a02e456340bd8daa4ce205cc69100b241b48838d0f0496056c7358b73058e4dba02cc059005e424c07d80b9078a0f540ca40b980b200bc84980fb0bee065202cc253212646843528059220e093c312802915f6050c24c4059a1261a4473580b90a22509c352824b049e2bec02c8113058e34ea02cd42724ea1a948d082531fce0bfc1fd83ff288e04c42f480588173093c3488e4d21261a941258e6b0cae40e490b86fb055d028e05d804f01da01a44548af3128a2a1c08d407981462adc05e89391576064c28a819913de430c94c8aa707be02e412f907709461d2436380c90f36027c03380792511066655d80a3156e1a240cc8169030a4c540d4c0f11d4106660c98abb01462adc49c82d921120f7c55385090ac1064e0518ab712722aec00082f313de1efc51840a3835224e40c98aa3033227bc55f851101464c5428680f1039e03ec81880b2839f32fc13d8d788333424c55f4193957e2aec88d8aa71272143c0d48a7b212627bc0b685dd03320cd40e783df20ee1d0c36880f11272424c4f781f7002a064c04f8430839f17740cc80150a1e10ba0d4cabf0c821a4428883410ca506561258183032a11e469d4195849600bc7018183858e036e033802f021a015475a846106e6092c73583ab05163b0422f8dd700fa0a2c033805501f606d436e8cea81630b446c4402f9cd602c41e483cd07a20eac12582e5005200bc12083f128462dcc5b180da816309dc0ca80b082f7007c43a4161816209520afc34b1ef502c605885c71a7502c6058847b178211d4702838d1c0502c601685bd029e16aa020c4e3237e2db42b68bd4807b09dc0af8411008206a420e837301520de41e0802d004e024c7d9803d084602c40b0888116c9058607d8b05098e0dc412a8183046e13ba0afc1a90846057c69d847f1c09057e8ca840503521074201815f0b6647d4175824f0b85057e1688d908227146c5df40eb819a2b6407588bd133503ae0758301152d03ae54b81f9146e17944a0874d0e363fdc3b1914903fa22b445583611ae6161c2da9116819b2a5c066899b0602033454b82b50d91033629e821515be044c2618acf128207e41028051150643fc569817b094637143b287250a7a2a5c7538fd7066a0be40af831901d613e404f80670199044e4a081f9040e019c0898211146d044e29e88dd039e13e41038adf1cd608240b0828301620d8c08881130aee0d4c56441cf840e019c11e8a5f15be07e4344894105f2236c54b80511fae41fc5419397039d081e13784f90512236c00f820704f6521a144c26f09f214f403c88dc84df09bc17c8c4084df178c0fc86891282081445688ab152e42fc4d281db146d08f656f853d022a0c1c0b08215952e23745ee90be83ff07fc1af871f0d961f7c83f401981de0c0425480188427067c13d875282c3082400f8160831f0b9410991bb031e310a109c2e5237620a462141d981e2013a0eac2130b0a47341f485cf0dc5073639684f2839314e417741bd84d634ba0d9c33500162e9a0c8c16d1191026604c8162830f37f46234175987631d2086c10d00a905ae1c78fc082cb1a3429886c882870ecc992413b86023ad209ac2c91af104ce01a85e301bd049e04a8e1c80ab31ac1259171005a16f201ec3cd007a01542ac81510d4a02c49cf4047824e389c2c382150afe011c5f8838908063aac1b385b31fa1049e74585cd18da008c75b819117fa09a472240bfa326172a059c0a10132049c099813501664e0c0a9817d04a202fa09ac1330132054c050820d26f639449c1847d13f61644a09922d039104ce04c81531a1e04cc3498ade826702640a99454824f049c57b809902a6343a093c30901310476034804f03f224f457f811b8d162c72087c0090439042615682b6817f177c08740998142431c106808d26f602640b2813f1cd6343c089938304de29745ee8ac726de09ec7454099a6f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe04280fb00fe013c0598ac50a122bfc77340b380364f640594085803e46f400d8085003e01fc267848d1cd6016c056878905c2042c12882cb01d5042e73593ff017636841808000810b0eac02d8e6b27fe007c0c4801b0f0202b43c4810b0726123409782e500523a140428f3f08ce3cea085c01f00fe128c07380f789a20dfc05fc0bb00021cfc1808edf079e1c8c0858761069a2b8a03fc05b00360034735807f098e03ec9ff80ad002a07a203fce6b00b601fc06a8431017d035613b9119007d01fe735805b00fe02b43c4407f80b6005473593ff0036003457b405b80360f04082401d80523ae40238eba8037006c00e827501ed0076021801b803a03ec06a80bd003a035400d823f04a20cfc0c4815d04fa4184135827b00b601fc3cc912d060a45748e0407f83ca06ac630807f1c4611ec61f41ab8356317c0e084d905762d4a0e0c21b014629546fb41ab835607041bb87310d76075466285a319a107563f0847b1b7907066db8df717fa33220d5d1bb04460aec720918719bd006e00d802b02e1006e06a801d20c2368406a801d20c2006c8bd87bc834f0b5c654415d805e06aa06ac0d50b7904de77087470dca1c1a087c003000a086411c40d5821e08fc00e80d5002a002c17983e5061503560be810f015a0a1400e8137008a00ac208914f0f0246f406980d51f0e383418a85eb04160e74a50842d06f217242c5840081ab00748a780d5005601140d68b4709262d64a078440826f0944127832d07ae03aa088cb7d1bc5043e00e80fa80b74a8c429832d0f1e2294135829f10a10076087811100b6007c00e87950cf2131c735814102a6320401f817100ae201c3db80c5058a0d042de410f80b600740a883d7003a0eac02d824d063a054c0b8810f03a904661a0851528e504460a8801d00b6090c1eb405b82a600ac02d823b1ef602f61b9802c80b700ac0a9801d0796054412a82751f1100760a88153003a153c9f28fb30056052c088855b1ef609540f1814102a6007c02d8fc703ba135c00a84cc803b02f4121801d017a054c00f8795047605742648e6b0b0204dc0d383a5023208e20d3c03f11ba069a01fc27b007e08747bd41a79cd619e41a381a7050a31ec06b8235043104de0a980bd047605742648e6b003a160442284c3003e1e5433c82dd11ba069c06b821d1eea201c09b87b6834f3dec5f18406826f001c0f192ef026e116428382c507ea139c564415d817a08ec00e801f094605740d380150682137a0d3c01d15bd057600e815d031b005456f415d803e054c7bd80d71eea19e400e80bd1cd616041428adf09fa2b2c11a8219038900760a98151017a090c00e80431a0902f60a88153031a057400e824d1d5d00763c382b7017a09d4155801c82bb05440a9815d031a054c0a8824d0b3506360c681a702a6050402b823723b6296484b866b0ce6070411e83410ca108f60c68adf046f069c12681530282015c06b801f09924eec1c88e6b1eea296416e880725ba2f7446e87b7087a0b147f388cc834f010c8a5405780ae44b20c6c15102a6063412a8153207a05441348275034e31ac63a8a5d001609ca0d3c01f02a609d41348125034e132400588dd04e639a446a853b18ca14aa0d3c01f02a609d4134827904ee40f40928a5d034e41044ec88d5119e20a474441a782a640f452e827504d209e413b812504e614ec46a88cf10510636126815302e102f605e878682bb010c12a4111803e05344d5400d899212ec00684c50d260d0c06ed17d13061882006c111098a057430b817d05f2128c349801501ce03742a580fb0676440c9c1800d017601a439f83cf060a29820aec0ad01f504460ef80dd834e03ea059c1fd04be16840fe825f26b64d74059804305560632059d35d057e4a82054c0a9041a02340fe83ab049a0374059827704f208b4215843b091d037612490c7049a0834046801503fa3004817815d02224d6c068824904d211741618d6e815308340fe83ab0152093412480dd13521f4c817883110de1e1c160801c81bb02a4126808d002a07f49ad80dd01a102a60fe8237015208f412fc2510aad08f68638d2707564ff41668ca6815308dc0fe823d04a2431c41d83ab01664ff488d92191c7e02a211ec3ab003a31dc0a984bd1cf108de046801513c22e820fec3ab03fa4e6c38b4215849a20f2103cc75077e3ba20fec373075602a20fbc2cd1a9d07ce28e843083b300b442141d59cd60aca0c8c00b066a1a3c26d8341032206a20e7cabd146606ce05b8464834337c49da41999226206c40b8805142d016663580591d6905be9cd816e83273ba41de939b1d1105be125935a828b1ccc4534139a7364d6a096cc291ad20efc3fa4127841615e202dc05b0471047621d812681cb10341668428811735640458d92818f04b4481890511fa031c85f80e5120d031e0638901023a23e427f8903025b005448340c7920e005448180c70176047447c88fd120a039433040c79cd618d40638904823b24141bf890682373b0c413407584f601d2089c8b711be09540218b26821313f490640e5866a002a06ec2690385032624880b8801b3f9c00685c0817f02cc07d40bd82124a8a051c21b082e4a1202cc3bb1d3d005602c80150a3641d467a805980b2028c8498d0f01f64fac05e8bf12652039205ec12d01f6118c23c8d948147) (ReplayFast.packedGroup 6 0x2dc2f293b5061e50ac232875900463fdc3b18587009a406a028c0b700be03cc251830f0342027c12b83a0802302dc5d78011068a092402f84a3061e068404f825700c500960008e6b004a0be41248051068a00ca028c001004a0be48a482570412007c046805102f20cfca3781bf241e079a028c0010bca1a2c01282f909ca1c6c7fb87630e461d848a48249040602dc7358033004a0234128824900fa082400f8c01031239ac1d5827b00a24bb417b817b213213e42518543161501467b88259185235a40268b9b00e24ebc35586af01060292012c07d0412007c600845b01e61f4c04d827505ee0aba000c001002a00945194001804a28c40128a3300a2009448c8a2f0d1201ec19a8e6b06fe0d044e0807f02da1dbc0c8800080f7014401280b514650146516802580a200540128a4c80a3009452280b31499009601280e506fe035402880c112e20c043ec40259cd6009416e89cd01ca1424735802505ba248c0728e6b004a0b749799078804b01ec07280c10d1601fc06a800b004a0cd4484816d035103060728e6b0182246c07b89c3019a0b744ec8c5281ef0304076c37f01d5039606080ed00f603944918a4701d6080c840937b0e4625c4362806d0cfe074425a857281db005448e80251469039619a800b148e030419a800b01d6248c9bd897100da01ec34584b5060207fa060c10b0182002c07b80e512e212cc076410b8182002c07b80e5022e4bcc83c8509139903de07b84470182002c4b880c10016291c03d80190182002c24d8a3e81ef01ec07280c10016128c26284cb097e03b44b58019147903b603d83f7060225c2072c0c10016248a060c0e501ee030449140e581ee0394060ce6b002a14fc2ec837f05ba286c4b589c7018201fa072c07b0d160cd438c871b0e1a1c8c36b80f7148e1a4c26283d9143e042c07289cd14764ea40fd906d09f229044b880ed032d042e19a833f1bfe01fc8988a4081ef0cd42d78e6b01ee41e49a384f90a12128c2598b2512e2045c4e640f792460dfc2ec89090f8e031a072c9cd00f61a2c38c811b0e4501ee525891f00f625b452480250612087c0fc407b9496005452181250f8e01ec1bf89c881ab01fc519833700fe28cc06a89cd149a4d1c07280eb022e12cc4b840e5946612c49a340d592460ce4629407f944a289c03f837f137d01fe5108917002a01fc51140b5801602ce4908a310166272c284833d20f102ce5188921149201ec00f845314721ea417c80b306a901ee518807b13961f1c4b7407b80f6074c36440b3816602d2065ceb5001235c205ac01f041204543eb938e816702d439c87d30946019c23240af97d2025e004883c812718f40e280e480ff002c19a8c5280d30dec20c809c804f009c13a8251007f0dcc034402780fe16bc128807f079645dc126883d1ef6035c0138c4d229d009e128824d1ef620f403f83cb1cd600fc7708243078645dc04b8261015e178c04980150c86009a049d17700fe0f0c01f82431cd63b84128824d107a3dec04b826503da09845ac858d0b2e0dcc0498694815f1e0441e409781ae01142d280fc805312640a18028807f09dc128803f1079021670180cb05a200b46cb407f84a2303423b406983b216f2030c5af04a2231c400824d04a6167c0bb8167035e1ac4343806101be01a403f84b71d6a0b249a9830101f2179448c407f80fe0c0412283e7058e311203fceb518d612bc036894680d301a457e8ab5095e04ea034c4b71d6a0b2418080f9126d01864dd89b7018e25c418d942a80b716bc12888c712e6059c075405783f224c45148a91048a50aa027c7cd2776210c004801f1002231c807804f01b207147bd84d70d1e2182027c14b00370b1c44e400d8a16369455b400980c2002402b834300364f6404b800d04ea418425e8e52801b015c00d800d1cd600242a4805b00fe01a484880fb01aa0214027407f80c239ac004805b08062d3403f409780c2015c00d800d1cd6002402d84c720c203ec28e81b500d201fe47882c326dd01a600a8af680c3015c00a801b001a39ac004805b2232077c056851d0a260e848fc83fc80af002400d805701f606b403f88b50a6e125403084d1060a01a203fc07f0012015c07d81b50f02016c00d80e71c3a39ac251843b072610ac7f380f680ff002402b906100d201fc124851e80ff015c735800901f60b843ae801b099e125445a84d5036a068c0d6906100b6010c10e828503364bbc2b8843f073602ba034c00900ae41847c480430b79015e03480571cd6016c00d807f010b0474215407f82a609dc01f406980ae007c3ca8679003601fc2608069087646ac1d4407f80ae007c33c801b00d210ec8d592ea80d3015c00d81e302a6007c00488b306d637640b84057829a007c735800909f2016c25187b711c205a402b85251cfa061401a82e31fce000445486f9268e1b44576871d2101015e004814d003e23843db86a91cd6016c21584eb0a4e0464027c14d003e23843db86a9091e12940a08153050a08bc193809700ae49042b5855f021d00260428795009e016c83a8085223209d40b8821d00123682027c0851cd6016c00d93d900fe0f1c05984310f12013c085833d00d1042e754823b075d02ce0428679223239ac02d80b3214101fe0428679223203ec735805b01660c743c4807e816710c40f7827702bd)) (q (ReplayFast.packedGroup 6 0x4e02c80090e2e000c02c800909460eac17c824900b609ac009805300fe2dcc1eb8bbf0856017c00a927b00420d1a03fc0031a8a32bc69b81cd1a5d014e0018249002608fc1d5812516e6063a009c0030492016400484a305f2004c02980639a76017e27d881f12c60fdc9244053849201640098009098a000c9258d3a80270164124805b078209ac11f84c703760c0c02f837300123dc41a082a1019e000c0098df91b5e38240298db880bf01bc026405b8492016400491f080b317dc0258045043a092428f85f706e600b4025405195d61ad2026c00300a23812025c249047e00aa019c1f9121a00cc4f1402b80060ed200dc0031bc500161f683ef0395000e0028221000605c2002c2cd047e0944001805f0442001400d804b001209ec015404b800609eca20402b9dd205d46d68c7709b1006e0be8251000a006c004805f23ca08fc11186e90e5e00ac026847500060aec031402b82fa000c02f822119c63334738802b082a06740a284d91c7500ae001805f0442338c7388757077a3a1a00dc00305a2017c11082591abe219415d86dd196100161668251047e000c02f8221000a006c0048ee902ea36b421287e2803702f4002d1f30007000c13d80050007000c0158058800b000c015801b0006001411f82d1004e0dcc6cd82d100be08846a58c31084a0212007c4f7072e003c1a8403185422f941514005803605f4001805f110200141848303028e056497688f503e200c417a84c700b6030c02589db0c5204742a4842c8097131c00a802700be0b44025405ba56a4bbc152855f22a500c600d800506060c240018007024a2204013805f04420b441764007828e4bb40ac81f111ea05f41e086290912020408e80070c9610b2003c771087e129a002c01b0006009c02f822111023dc4135823f000e00c4185800500fe0eac8f582d100b501fe00a8003004e017c269915d0f320cfc925804b85b62b7a002c00311020f0431484d3091a001428e8122800b00540be8347004210b414d829906420c7c174887b0a921d9c04080050df500c60be8003004e220400b83050c36113426281c525da00e4168803106fa3652018c01500be08847b8817d21220d1c186803105b6016a01cc6750c521654419887b085900c66608d57281236aa010c11d0b2a27542a688ec800f006c001802700be08844408f7104461b8c7d1826b047e0084003830b09aa134416a82e70782457476b8799181e4a6c1a0833f0d2a083c21a81f1012a10f406291eb00960b44018400782fa000c013805f044222047b882230dd21ae42518017060a485c75f803903120cfc15083f90546001c201855f1f560eac1e082d100b633048c58d5680b72d8c5be85851a9100e60be834706e20c342e9803880a30d1c8b58370806308c46a540218036000c013805f044222047b882230dc61a6413582f909f221ec010830b09aa134417482e70782120c2508799067e47ac1a481d718610086001817d004e017c11088811ee2088c37486b9002e0c1430d802100de0624a37868305ee0fe421e843f08060b441f18c15196a3302010c00304461b9c3bf86e30e760d0434182f707f210cc21e840305a20fac045401b800600ac0284005887e1dc2001c00300b600140e282cd03c1001603f821d0042001400d80d7070a00c4128817d000608841d085810432160c166822102223ba203fc00300b60b3488440318062016e001800900b30b34401403180360944026401b8006006c1108475015d006e1668dc8800700c402c8a590ace071489680090006094406b820100be0cfc1a080fb0f2a323c80a83dd003501660188009000617dc0018305060608fc12880310012017c07d91bd068a0cfc920816b0ace006e1d383ad15bd000e001824300621cd400482c714ad000e018800900be0f74018821d0006088402f8255046a08e4018800901ce016400d805b06822b7a02dc03100be002407380590f3222ec02d80fb027e192426f405b836e0f4a02cc05f058e31ac06583bf00b1006e0188009044201fc02d81c50036295a02dc5af0486408c0d793bb00c2016c245407f80ea00c2026c05f13f500c613d804d00a205f4018807f23750136028803104a201341688083077a0eec6d3408380be102a026c087044201341de91ea809b017c6ec8c32806301440418251016200c426c823f05a2351a018c05105a208fc058822100be00c40be82230dc6020c446804d1a8d021e02f8e2c809b3e8c026858704620b540e28d8304d6107c6a8408380be0b44616407f8f123f9ca2480b880bf093c02f407b99523e4c23240639ce6337c5738e2080bf060c127805f00ce01ea01cccbf1b5250246aa4025804a053c01c807302bd017e031852f00bd01d6004862480bf093c03a806302b6090402f406380ce093c031807b86e60b1c02a40639dde018a03ac2c700ce0432038c97905fa06cc31640638482093c02fc221055e0b1c39a8d6e80a308844214025811e2062011c4c302fe1eba008c0010bca01f41a7808d003e08241958c0100221bfc49c868b129a25244938fd70c021c7c38d870b0bea4ba4892862b052224b2008c07d0756000401280e10022014401184a300bd008e0708205016e17941d5834f070e01d408184f920120844918949d0eb2008c7fb86550ec6402c02685b500e21aac44d808680bf) (ReplayFast.packedGroup 6 0x1c06d824b00ce090403e897b0002408c0188015032a02f40168017836e4e2400b8498805b090433b802c80634c9405b807b020100b61a381eb05e219cc26b401b84ea001c00d802b8012210a00dc01b0682001c00a862500560004008897b007222ec7c9402b800e0f740b18373014d006e13a8003000e09ec015802d0946002426584c5097e006c024825507322dcc1eb8a65083608cc01882c5086202ac215857510f610ec425403180fe02fa00dc0091ee2001c00d402d800e1894015c007005600b42518031000200cc00880398202069c9924033801213040104031800e00fa016c3dd0056001c1b9803304aa0004114802d006100ce015800702c6178c208804d072a2f8a018c003066a04ac06380b7136a26e461c898c8057001c0158009097200fc010402b87ba001c6df813f10864184022821d0aa1008600185d5055d006e1e080110006310c7038d3b0f2237e200bc0030146071a008c0031ba9001e1278006801f000c7014007802e014c12480030042005c0078011088a03fc00380310035001e0018021088a005c0078007002200ac8ad801b0efa1f8a015c003088a082c00d80ad2706011428288a08043004400380ed000600440078249031a3bd200bc0030492005c9508003004200ac30d8009002e001c0088249001e00cc267833f00722bd40d884f123e20c1415c403980121e6424692ae8067000c01e8009049247c4019851d0c5213c2019c173060a4bb2015c017000e0044010800f0006092422280ff005600c63c091bd27ca011420889830ab6047c1d3402b867e09240018305088a00c409640218492003c0038011061608fc010833f09aa000c0b58d031c0500860018011000e003c00b8021001208fc185824904f6067c2db84d326520ba417384a12542000c004819f265218a428e8af48043000c1248445000608fc1858249067e05ac4d693892706084c1be822b1c15005e0038011068a03aa007c00f000e007c659400f8612001c1a28011000e055456f40078492003c003801700561c5a00bc00f002e002c003801106d1005e00780070022092400b8021002a1354015801a8043003c12480208057000c6f18009088a0ca46e68d19077e30ea010c00313c2378a00dc0031bc60b3c0fb83bf04b9005e17c81f905022f744ec8015000200cc19e893110e621dc54893491009003e00380fb00060924003801105f2006c0108017001e128c031400f860a0924015868f001d00ae1a3826b005623045f18371008100ae00180810889005e00180070492006c0108011002a09ec1a3802b2542000c25d869323e20c7c00b803909e100ae349800e8043000c12480070022008400a84d522b6492c69f40218006001c18582d5047e092413d8347061a492c6138d451a8634b465780210379003e00180ff001e04b2010d1ef0b6a1bdc688401b800600441248007026234ea003c0070042002400d81fd13f5006e184824905f200440fc8007010600d414e80010066006c4ec833d126221cc43b8a910a12076a010c2490022001c01083030125008617c81fd00064e6c6f1805f03f20084251803d050a095c0008033067a24c40d08a908043000c9cd8de317ba002c02f800100660cf412e8a011521001e00180110492001c0048021020a1112010c27b04920084009823f00b500860088105000f0c24001802104924a840108303049200440258085099a001c1a0803123e1001e01e83030492021c03780071d7e0dc40154087800609245f18bc9091a2bd2042c085025a0d040184085825a020603785350081012e01083030492004402592ed23e1012e00182f5041a0054025834723e20c840e28af50006152441984f08097000c80980ff025a1f942b38d6080430214040801104920cd411f827b0042012c25180f11d4502160088083802a2c3a040c309000602040088249066a020c2518ea301e234ea041c303202600441248adf23e209ac69480308103004400a820d06c62b7a032cbdd0035017e00a81fd17b9016e092818e8083000c7088c47077e385a015c003030d004e0018b728023093c015805b0492000c015800900260eac008805f16e60f5c11f802100fe07cc229843108561d742c08065097e010421c83ed0b2e47c2020c0410b950196001800916e60eac010807f03e63af4206405f802200ac0048013078208fc02f837b00ca020c1d5830b05aa0202032c51d24c21fc4032812680bf00ac004805f010712fc00191f108b2396a02fc01106160b54015823f07820eac02f808189a2120c0018daf0e6e37e202fc02b0012004c25c819f0456000c72d4011805600247b8823f0996004c0018125075636bc6218e070022113a015c05f005609ec12485aa805700ac1ee407f81de02ea015c013049201fc9c4837b034a08fc01583db009648ac001841106f603f4a2d91bd0aea1e0407a837927122d24123808320c20202041c42d24ca0fb4a2c40819bc61f8c1978de4805700ac208808080ff000c124801300be08fc0158045082248ac8de80fd01a601fc0408b49010641846f1800b0fc632ec6f2408380062c942c4839d1c090206001830b0d6a380a03fc98b263e19ac76d405f80060924009801f047e0ed202cc337125d004e02c801300b709ec029c0091965004e12480128043000c6968d451a8632bc69b85a309e5))) (q (q (ReplayFast.packedGroup 6 0x24e419e8912802700341258007002e31ac00780131379005e0078001001a08ec003800312f6040400f93251952408c0368d03131a1fbc3f98805268e0cdc4bf400f801a0934134827704ea092c00380030016003c27a8017003a31ac008802100da24ec4a880191295008600289810416357482c401d801600741808d0c803b263c17d897c803712bc1984017849a2132007c00d04ea002c000824b000e037c0078c6b0026031c4c789b7137602dc2f2816506c1004e036894f0fb224ea008c24b032631aa007c00d04ea002c126823b04ee092c003800f0022004c4c782fb022625f2009c06d060224ea008c007001a09d4134824d0002003c005824b18ea00440638981131e26dc8aa85690946405a008c301157224ec25b81ce801f002c125801118ea081c00782168023245453180050582096c07c400f80da04a417e8c7d1af10036001800d002a03ac003803f0042018c129807e801b000c00b8011001a456c0074011802e006c006c003001a002c07580210022005c0038025003900360108011002e39ac003800304f609ac006801d12e6012402580450b6a1894013801307c2014a00ec01d04aa468c040400d866a008400b80df0002001c001802503f2008c010800c804b018431240238b3e05dc73380568043001c015401f820232a4992897b016e408c6818464802309040338001002e001c00180111dba25ec81180308037000c26a4011802e09040338001000e006c251801f00e2004200fc017000e000c642401b84a6003200bc01b002e001c001801f00420054349820d099202340d784f501322f74048836300d620043bc900f05261acc20184d7009e31a2010c0170046130c0048007020e0082011c01f0006006c00b82950046002c0324023803e001c09980010036005c0018e6b066a008c31280890b3e13e40164023866a007c00b800702660a54000801b0006323c2cf88dd0059007e00b800704a612b200dc017000e000c00d801f0986002401180270041008e2618255211606e200fc01b0946001c05780170036055c1b1807704a601cc2618003000e00940118575003d0096001868f01ba08b2011c0170036055c1b1807704a601cc00183470302007e011822c8037005c00393b3002e00bc3bc4017802e0054001801f15bd005e00b801f0006001c000801b005200dc071401b8036007e003801f1085005e2518017048200040338007004a0044534826303661bfa012c0031d49007e00b80a1003e005c0a8813d0292039c120800304a6019c7358007007200940008007066a09ac019403982a204f4a36810500dd00ce0198039009a0ee402a403994d2098c37f8689016e09fc3ed850913dd00ce065805b007629a413186ff050e119200bc033001200e40138063002d00e60198009000e000c00b807b010210444728254802f00cc0048003000e00e409f80168073000c00080070066007c07180288037000c0038001053a0cd400d4033800e210a017c14b00c500b60fc85e51cce489c5484029853a006a00ec02700c5006e0fc8a9504fe24fa00bca5d0021001e0be8251000d000e00b82530005005e00e80170036000c7358029049a3dec12180d7005a09b409b92d0805b0074001801b0b5e39ac013801700520934057802d12f63dec06b85ad0b520a143c082188053000c00b801b04290076001824d0036005c0018097201e20f47bd80d70b5a090c00e805d221a15ea00ec01b1ef6000c04b8027038a01f200bc003049a007407380030036009c014802f0006006c2d7897b02ee000400e800904f6009c7358033002e03ea019cf93007100be065802d88ea014a014c003048600740048027003600a41a0802d01b201f2016c05d054205c2014c003004e006c121801d0012403c2f185ad0b5209ac1a383330e6a01f200ec2751086006e12880038036000c735800700e90036735800c803739ac00d8007007a4c5a006c0070c4900164c7833d12cd000e73583ab000e006c017800304e20014000801d04ee09a44bd8101044e089411d82d50bca4c9404e9023016e00a406f800d19523e4c232854720ce1d647fb80e9051900a6113897b2046089413b8e6b04163834090851d0712072c0e484990086032200ece6b000e006c2de40059cd6001c00d800504ee0072002ce6b0059000e735802f0036001c001824b04ee09a4019897b1162089c112823b0052001400482c304cd001604e83dd07b601a40028c2f01f61464028818a8067000c13b8e6b0036001c00ec033000e092c635801b07ba08ec00e4041849631ac774804119ce011c74840039cd600bc00d80070106019c06d80010482000c080932503ea0a1412b86a6810739ac01781f50036001c12a8001045200449928101016e0a3438186c5294e00a404b83dd06f634d2001c00302c1020600180fe80ff000c1f9407d8006227203dc003088901be001886880c7000c945405b800636c2029c0031ba501360018ddc8097000c61e40498006377a022c0031b6500ee0018dba805f006c017803b001200f6161813480774fdc00d8007007a092c0b1803b043a3e2201ec01b000e14cca05402f803600f4017404198d6233c7448451105100f6003803389463b14065402f800e036c0b1801b01e600b41348e8b0386175a016c0070021006e00d802f000e189413d801b005e) (ReplayFast.packedGroup 3 0x4126823b04d2000c00780d1241e004c008820d0152431c02f84c90d2601ac1d64011806a0044531401385f64bd49dd83248023096c48a8f49157a225c44d81da801f09340b74005801a09d40038003000a003c0088271107d0046001800501d5003e4cc800b01d50016006824d04d209dc13a824b000e000c0098015001e31ac008801900da001400b89808033005448a801700b224ea00bc20b111e010c82c400f801a092c13a800f264a001c11d897b2046000405b8017002600544de4017860201b45558c750582006a009c00f001a093413a824b000e000c00b8c6b0022004c1388019131a0cf44b2401980da)) (q (ReplayFast.packedGroup 2 0x92c13a8007049a00040fe935c800300341258275000e00140798001049a08ec13c800f002a002c0088013021229a413189ef0dfe4c5403c8895112235dc1544013801a09d400580150496001c00280f3000209a419e89df142634a447b81988023003413a824b000604e2007c00d049609d4003800501e6) (q (ReplayFast.packedGroup 1 0xc11d824d000a04940798001001601045ee89d91a52403c004902e801700040068275000a08ec13c8003001e002c0848a5c801f000c0758001801a) (ReplayFast.packedGroup 0 0x6826904ee09e413a824b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28500 : (runProg 6 (evenMask 217) (s28500,get4 s28500 0) p28500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h42 h58 h84 h86 h88 h104 h106 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28500 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4148 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z5160,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z6640 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u63 Z3037 63),(R (R Z7272 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,(R Z4522 u96 96),Z194,Z194⟩,⟨(R u86 Z1119 86),(R Z5670 u60 60),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6842,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u127 Z3260 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4746 u72 72),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R Z5859 u62 62),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u42 Z2353 42),Z6996,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3540,(R (R Z7741 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z658 79),(R Z5001 u62 62),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1759 u106 106),Z6216,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2593 u122 122),(R (R Z7130 u40 40) u104 104),(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3816⟩⟩,⟨⟨⟨Z35,(R Z4318 u87 87),Z35,Z35⟩,⟨Z864,(R (R Z5443 u87 87) u96 96),Z864,Z864⟩,⟨Z1967,Z6727,Z1967,Z1967⟩,⟨(R Z3119 u122 122),Z7322,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z258,Z4568,Z258,Z258⟩,⟨(R Z1282 u90 90),(R (R Z5722 u96 96) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z6869,Z2241,Z2241⟩,⟨Z3325,Z7650,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4811 u60 60) u72 72) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R (R Z6002 u40 40) u104 104),Z1480,Z1480⟩,⟨Z2394,Z7027,Z2394,Z2394⟩,⟨Z3617,Z7761,Z3617,Z3617⟩⟩,⟨⟨Z703,Z5025,Z703,Z703⟩,⟨Z1812,Z6402,Z1812,Z1812⟩,⟨(R (R Z2670 u20 20) u50 50),Z7159,(R (R Z2670 u20 20) u50 50),(R (R Z2670 u20 20) u50 50)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4366 u62 62) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5502 u62 62) u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2024 u104 104),Z6755,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3166 127),Z7413,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4676,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),Z5755,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2277,Z6898,Z2277,Z2277⟩,⟨Z3394,Z7676,Z3394,Z3394⟩⟩,⟨⟨Z595,(R (R Z4867 u62 62) u72 72),Z595,Z595⟩,⟨(R u86 Z1535 86),(R (R Z6074 u40 40) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2476 u40 40),Z7049,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3680,(R (R Z7800 u40 40) u104 104),Z3680,Z3680⟩⟩,⟨⟨Z721,(R (R Z5091 u87 87) u96 96),Z721,Z721⟩,⟨Z1846,Z6472,Z1846,Z1846⟩,⟨(R u113 Z2738 113),Z7216,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4476,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),Z5619,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2138 42),Z6814,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3237 63),Z7576,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4710 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,(R Z5794 u60 60),Z1362,Z1362⟩,⟨Z2321,(R (R Z6964 u40 40) u104 104),Z2321,Z2321⟩,⟨Z3467,Z7710,Z3467,Z3467⟩⟩,⟨⟨Z614,Z4917,Z614,Z614⟩,⟨Z1659,(R (R Z6143 u40 40) u104 104),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z7098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z747 79),(R Z5137 u62 62),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z6556,Z1873,Z1873⟩,⟨Z2806,Z7238,Z2806,Z2806⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z5164 u62 62),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R (R Z6646 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u127 Z3051 127),(R (R Z7276 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4538 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1142,(R Z5704 u62 62),Z1142,Z1142⟩,⟨Z2198,Z6846,Z2198,Z2198⟩,⟨(R u63 Z3272 63),Z7633,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4753 u72 72) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1440 84),(R (R Z5869 u60 60) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u42 Z2361 42),(R (R Z7002 u40 40) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3572,Z7746,Z3572,Z3572⟩⟩,⟨⟨Z671,(R Z5008 u96 96),Z671,Z671⟩,⟨(R Z1763 u106 106),Z6256,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),Z7134,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4328 u87 87) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5454 u87 87) u96 96),Z917,Z917⟩,⟨(R Z1972 u104 104),Z6735,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3123 u122 122),Z7344,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z282,(R Z4584 u60 60),Z282,Z282⟩,⟨Z1287,(R Z5739 u96 96),Z1287,Z1287⟩,⟨(R u42 Z2246 42),Z6876,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3341,Z7657,Z3341,Z3341⟩⟩,⟨⟨Z579,(R (R Z4838 u72 72) u96 96),Z579,Z579⟩,⟨Z1491,Z6014,Z1491,Z1491⟩,⟨(R Z2399 u106 106),Z7032,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3632,(R (R Z7776 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z708,(R Z5034 u60 60),Z708,Z708⟩,⟨Z1817,(R (R Z6422 u40 40) u104 104),Z1817,Z1817⟩,⟨(R u84 Z2683 84),Z7168,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3922⟩⟩,⟨⟨⟨Z87,Z4430,Z87,Z87⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5506 u60 60) u87 87) u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2029,Z6761,Z2029,Z2029⟩,⟨Z3217,(R (R Z7437 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4684 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5760 u62 62),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2287,Z6907,Z2287,Z2287⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩,⟨⟨Z602,(R (R Z4892 u60 60) u72 72),Z602,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6084,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2492,Z7059,Z2492,Z2492⟩,⟨Z3688,Z7813,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5099 u87 87) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1853,(R (R Z6506 u40 40) u104 104),Z1853,Z1853⟩,⟨(R u113 Z2745 113),Z7222,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z146,Z4498,Z146,Z146⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5648 u60 60),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u58 (R u42 Z2142 42) 58),Z6820,(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u127 Z3248 127),Z7584,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4718 u62 62),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1371,(R Z5809 u60 60),Z1371,Z1371⟩,⟨Z2329,(R (R Z6975 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3495,(R (R Z7715 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z618,(R Z4957 u87 87),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z7104,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3767,Z7844,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z751 79),(R Z5143 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R (R Z6576 u40 40) u104 104),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z7245,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4176,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5187 u120 120),Z811,Z811⟩,⟨Z1941,Z6668,Z1941,Z1941⟩,⟨(R u127 Z3062 127),Z7283,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4545 u60 60) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5713 u96 96),Z1235,Z1235⟩,⟨Z2219,Z6854,Z2219,Z2219⟩,⟨(R u127 Z3293 127),Z7641,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4764 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1465,Z5958,Z1465,Z1465⟩,⟨Z2377,Z7012,Z2377,Z2377⟩,⟨Z3593,(R (R Z7751 u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z691,Z5012,Z691,Z691⟩,⟨Z1789,Z6298,Z1789,Z1789⟩,⟨(R u113 Z2623 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4346 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5462 u60 60) u87 87) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z6741 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3151 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4606,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R (R Z5745 u60 60) u96 96),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u42 Z2253 42),Z6888,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩,⟨⟨Z586,(R (R Z4849 u72 72) u96 96),Z586,Z586⟩,⟨Z1497,Z6050,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7040,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3641,(R (R Z7780 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z713,Z5047,Z713,Z713⟩,⟨Z1822,Z6432,Z1822,Z1822⟩,⟨(R Z2694 u120 120),Z7183,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4450,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5598 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2125,(R (R Z6786 u40 40) u104 104),Z2125,Z2125⟩,⟨(R Z3225 u122 122),Z7450,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4692 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z5780 u120 120),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R Z2291 u106 106),Z6914,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩,⟨⟨Z606,(R (R (R Z4902 u62 62) u72 72) u120 120),Z606,Z606⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6104,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u104 104),Z7072,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3733,(R (R Z7820 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z735 15),Z5118,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1864,Z6526,Z1864,Z1864⟩,⟨(R (R (R Z2778 u22 22) u50 50) u62 62),Z7227,(R (R (R Z2778 u22 22) u50 50) u62 62),(R (R (R Z2778 u22 22) u50 50) u62 62)⟩,(R (R Z4044 u60 60) u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4510 u62 62),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u86 Z1108 86),(R Z5653 u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u42 Z2147 42),Z6829,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3252 127),Z7592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R (R Z4726 u62 62) u120 120),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1389,(R Z5813 u62 62),Z1389,Z1389⟩,⟨Z2343,Z6984,Z2343,Z2343⟩,⟨Z3505,Z7724,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4965 u62 62) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3793⟩,⟨⟨(R u79 Z757 79),(R (R Z5147 u62 62) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,Z6608,Z1905,Z1905⟩,⟨(R (R Z2884 u24 24) u40 40),Z7252,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4182 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5192 u60 60) u62 62),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1955,Z6721,Z1955,Z1955⟩,⟨Z3114,Z7288,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4550 u62 62) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R Z5717 u96 96),Z1273,Z1273⟩,⟨Z2236,(R (R Z6864 u40 40) u104 104),Z2236,Z2236⟩,⟨Z3318,Z7646,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z5986,Z1471,Z1471⟩,⟨Z2384,(R (R Z7018 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3613,Z7756,Z3613,Z3613⟩⟩,⟨⟨Z695,(R Z5019 u60 60),Z695,Z695⟩,⟨Z1800,(R (R Z6324 u40 40) u104 104),Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4358 u87 87) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u87 87),(R (R Z5479 u60 60) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2015,Z6746,Z2015,Z2015⟩,⟨(R u127 Z3162 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4618 u62 62),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1296 26),(R (R Z5749 u62 62) u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2273,(R (R Z6894 u40 40) u104 104),Z2273,Z2273⟩,⟨Z3378,(R (R Z7670 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z590,(R (R (R Z4857 u60 60) u72 72) u96 96),Z590,Z590⟩,⟨Z1503,Z6060,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7044,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3651,Z7794,Z3651,Z3651⟩⟩,⟨⟨Z717,(R (R Z5054 u60 60) u120 120),Z717,Z717⟩,⟨Z1832,Z6452,Z1832,Z1832⟩,⟨(R u49 Z2719 49),(R (R Z7195 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4462 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R (R Z5606 u60 60) u96 96),Z1037,Z1037⟩,⟨(R Z2133 u106 106),Z6808,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3229 u122 122),Z7567,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4702 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z5785 u62 62),Z1349,Z1349⟩,⟨Z2303,(R (R Z6925 u40 40) u104 104),Z2303,Z2303⟩,⟨Z3458,(R (R Z7698 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z610,Z4911,Z610,Z610⟩,⟨(R Z1628 u24 24),Z6128,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),Z7080,(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,⟨Z3758,(R (R Z7825 u40 40) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z743 79),Z5128,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1868,(R (R Z6543 u40 40) u104 104),Z1868,Z1868⟩,⟨Z2796,Z7233,Z2796,Z2796⟩,Z4070⟩⟩,⟨⟨⟨Z182,(R Z4517 u96 96),Z182,Z182⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5660 u96 96) u120 120),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u58 (R u42 Z2152 42) 58),Z6836,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨(R u127 Z3256 127),Z7600,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4733 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1394,(R (R Z5837 u60 60) u62 62),Z1394,Z1394⟩,⟨Z2348,Z6992,Z2348,Z2348⟩,⟨Z3521,Z7736,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R Z4988 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1750,(R (R Z6206 u40 40) u104 104),Z1750,Z1750⟩,⟨(R u113 Z2570 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3800⟩,⟨⟨(R u15 Z761 15),(R Z5155 u60 60),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R (R Z6634 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R (R Z7258 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4130 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z5161,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R (R Z6642 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u127 Z3045 127),(R (R Z7273 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4530 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1120 86),(R Z5671 u62 62),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2189,Z6843,Z2189,Z2189⟩,⟨(R u127 Z3261 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4747 u72 72),Z512,Z512⟩,⟨(R u84 Z1428 84),(R (R Z5862 u60 60) u62 62),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2355 42),Z6997,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3542,Z7743,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R Z5002 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1760 u106 106),Z6218,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2594,Z7131,Z2594,Z2594⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4320 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5450 u87 87),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1968,Z6728,Z1968,Z1968⟩,⟨(R Z3120 u122 122),Z7330,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z262,Z4572,Z262,Z262⟩,⟨(R Z1283 u90 90),(R (R Z5723 u60 60) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,Z6870,Z2242,Z2242⟩,⟨Z3326,(R (R Z7653 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z562,(R (R (R Z4812 u62 62) u72 72) u87 87),Z562,Z562⟩,⟨Z1482,(R (R Z6003 u40 40) u104 104),Z1482,Z1482⟩,⟨(R Z2395 u106 106),Z7028,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3618,Z7763,Z3618,Z3618⟩⟩,⟨⟨Z704,(R Z5026 u120 120),Z704,Z704⟩,⟨Z1813,Z6408,Z1813,Z1813⟩,⟨(R (R (R Z2671 u20 20) u50 50) u60 60),Z7160,(R (R (R Z2671 u20 20) u50 50) u60 60),(R (R (R Z2671 u20 20) u50 50) u60 60)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5503 u87 87) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z6757 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3175,Z7423,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),Z4678,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5756,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2278,Z6899,Z2278,Z2278⟩,⟨Z3395,Z7678,Z3395,Z3395⟩⟩,⟨⟨Z599,(R Z4870 u72 72),Z599,Z599⟩,⟨Z1536,(R (R Z6075 u40 40) u104 104),Z1536,Z1536⟩,⟨Z2477,Z7050,Z2477,Z2477⟩,⟨Z3682,(R (R Z7801 u40 40) u104 104),Z3682,Z3682⟩⟩,⟨⟨Z722,(R Z5092 u87 87),Z722,Z722⟩,⟨Z1847,Z6478,Z1847,Z1847⟩,⟨(R u113 Z2739 113),Z7217,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4478,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z5623 u60 60),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u58 (R u42 Z2139 42) 58),Z6815,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨(R u63 Z3238 63),Z7578,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4712 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5803,Z1364,Z1364⟩,⟨Z2326,Z6966,Z2326,Z2326⟩,⟨Z3488,(R (R Z7712 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z615,(R Z4918 u120 120),Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6144 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3763,Z7834,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z748 79),(R Z5138 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z6564,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R (R Z7241 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z5179,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R (R Z6647 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u127 Z3056 127),Z7278,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4540 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z5707 u60 60) u62 62),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R (R Z6849 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3273 63),(R (R Z7636 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4757 u72 72) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5871 u60 60) u62 62),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2363,Z7006,Z2363,Z2363⟩,⟨Z3575,(R (R Z7748 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z688,(R (R Z5009 u96 96) u120 120),Z688,Z688⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z7135,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R Z5455 u87 87) u96 96),Z934,Z934⟩,⟨(R Z1973 u104 104),Z6736,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3124,(R (R Z7346 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z283 86),(R Z4585 u62 62),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1289 26),(R (R Z5741 u60 60) u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2247,Z6879,Z2247,Z2247⟩,⟨Z3351,(R (R Z7660 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z580,(R Z4845 u72 72),Z580,Z580⟩,⟨Z1494,Z6018,Z1494,Z1494⟩,⟨(R Z2400 u106 106),Z7034,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3633,(R (R Z7777 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z709,Z5043,Z709,Z709⟩,⟨Z1818,(R (R Z6423 u40 40) u104 104),Z1818,Z1818⟩,⟨(R u84 Z2688 84),Z7170,(R u84 Z2688 84),(R u84 Z2688 84)⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨Z88,Z4432,Z88,Z88⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z5507 u62 62) u87 87) u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨Z3219,Z7441,Z3219,Z3219⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4686 u60 60),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1305 26),Z5775,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2288,(R (R Z6910 u40 40) u104 104),Z2288,Z2288⟩,⟨Z3434,Z7688,Z3434,Z3434⟩⟩,⟨⟨Z603,(R (R Z4893 u62 62) u72 72),Z603,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6094,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2493,(R (R Z7061 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3716,Z7815,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5100 u60 60) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1858,(R (R Z6507 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2750,Z7223,Z2750,Z2750⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨Z152,Z4500,Z152,Z152⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5649 u62 62),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),(R (R Z6822 u40 40) u104 104),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u127 Z3249 127),Z7586,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4720 u62 62),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1376,(R Z5810 u62 62),Z1376,Z1376⟩,⟨Z2330,Z6976,Z2330,Z2330⟩,⟨Z3496,(R (R Z7716 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z619 15),(R Z4962 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z7105,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3769,Z7846,Z3769,Z3769⟩⟩,⟨⟨(R u79 Z752 79),(R Z5144 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,Z6584,Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z7248,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4178 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5188 u60 60),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,Z6702,Z1942,Z1942⟩,⟨(R u127 Z3063 127),Z7284,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4546 u60 60) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R (R Z5714 u96 96) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2223,(R (R Z6856 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u127 Z3296 127),Z7643,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4766 u60 60) u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1467,Z5960,Z1467,Z1467⟩,⟨Z2378,Z7014,Z2378,Z2378⟩,⟨Z3594,(R (R Z7752 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z692,Z5015,Z692,Z692⟩,⟨Z1796,Z6302,Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z7150,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5463 u62 62) u87 87) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R u127 Z3152 127),Z7356,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4610 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u26 Z1293 26),(R (R Z5746 u62 62) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u42 Z2255 42),Z6891,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3359,(R (R Z7667 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z587,(R (R Z4850 u72 72) u96 96),Z587,Z587⟩,⟨Z1499,Z6052,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7041,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3642,Z7782,Z3642,Z3642⟩⟩,⟨⟨Z714,(R Z5051 u120 120),Z714,Z714⟩,⟨Z1826,Z6442,Z1826,Z1826⟩,⟨(R u49 Z2706 49),Z7190,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4456,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5599 u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2128,Z6790,Z2128,Z2128⟩,⟨(R Z3226 u122 122),Z7458,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1309 26),(R Z5782 u62 62),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2292 u106 106),Z6915,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3454,Z7692,Z3454,Z3454⟩⟩,⟨⟨Z607,(R (R (R Z4903 u60 60) u62 62) u72 72),Z607,Z607⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6108,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2503,Z7074,Z2503,Z2503⟩,⟨Z3735,(R (R Z7821 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z737 15),Z5123,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1865 u104 104),Z6536,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,Z7228,Z2787,Z2787⟩,(R (R Z4046 u62 62) u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4513 u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1112 86),(R Z5654 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u58 (R u42 Z2148 42) 58),Z6830,(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R u127 Z3253 127),Z7594,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z486,(R (R Z4728 u62 62) u120 120),Z486,Z486⟩,⟨Z1390,(R (R Z5814 u60 60) u120 120),Z1390,Z1390⟩,⟨Z2344,(R (R Z6985 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3506,Z7733,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z634 15),Z4981,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z7112,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3794⟩,⟨⟨Z758,Z5148,Z758,Z758⟩,⟨Z1906,Z6622,Z1906,Z1906⟩,⟨(R u113 Z2952 113),Z7253,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4183 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5439 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1956,Z6722,Z1956,Z1956⟩,⟨Z3116,Z7296,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4551 u62 62) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5719 u96 96),Z1274,Z1274⟩,⟨Z2237,(R (R Z6865 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3319,Z7647,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4803 u72 72) u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1473,Z5990,Z1473,Z1473⟩,⟨Z2388,(R (R Z7019 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3614,Z7757,Z3614,Z3614⟩⟩,⟨⟨Z696,(R Z5020 u62 62),Z696,Z696⟩,⟨Z1808,Z6328,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4360 u87 87) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5480 u62 62) u87 87),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2016,Z6751,Z2016,Z2016⟩,⟨(R u127 Z3163 127),Z7390,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4640 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R (R Z5750 u60 60) u96 96) u120 120),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2274,Z6895,Z2274,Z2274⟩,⟨Z3380,(R (R Z7671 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z591,(R (R (R Z4858 u62 62) u72 72) u96 96),Z591,Z591⟩,⟨(R u26 Z1506 26),Z6062,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7046 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3661,(R (R Z7797 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z718,(R (R Z5055 u62 62) u120 120),Z718,Z718⟩,⟨Z1833,(R (R Z6466 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u113 Z2727 113),Z7197,(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4466 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5607 u62 62) u96 96),Z1038,Z1038⟩,⟨(R Z2134 u106 106),Z6809,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4704 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5786 u60 60) u120 120),Z1355,Z1355⟩,⟨Z2304,Z6959,Z2304,Z2304⟩,⟨Z3460,Z7700,Z3460,Z3460⟩⟩,⟨⟨Z611,Z4912,Z611,Z611⟩,⟨Z1629,Z6136,Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z7095,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3759,(R (R Z7827 u40 40) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z744 79),Z5129,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1869 u104 104),(R (R Z6544 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u86 Z2797 86),Z7234,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z4074⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4518 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5661 u60 60) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6839,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u127 Z3257 127),Z7602,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4738 u72 72),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1395 26),(R Z5856 u62 62),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u42 Z2349 42),Z6993,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3524,Z7737,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R Z4989 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1751,(R (R Z6207 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u113 Z2571 113),Z7123,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3810⟩,⟨⟨(R u15 Z762 15),(R Z5156 u62 62),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R (R Z6635 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u113 Z2958 113),Z7260,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4153,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z5162 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R (R Z6643 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u127 Z3049 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4534 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1127 86),(R Z5679 u62 62),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2191,Z6844,Z2191,Z2191⟩,⟨(R u127 Z3263 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4749 u60 60) u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1429 84),(R Z5865 u62 62),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2357,Z6998,Z2357,Z2357⟩,⟨Z3543,Z7744,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),(R Z5003 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1761,Z6222,Z1761,Z1761⟩,⟨(R u49 Z2597 49),Z7132,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4322 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z5452 u60 60) u87 87),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1969,Z6729,Z1969,Z1969⟩,⟨(R Z3121 u122 122),Z7332,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z272 u22 22),Z4576,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1285 u90 90),(R (R Z5724 u62 62) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2243 42),Z6871,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3328,Z7654,Z3328,Z3328⟩⟩,⟨⟨Z565,(R (R Z4827 u72 72) u96 96),Z565,Z565⟩,⟨Z1483,(R (R Z6004 u40 40) u104 104),Z1483,Z1483⟩,⟨(R Z2396 u106 106),Z7029,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3619,Z7764,Z3619,Z3619⟩⟩,⟨⟨Z706,(R Z5027 u60 60),Z706,Z706⟩,⟨Z1814,Z6412,Z1814,Z1814⟩,⟨(R (R (R Z2673 u20 20) u50 50) u60 60),Z7163,(R (R (R Z2673 u20 20) u50 50) u60 60),(R (R (R Z2673 u20 20) u50 50) u60 60)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1005 84),(R (R Z5504 u60 60) u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2027 u104 104),Z6759,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3211,(R (R Z7427 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4680,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1302 26),Z5757,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2285,Z6901,Z2285,Z2285⟩,⟨Z3397,Z7679,Z3397,Z3397⟩⟩,⟨⟨Z600,(R (R Z4874 u60 60) u72 72),Z600,Z600⟩,⟨(R u86 Z1546 86),(R (R Z6076 u40 40) u104 104),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2478 u40 40),Z7051,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3684,Z7803,Z3684,Z3684⟩⟩,⟨⟨Z723,(R Z5093 u87 87),Z723,Z723⟩,⟨Z1848,Z6486,Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z7218,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨Z139,Z4482,Z139,Z139⟩,⟨(R u86 Z1059 86),(R Z5641 u60 60),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2140 42),Z6818,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3242 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z455,(R Z4714 u60 60),Z455,Z455⟩,⟨Z1369,(R Z5805 u60 60),Z1369,Z1369⟩,⟨Z2327,Z6969,Z2327,Z2327⟩,⟨Z3489,(R (R Z7713 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z616,(R Z4919 u60 60),Z616,Z616⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z7101,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3764,Z7835,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z749 79),(R Z5139 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z6572,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z7243,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z5183,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1933,(R (R Z6648 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u127 Z3057 127),Z7279,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4542 u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5708 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,Z6851,Z2217,Z2217⟩,⟨(R u63 Z3274 63),Z7638,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4758 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R (R Z5872 u60 60) u62 62) u120 120),Z1447,Z1447⟩,⟨(R u42 Z2366 42),(R (R Z7009 u40 40) u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3589,(R (R Z7749 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z5010 u60 60) u96 96),Z689,Z689⟩,⟨Z1786,(R (R Z6266 u40 40) u104 104),Z1786,Z1786⟩,⟨(R u113 Z2621 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5460 u87 87) u96 96),Z935,Z935⟩,⟨(R Z1974 u104 104),Z6738,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3139 63),Z7351,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4587 u62 62),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1290 26),(R (R Z5742 u62 62) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2249,Z6881,Z2249,Z2249⟩,⟨Z3352,Z7662,Z3352,Z3352⟩⟩,⟨⟨Z581,(R (R Z4847 u60 60) u72 72),Z581,Z581⟩,⟨Z1495,Z6022,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7037,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3635,(R (R Z7778 u40 40) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z710,(R Z5045 u60 60),Z710,Z710⟩,⟨Z1820,(R (R Z6424 u40 40) u104 104),Z1820,Z1820⟩,⟨(R u84 Z2689 84),Z7177,(R u84 Z2689 84),(R u84 Z2689 84)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R Z5508 u60 60) u62 62) u87 87),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2084 42),Z6783,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3223,Z7444,Z3223,Z3223⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4688 u60 60),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5777 u60 60),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R Z2289 u106 106),Z6912,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3437,Z7689,Z3437,Z3437⟩⟩,⟨⟨Z604,(R (R Z4899 u60 60) u72 72),Z604,Z604⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6096,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2499,Z7062,Z2499,Z2499⟩,⟨Z3718,(R (R Z7818 u40 40) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5101 u62 62) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1859,(R (R Z6508 u40 40) u104 104),Z1859,Z1859⟩,⟨Z2753,Z7224,Z2753,Z2753⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z4502 u120 120),Z159,Z159⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5650 u60 60) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2145 42),Z6823,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3250 127),Z7588,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4722 u60 60) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1381,(R Z5811 u120 120),Z1381,Z1381⟩,⟨Z2339,Z6977,Z2339,Z2339⟩,⟨Z3498,Z7718,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4963 u87 87) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z7107,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3773,Z7849,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5145 u96 96) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,(R (R Z6603 u40 40) u104 104),Z1900,Z1900⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7250 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4180 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5189 u62 62),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z6713,Z1943,Z1943⟩,⟨Z3105,Z7285,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4547 u60 60) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1238 26),(R (R Z5715 u60 60) u96 96),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,⟨(R (R Z3316 u96 96) u120 120),Z7644,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4767 u62 62) u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1468,Z5962,Z1468,Z1468⟩,⟨Z2382,(R (R Z7016 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3595,Z7754,Z3595,Z3595⟩⟩,⟨⟨Z693,Z5017,Z693,Z693⟩,⟨Z1797,Z6312,Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4354 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5469 u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),Z6743,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3153 127),Z7366,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R Z4614 u60 60),Z300,Z300⟩,⟨(R u26 Z1294 26),(R (R Z5747 u96 96) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2257 42),Z6892,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3372,(R (R Z7668 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z588,(R (R Z4855 u72 72) u96 96),Z588,Z588⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7042,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3644,Z7784,Z3644,Z3644⟩⟩,⟨⟨Z715,(R Z5052 u60 60),Z715,Z715⟩,⟨Z1827,Z6444,Z1827,Z1827⟩,⟨(R u49 Z2707 49),Z7191,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4458 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1020 84),(R Z5604 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2130 u106 106),Z6806,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3227,(R (R Z7468 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z437 65),(R Z4698 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5783 u120 120),Z1341,Z1341⟩,⟨(R Z2294 u106 106),Z6919,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3455,Z7694,Z3455,Z3455⟩⟩,⟨⟨Z608,Z4908,Z608,Z608⟩,⟨Z1619,Z6118,Z1619,Z1619⟩,⟨(R Z2504 u104 104),Z7078,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3739,(R (R Z7823 u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z741 15),(R Z5126 u62 62),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),Z6540,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u86 Z2788 86),(R (R Z7231 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨Z176,(R Z4514 u96 96),Z176,Z176⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z5658 u96 96),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u58 (R u42 Z2150 42) 58),(R (R Z6832 u40 40) u104 104),(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨(R u127 Z3254 127),Z7595,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z496,(R (R Z4730 u60 60) u62 62),Z496,Z496⟩,⟨Z1392,(R (R Z5815 u62 62) u120 120),Z1392,Z1392⟩,⟨Z2345,Z6987,Z2345,Z2345⟩,⟨Z3517,(R (R Z7734 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),Z4982,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u42 Z1723 42),Z6196,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2540 113),Z7113,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3795⟩,⟨⟨(R u15 Z759 15),Z5153,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z6631 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z7254,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4184 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5441 u60 60) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,⟨Z3117,(R (R Z7300 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z244,(R (R Z4552 u62 62) u96 96),Z244,Z244⟩,⟨Z1277,(R Z5720 u96 96),Z1277,Z1277⟩,⟨Z2238,(R (R Z6866 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3320,Z7648,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4809 u72 72) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5992,Z1478,Z1478⟩,⟨Z2389,(R (R Z7020 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3615,Z7759,Z3615,Z3615⟩⟩,⟨⟨Z697,Z5023,Z697,Z697⟩,⟨Z1809,Z6338,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4362 u60 60) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R Z5495 u87 87),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2019,Z6752,Z2019,Z2019⟩,⟨(R u127 Z3164 127),Z7411,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4644 u60 60),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R (R Z5751 u62 62) u96 96) u120 120),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2275,Z6896,Z2275,Z2275⟩,⟨Z3392,Z7673,Z3392,Z3392⟩⟩,⟨⟨Z593,(R Z4859 u72 72),Z593,Z593⟩,⟨(R u26 Z1512 26),Z6064,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2454,Z7047,Z2454,Z2454⟩,⟨Z3663,(R (R Z7798 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z719,(R (R Z5056 u60 60) u62 62),Z719,Z719⟩,⟨Z1834,(R (R Z6467 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u113 Z2731 113),Z7198,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4470 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z5615 u60 60),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,(R (R Z6811 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u63 Z3233 63),Z7573,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4706 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5787 u62 62) u120 120),Z1356,Z1356⟩,⟨Z2318,Z6960,Z2318,Z2318⟩,⟨Z3464,Z7702,Z3464,Z3464⟩⟩,⟨⟨Z612,Z4915,Z612,Z612⟩,⟨(R Z1630 u24 24),(R (R Z6141 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z7096,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3760,(R (R Z7828 u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z745 79),Z5134,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1870 u104 104),Z6548,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u86 Z2799 86),Z7235,(R u86 Z2799 86),(R u86 Z2799 86)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4519 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5662 u62 62) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2154 42),Z6840,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3258 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4740 u72 72) u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1397 26),(R Z5857 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2350,(R (R Z6994 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3536,Z7738,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),(R Z4990 u62 62),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1754,(R (R Z6208 u40 40) u104 104),Z1754,Z1754⟩,⟨(R u113 Z2573 113),Z7128,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3811⟩,⟨⟨(R u15 Z763 15),Z5157,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R (R Z6636 u40 40) u104 104),Z1920,Z1920⟩,⟨(R Z2961 u122 122),Z7261,(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z5163 u60 60),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R (R Z6644 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u127 Z3050 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4536 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1141,(R Z5700 u60 60),Z1141,Z1141⟩,⟨Z2197,Z6845,Z2197,Z2197⟩,⟨Z3264,Z7624,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4750 u62 62) u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1430,(R (R Z5868 u60 60) u62 62),Z1430,Z1430⟩,⟨(R u42 Z2359 42),Z6999,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3563,Z7745,Z3563,Z3563⟩⟩,⟨⟨Z669,(R Z5006 u96 96),Z669,Z669⟩,⟨(R Z1762 u106 106),Z6226,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),Z7133,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4326 u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z5453 u62 62) u87 87),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z1971 u104 104),Z6731,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3122,(R (R Z7336 u40 40) u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u86 Z281 86),(R Z4580 u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R (R Z5730 u60 60) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2244 42),Z6875,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3335,Z7655,Z3335,Z3335⟩⟩,⟨⟨Z574,(R (R Z4836 u60 60) u72 72),Z574,Z574⟩,⟨Z1490,Z6012,Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z7031,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3620,Z7766,Z3620,Z3620⟩⟩,⟨⟨Z707,(R Z5028 u62 62),Z707,Z707⟩,⟨Z1815,Z6416,Z1815,Z1815⟩,⟨(R u84 Z2682 84),Z7164,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4426 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R (R Z5505 u62 62) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2028 u104 104),Z6760,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3213,Z7429,Z3213,Z3213⟩⟩,⟨⟨(R Z374 u24 24),(R Z4682 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5759 u60 60),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2286,Z6904,Z2286,Z2286⟩,⟨Z3399,Z7680,Z3399,Z3399⟩⟩,⟨⟨Z601,(R Z4890 u72 72),Z601,Z601⟩,⟨(R (R Z1549 u90 90) u96 96),Z6080,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2479 u40 40),Z7058,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3686,Z7810,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z726 15),(R Z5098 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1852,Z6496,Z1852,Z1852⟩,⟨(R u113 Z2744 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨(R Z1075 u87 87),(R Z5647 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2141 42),Z6819,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3247 63),Z7583,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z459,(R Z4716 u60 60),Z459,Z459⟩,⟨Z1370,Z5807,Z1370,Z1370⟩,⟨Z2328,Z6971,Z2328,Z2328⟩,⟨Z3491,(R (R Z7714 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z617,(R Z4920 u62 62),Z617,Z617⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z7102,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3765,Z7837,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z750 79),(R Z5142 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R (R Z6575 u40 40) u104 104),Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z7244,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4174,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z5186 u62 62),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1934,Z6656,Z1934,Z1934⟩,⟨(R u127 Z3061 127),Z7281,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4544 u96 96) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z5711 u96 96),Z1155,Z1155⟩,⟨Z2218,Z6853,Z2218,Z2218⟩,⟨(R u127 Z3291 127),Z7639,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4759 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,Z5954,Z1464,Z1464⟩,⟨Z2376,Z7011,Z2376,Z2376⟩,⟨Z3591,(R (R Z7750 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z690,(R (R Z5011 u62 62) u96 96),Z690,Z690⟩,⟨Z1788,(R (R Z6268 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z7142,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1975,Z6739,Z1975,Z1975⟩,⟨(R u63 Z3140 63),Z7354,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z291,(R Z4588 u62 62),Z291,Z291⟩,⟨(R u26 Z1291 26),(R Z5743 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2251,Z6884,Z2251,Z2251⟩,⟨Z3353,Z7663,Z3353,Z3353⟩⟩,⟨⟨Z585,(R (R Z4848 u62 62) u72 72),Z585,Z585⟩,⟨Z1496,Z6030,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7038,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3639,(R (R Z7779 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z712,(R Z5046 u62 62),Z712,Z712⟩,⟨Z1821,Z6428,Z1821,Z1821⟩,⟨(R u84 Z2693 84),(R (R Z7181 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5594,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2121,Z6784,Z2121,Z2121⟩,⟨(R Z3224 u122 122),(R (R Z7446 u40 40) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z406,(R Z4690 u62 62),Z406,Z406⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5778 u62 62),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R Z2290 u106 106),Z6913,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3451,(R (R Z7690 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z605,(R (R Z4900 u62 62) u72 72),Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6102,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2501 u104 104),Z7069,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3719,(R (R Z7819 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z732 15),(R Z5116 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1860,Z6522,Z1860,Z1860⟩,⟨Z2756,Z7225,Z2756,Z2756⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4506 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5652 u60 60) u62 62),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6826,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u127 Z3251 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z4724 u60 60) u120 120),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1388,(R Z5812 u60 60),Z1388,Z1388⟩,⟨Z2342,Z6982,Z2342,Z2342⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4964 u60 60) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z7108,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3774⟩,⟨⟨(R u79 Z754 79),(R (R Z5146 u60 60) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,(R (R Z6604 u40 40) u104 104),Z1901,Z1901⟩,⟨(R (R Z2883 u24 24) u40 40),Z7251,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z4113 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4181 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5190 u60 60) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z6714,Z1944,Z1944⟩,⟨Z3107,Z7287,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4549 u62 62) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5716 u62 62) u96 96),Z1247,Z1247⟩,⟨Z2235,(R (R Z6863 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3317,(R (R Z7645 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4801 u72 72) u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,Z5970,Z1470,Z1470⟩,⟨Z2383,(R (R Z7017 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3596,Z7755,Z3596,Z3596⟩⟩,⟨⟨Z694,(R Z5018 u120 120),Z694,Z694⟩,⟨Z1798,(R (R Z6322 u40 40) u104 104),Z1798,Z1798⟩,⟨(R u113 Z2633 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z953 84),(R (R Z5472 u62 62) u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2002 u40 40),Z6745,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3154 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4616 u60 60),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z5748 u60 60) u96 96),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2260,Z6893,Z2260,Z2260⟩,⟨Z3375,(R (R Z7669 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z589,(R (R (R Z4856 u72 72) u96 96) u120 120),Z589,Z589⟩,⟨(R u26 Z1501 26),Z6058,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3649,Z7788,Z3649,Z3649⟩⟩,⟨⟨Z716,(R Z5053 u62 62),Z716,Z716⟩,⟨Z1828,Z6450,Z1828,Z1828⟩,⟨(R u49 Z2718 49),Z7192,(R u49 Z2718 49),(R u49 Z2718 49)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4460 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z5605 u96 96) u120 120),Z1023,Z1023⟩,⟨(R Z2131 u106 106),Z6807,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3228 u122 122),(R (R Z7471 u40 40) u104 104),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4700 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5784 u60 60),Z1343,Z1343⟩,⟨Z2295,Z6921,Z2295,Z2295⟩,⟨Z3456,Z7695,Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4910 u96 96),Z609,Z609⟩,⟨(R Z1627 u24 24),Z6120,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2505 u104 104),Z7079,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3756,(R (R Z7824 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z742 79),(R Z5127 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),(R (R Z6542 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2789 86),Z7232,(R u86 Z2789 86),(R u86 Z2789 86)⟩,(R Z4064 u87 87)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4515 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5659 u96 96),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u42 Z2151 42),Z6834,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3255 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4732 u60 60) u62 62),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1393,(R (R Z5816 u60 60) u62 62),Z1393,Z1393⟩,⟨Z2347,Z6990,Z2347,Z2347⟩,⟨Z3519,Z7735,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z646 79),Z4987,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u50 50),Z6202,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2568 113),Z7118,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3799⟩,⟨⟨(R u15 Z760 15),(R Z5154 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R (R Z6632 u40 40) u104 104),Z1913,Z1913⟩,⟨(R u113 Z2955 113),Z7255,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4118 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4186 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5442 u62 62) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1958,(R (R Z6724 u40 40) u104 104),Z1958,Z1958⟩,⟨(R Z3118 u122 122),Z7321,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1280,(R Z5721 u96 96),Z1280,Z1280⟩,⟨Z2240,(R (R Z6867 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3321,Z7649,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6000,Z1479,Z1479⟩,⟨Z2390,Z7022,Z2390,Z2390⟩,⟨Z3616,Z7760,Z3616,Z3616⟩⟩,⟨⟨Z702,Z5024,Z702,Z702⟩,⟨Z1810,Z6342,Z1810,Z1810⟩,⟨Z2647,Z7158,Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4364 u60 60) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5498 u62 62) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2022,Z6754,Z2022,Z2022⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4646 u62 62),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),(R (R (R Z5752 u60 60) u62 62) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2276,Z6897,Z2276,Z2276⟩,⟨Z3393,Z7674,Z3393,Z3393⟩⟩,⟨⟨Z594,(R (R Z4866 u60 60) u72 72),Z594,Z594⟩,⟨(R u86 Z1534 86),Z6070,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2475 u40 40),Z7048,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3670,(R (R Z7799 u40 40) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z720,(R Z5090 u87 87),Z720,Z720⟩,⟨Z1838,(R (R Z6468 u40 40) u104 104),Z1838,Z1838⟩,⟨(R u113 Z2732 113),Z7215,(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4472 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z5616 u62 62),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2137 42),Z6813,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3235 63),Z7574,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4708 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,(R (R Z5788 u60 60) u62 62),Z1361,Z1361⟩,⟨Z2319,Z6961,Z2319,Z2319⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩,⟨⟨Z613,Z4916,Z613,Z613⟩,⟨(R Z1631 u24 24),(R (R Z6142 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z7097,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3761,(R (R Z7830 u40 40) u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z746 79),(R Z5136 u60 60),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z6552,Z1871,Z1871⟩,⟨(R Z2800 u120 120),Z7236,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z4084⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4520 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5663,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u58 (R u42 Z2155 42) 58),(R (R Z6841 u40 40) u104 104),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u127 Z3259 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4742 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1400,(R Z5858 u60 60),Z1400,Z1400⟩,⟨Z2352,Z6995,Z2352,Z2352⟩,⟨Z3538,Z7739,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z657 79),(R Z5000 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1757,Z6212,Z1757,Z1757⟩,⟨(R u113 Z2577 113),Z7129,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3813⟩,⟨⟨(R u15 Z764 15),Z5159,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,(R (R Z6639 u40 40) u104 104),Z1922,Z1922⟩,⟨Z3018,Z7262,Z3018,Z3018⟩,(R Z4146 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28500 ok28500)
