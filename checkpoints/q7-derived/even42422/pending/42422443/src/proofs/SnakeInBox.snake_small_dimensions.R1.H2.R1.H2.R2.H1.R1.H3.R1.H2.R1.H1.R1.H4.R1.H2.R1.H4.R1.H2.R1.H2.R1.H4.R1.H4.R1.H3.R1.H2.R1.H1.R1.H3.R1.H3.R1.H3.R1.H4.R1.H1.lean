import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s26331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8117504250012521594950) (lf 57349)) (node (lf 1564827) (lf 136350381572208) (lf 1564827) (lf 1564827)) (node (lf 8389107741) (lf 954863183003811894) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061863) (lf 9297915701458217795608) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982089117834) (lf 116555749523540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 7453313345080875483148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417976457) (lf 783715955561054232) (lf 88520417976457) (lf 88520417976457)) (node (lf 855780147877691534) (lf 7822239228152575868956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440272) (lf 1004410478975811604) (lf 14027440272) (lf 14027440272)) (node (lf 8121147447) (lf 9002893903664964468772) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 1135014320159031342) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 100617327796375) (lf 1116985074618302504) (lf 100617327796375) (lf 100617327796375)) (node (lf 136353804877976) (lf 891817741928415288) (lf 136353804877976) (lf 136353804877976)) (node (lf 1139548161054703836) (lf 936856480001851440) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 7084306408210998558736) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 954865382027067450) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 7305739390291907379208) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 12416524425) (lf 9297978751853001097240) (lf 12416524425) (lf 12416524425)) (node (lf 59929625501773) (lf 115461539487826) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943823) (lf 738671706776043540) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 954848888547278876) (lf 4362477585) (lf 4362477585)) (node (lf 8929188018558074372242) (lf 945860936114782244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693419988264583224) (lf 936839987327270950) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6107127819) (lf 927843788759089210) (lf 6107127819) (lf 6107127819)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 1004413780731969604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 1098993765584617520) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 864770300809052176) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 954868681635692608) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8707800026287440527368) (lf 6912794663) (lf 6912794663))) (node (node (lf 702640716170477700) (lf 3473789) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 981868287690899480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967751) (lf 1004411577682149384) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 747687701318516772) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 927848736896958504) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 1134992876326617116) (lf 12550824083) (lf 12550824083)) (node (lf 16443416787) (lf 990896932791222314) (lf 16443416787) (lf 16443416787)) (node (lf 8255135803) (lf 7231925411090868355114) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 981891934036115520) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526425) (lf 9150449847353957941294) (lf 12953526425) (lf 12953526425)) (node (lf 53332555702301) (lf 1004417079669555274) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 9002893914660080746552) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 7084252369413516525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 119853210615884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882600) (lf 6789167508031340363788) (lf 16644882600) (lf 16644882600))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 7315267597) (lf 7084306414808068325404) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192783) (lf 1004413776973873164) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681428) (lf 936838887815643172) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 101167016476820) (lf 837761896110571560) (lf 101167016476820) (lf 101167016476820)) (node (lf 1761367) (lf 122610311200816) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 891813885987192880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084556) (lf 113260637323342) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001260109995) (lf 9297996782744185028662) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 6789032397843495747592) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 990902974870536252) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 8117513262709334491216) (lf 1106053)) (node (lf 1826967) (lf 6420151563962208682000) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 1116992771199860790) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8707628889501600137224) (lf 1925351) (lf 1925351))) (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 783709903146827800) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 1135023662652325972) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554371817700) (lf 936825693676208140) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 720655664502898824) (lf 864780748853870616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 837755297698627612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 1062954525352886292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 107214598144054) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 954855486422417448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 945860937456959544) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 1098986069003108400) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 9150341744470226436112) (lf 10805813393) (lf 10805813393)) (node (lf 140750441922744) (lf 1135009369001033786) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 9002839845076273135624) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 3154468875) (lf 9150422813661565763608) (lf 3154468875) (lf 3154468875)) (node (lf 51132458639373) (lf 1004384089891045384) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 936830091722620948) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 85769423781916) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 1098983323445657636) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 7674674288259443916838) (lf 2040055) (lf 2040055))) (node (node (lf 12550643867) (lf 107214866743354) (lf 12550643867) (lf 12550643867)) (node (lf 11511308765289750265880) (lf 819750796135940142) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057755) (lf 1004423676336767044) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 828760191998033970) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 6778331173) (lf 79171280273424) (lf 6778331173) (lf 6778331173)) (node (lf 116561454579844) (lf 1116998268757999680) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892519) (lf 7231790286609372577804) (lf 1892519) (lf 1892519))) (node (node (lf 85771571798148) (lf 3383707) (lf 85771571798148) (lf 85771571798148)) (node (lf 7315267627) (lf 1134990677303197720) (lf 7315267627) (lf 7315267627)) (node (lf 8191291231262545068174) (lf 1098983321566609416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 8707610890496253411364) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537345173) (lf 92369916264488) (lf 10537345173) (lf 10537345173)) (node (lf 133603213598867) (lf 7822203205952626606120) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 105015708942384) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 107215269527616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622809) (lf 954858784957300782) (lf 16711622809) (lf 16711622809)) (node (lf 68725718491165) (lf 1062972121162809418) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018049) (lf 8707773031077955321912) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 702645112269930520) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436399625) (lf 138546787385420) (lf 5436399625) (lf 5436399625)) (node (lf 16040960235) (lf 828739301008605196) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 927848735286345744) (lf 1187857) (lf 1187857)) (node (lf 7315365901) (lf 756690505747988508) (lf 7315365901) (lf 7315365901)) (node (lf 7583965261) (lf 1062954524816015372) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 828752495416639524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 954858784151683107) (lf 12282159251) (lf 12282159251)) (node (lf 134152365310100) (lf 864783492532666408) (lf 134152365310100) (lf 134152365310100)) (node (lf 14430134471) (lf 860288695843356722) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792886373586534460) (lf 1062950674377408560) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 116554675683363) (lf 270351) (lf 270351)) (node (lf 1126004372998078618) (lf 864791190456238134) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 666607514862911496) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 1062964968028782652) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 9150269686876188377104) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 7822284280641524072506) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 891787497708060680) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 10920724719606218129416) (lf 9150368770466037219352) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928551710789) (lf 136347495825504) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554371817700) (lf 8117450174931155845132) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233928) (lf 89620399128600) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7583703087) (lf 9297996768450533867548) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 860288694903832612) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 8707854084876131860516) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393365) (lf 107214598307894) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 963862685677174824) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 107764957872188) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 990902974870536240) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 783705507516235792) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 105559559340096) (lf 1597507) (lf 1597507)) (node (lf 1876133) (lf 7674728314962298044424) (lf 1876133) (lf 1876133))) (node (node (lf 5167489035) (lf 3449251) (lf 5167489035) (lf 5167489035)) (node (lf 102816082649227) (lf 7822284261949826400280) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827939109294114947084) (lf 105012487651336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510795824) (lf 1098959680723877908) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 8043735265026314502172) (lf 32439284424723) (lf 32439284424723)) (node (lf 46734814781461) (lf 1004417077253636134) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 8707800042780114944038) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627467) (lf 1135014320964337722) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 7084387489496965791790) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 1099000917779185732) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 945857082320977976) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 1026913085091496068) (lf 927820695592353808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 738667307924226060) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 878287698908119056) (lf 3154239499) (lf 3154239499)) (node (lf 4093992973) (lf 954846691403137048) (lf 4093992973) (lf 4093992973)) (node (lf 1712209) (lf 860280996711710732) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 7231889378995314442276) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 1116999921246863400) (lf 10537312389) (lf 10537312389)) (node (lf 16443187379) (lf 819747496258879528) (lf 16443187379) (lf 16443187379)) (node (lf 16443416773) (lf 108864469516336) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 1062942977796046890) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 113262784528460) (lf 121506572230805) (lf 121506572230805)) (node (lf 9150449853405433495704) (lf 95665028595758) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 139103053717661) (lf 990907379560972370) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 9002956965054864048184) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 3473751) (lf 2751602697) (lf 2751602697)) (node (lf 8486322024707362447522) (lf 7084306412609045069848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 954876377143345230) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 936825693676109836) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 89619862126608) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 26941189349415) (lf 6715398554930970476572) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 1004392886789505044) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028053) (lf 891802890870947876) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 14429905047) (lf 14429905047)) (node (lf 30239992635415) (lf 864783493874843688) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1004411580500721714) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 111055640952880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572614215221262) (lf 117658683834454) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 954863182198439990) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 6789140484234552836104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408153) (lf 8707773037675025088580) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 702640711807500304) (lf 6509830173) (lf 6509830173)) (node (lf 35738222010401) (lf 9298023806540972556346) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990819) (lf 1062924286098276360) (lf 1990819) (lf 1990819))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12416524455) (lf 7822239225953552613400) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710733) (lf 105014367084580) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 8117477196528920117260) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 878294296783290396) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688721) (lf 864776897878818844) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092909203) (lf 891817740586237988) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 7231889380094826070054) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 1116985074618466344) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 122610311200828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1062963868517138480) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 7084387473004291375120) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 927847082797678656) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 837765199679471754) (lf 9298023787849274884120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 105012487749640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1062930883168141332) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 878304193193394216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 9298113862040845713436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 860288695306485802) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 891806189405732906) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 927848738507571264) (lf 33537051025429) (lf 33537051025429)) (node (lf 101717107875993) (lf 864786791067549742) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555767885) (lf 1004423676470984774) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 7674728341350577111096) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 56628540153895) (lf 1134986279256981520) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 116554675683404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882660) (lf 8707601870102859120652) (lf 16644882660) (lf 16644882660))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 11745239183) (lf 11745239183)) (node (lf 3288637453) (lf 83570400690200) (lf 3288637453) (lf 3288637453)) (node (lf 44535523155985) (lf 882810539720867852) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 828752495148138532) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 9150404808059149271080) (lf 12416491669) (lf 12416491669)) (node (lf 121510330671253) (lf 122609505796144) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 828760191729549360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 138551552344140) (lf 121506840682637) (lf 121506840682637)) (node (lf 67623924949035) (lf 7084387493895012302902) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 1099008064269221996) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3211529) (lf 990899676335603772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 7895963151853741735960) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 1135020364117442638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 8707664920497642422284) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849055752) (lf 1116999919636250640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 91277957943850287122169870) (lf 783712104586002460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 860288693830090772) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549861) (lf 7453367401470543560740) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 107214061568046) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 954855485617045544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711852185) (lf 990896933328093234) (lf 16711852185) (lf 16711852185)) (node (lf 9445872513900345131228) (lf 129749620326448) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 10939662432) (lf 1564833) (lf 1564833)) (node (lf 68723570860061) (lf 1116992771199696950) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 6272640657369000624136) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 9003074065242245660740) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 8117504252211544850506) (lf 155653)) (node (lf 1826971) (lf 136352529055856) (lf 1826971) (lf 1826971)) (node (lf 1564735) (lf 954863184077553718) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 765686706665242632) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 6715398552731947221016) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 1117009263874277460) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 8707691942095406694412) (lf 8389533805) (lf 8389533805))) (node (node (lf 114908697043081) (lf 878297595049787416) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071961176664260774) (lf 9150404801462079504412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027440272) (lf 891817739512496148) (lf 14027440272) (lf 14027440272)) (node (lf 7986798647) (lf 8707755005684329529380) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 878304194132918326) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 1134999473396219944) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644751512) (lf 1004411580903374904) (lf 16644751512) (lf 16644751512)) (node (lf 1153060609204256988) (lf 945863679390810160) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 6509830161) (lf 7822176171160722800656) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268288176160) (lf 9150539925943575281722) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 7674674271766769500168) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 7084387477402337886232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132727140365) (lf 860264503768612872) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 8707601874500905631764) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 12013707411) (lf 12013707411)) (node (lf 7583834161) (lf 963856087936237596) (lf 7583834161) (lf 7583834161)) (node (lf 8929206032956583854226) (lf 990896932388569124) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756623416) (lf 1062940778772693030) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 7084369475098456277038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 1004417079266902084) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1062970465587003440) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 9150449830861283524624) (lf 1466531) (lf 1466531)) (node (lf 5704884293) (lf 9150539929242110165056) (lf 5704884293) (lf 5704884293)) (node (lf 1958119) (lf 8117513223126915891208) (lf 1958119) (lf 1958119))) (node (node (lf 79174300680324) (lf 3506557) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288686629) (lf 83569326784536) (lf 3288686629) (lf 3288686629)) (node (lf 131405532717255) (lf 1004417075240370184) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 6789149506826970382372) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 954870334661230632) (lf 10537312403) (lf 10537312403)) (node (lf 16308986035) (lf 1134992876326748188) (lf 16308986035) (lf 16308986035)) (node (lf 14295916693) (lf 1062954526829281322) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 7305712387385840779306) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 105564055797824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 945866985240674378) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 7453376419664914595896) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 702645109854011416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 1135026961187029068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16644866216) (lf 765688906493804556) (lf 16644866216) (lf 16644866216))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 13892706439) (lf 13892706439)) (node (lf 4093943821) (lf 756690504405811228) (lf 4093943821) (lf 4093943821)) (node (lf 53331750412305) (lf 1004417075508805644) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 1062939679261065252) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 95668450983982) (lf 10268893319) (lf 10268893319)) (node (lf 134152768077988) (lf 837761897184313384) (lf 134152768077988) (lf 134152768077988)) (node (lf 12618104422856248672326) (lf 129755190755376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658288700) (lf 936849882931986480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990878240020267148) (lf 113262784806990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 138001260109979) (lf 864791189114060854) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 7231754255613330292744) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 1062960569982206012) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 9003002014245277368400) (lf 1138821)) (node (lf 1564815) (lf 6715299469142098378768) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 1116992771199991862) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 828737101985349640) (lf 1990887) (lf 1990887))) (node (node (lf 756688309476966532) (lf 3539297) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31338833158153) (lf 7822203197156533583896) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162635) (lf 117655261151318) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554371817700) (lf 1062926485121630220) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7674566190327676371080) (lf 89620398833688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288719401) (lf 7822257242551085383708) (lf 3288719401) (lf 3288719401)) (node (lf 102158438002440724053245970) (lf 860280998322323492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 8117513238520078680100) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 927848737836482614) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925142) (lf 954855487496159272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 990896933730746424) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 936857579513495600) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 2483101701) (lf 2483101701)) (node (lf 12953329821) (lf 9297915697060171284496) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231119008) (lf 1135009369001164858) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941733) (lf 1062924286098374664) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 9297996766251510611992) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 860277697908342792) (lf 59928551661581) (lf 59928551661581)) (node (lf 1076488969238724782) (lf 945837291111579668) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 107212853477404) (lf 12013756563) (lf 12013756563)) (node (lf 62125695639569) (lf 1116978477548535836) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045651) (lf 860280998456541222) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130745) (lf 8707691956389057855526) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 102265521045562) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 819750797209681966) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 1062957277017636932) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 7674728338052042227762) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 79172354015248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125357547602052) (lf 1135012667535917120) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 7453151215494289850380) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 4093992997) (lf 927825092565123096) (lf 4093992997) (lf 4093992997)) (node (lf 8781650092566125297806) (lf 1099000913752653832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 765702099828031524) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 107213658783784) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929061901273685835922) (lf 783718700582027304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804037) (lf 12818284592) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 882798990016872490) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 1116998271643877440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288604825) (lf 954858786031042606) (lf 106115288604825) (lf 106115288604825)) (node (lf 139103053766869) (lf 1004418179583852624) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304157634752) (lf 8117504242315940200504) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 2751537159) (lf 3342675) (lf 2751537159) (lf 2751537159)) (node (lf 127005875314855) (lf 9150287705672744402968) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 136347495825484) (lf 5436383241) (lf 5436383241)) (node (lf 16846266603) (lf 76969840869388) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 954870333050617872) (lf 26939175854093) (lf 26939175854093)) (node (lf 11068532865974057385996) (lf 756690506821730332) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 5436448785) (lf 1062972117002059788) (lf 5436448785) (lf 5436448785)) (node (lf 16712114419) (lf 7674674287159932289060) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 954858789453594670) (lf 14429642899) (lf 14429642899)) (node (lf 134152767963284) (lf 7600923341861002149928) (lf 134152767963284) (lf 134152767963284)) (node (lf 14430134423) (lf 105015306321970) (lf 14430134423) (lf 14430134423)) (node (lf 139105067245805) (lf 1098979471933243440) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 116554675683395) (lf 221207) (lf 221207)) (node (lf 1126004372998013082) (lf 864791191529979958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450695248) (lf 6125057697579801018376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293461) (lf 1062970465587003452) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 6198808649475800924176) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 864793389479493690) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 909801896485978120) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 92919941079177) (lf 6863008534118911098904) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 138546787516512) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913375460) (lf 8707745985290935238668) (lf 16913375460) (lf 16913375460))) (node (node (lf 936836693155217544) (lf 107212585173016) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62125695688745) (lf 864776895462899740) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605361361107) (lf 105014366797860) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 9003001990056021557284) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780617) (lf 100066497790006) (lf 10805780617) (lf 10805780617)) (node (lf 35737953558569) (lf 981877084186689576) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 122608700391484) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 1062960569982206000) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 9297942718657935556624) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 565315) (lf 105560633081920) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 7748515291257270468616) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946296333) (lf 3506553) (lf 1946296333) (lf 1946296333)) (node (lf 129205167055019) (lf 864774697781821464) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114897932) (lf 122604673695752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991998988336) (lf 7231952420594004721684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 63225878470707) (lf 954848889352650780) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 1062954526560845862) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105593) (lf 828755793683021866) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 105564055633984) (lf 14698111115) (lf 14698111115)) (node (lf 106115288719529) (lf 7822257252446690033710) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605901) (lf 1004413780866187334) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 1062950674377441336) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 954842292282884112) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 113256140750924) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 5301985295) (lf 5301985295)) (node (lf 7315365931) (lf 9150539907251877609496) (lf 7315365931) (lf 7315365931)) (node (lf 5436465229) (lf 105012756086796) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 7305676355290286866468) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 1134999476013858856) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013838485) (lf 7822239234749645635624) (lf 12013838485) (lf 12013838485)) (node (lf 14295802005) (lf 122608834625584) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 8707746001783609655338) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 119859854393420) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 1116988373153349678) (lf 1531963) (lf 1531963)) (node (lf 138553297944788) (lf 1062964973599031378) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293443) (lf 8707854095871248138296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 2751668233) (lf 2751668233)) (node (lf 8486285992611741450374) (lf 756688305382555672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 954876378217087054) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 990868890009862156) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429028706310520840) (lf 107212048171024) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096337) (lf 860280997248581652) (lf 7584096337) (lf 7584096337)) (node (lf 16980582645) (lf 909817289648865316) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026202252887867526) (lf 981891932828155950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633258023) (lf 864783494948585512) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711868629) (lf 1004417078058942514) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719069) (lf 114354578489392) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 117660831318102) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 963870381587398710) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 738665109706276872) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3424537) (lf 8117504248913009967172) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 702640714223419408) (lf 2214797329) (lf 2214797329)) (node (lf 35737953509409) (lf 954865381221695546) (lf 35737953509409) (lf 35737953509409)) (node (lf 8929278100447367282850) (lf 1098953083654111240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 819738701508034584) (lf 11342766217) (lf 11342766217)) (node (lf 51132727140421) (lf 105014769737770) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 8707773006888699510796) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 783715955829489692) (lf 3422773267) (lf 3422773267)) (node (lf 4362477609) (lf 9150449837458353291292) (lf 4362477609) (lf 4362477609)) (node (lf 133605361344659) (lf 1004411579561197604) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 7305676356389798494246) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 66524279136297) (lf 1134999473396383784) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 129755190755388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1098992666072973360) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 9297996761853464100880) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 927847083871420480) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 7453376393276635529224) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3375485) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 927825091357147160) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 74773166522376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 7453367392674450538516) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 864783498371137576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 981870487116922908) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 105014769451050) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 936842186350526506) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537319477269) (lf 954870336271843392) (lf 33537319477269) (lf 33537319477269)) (node (lf 136901614297257) (lf 7822284274044454305838) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 1062972120894373958) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 7748515317645549535288) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 30239724199943) (lf 6198808653873847435288) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393151111) (lf 116555749425228) (lf 118211393151111) (lf 118211393151111)) (node (lf 136354878750888) (lf 747674507984289804) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 13892722831) (lf 13892722831)) (node (lf 7315267621) (lf 1116976278525444120) (lf 7315267621) (lf 7315267621)) (node (lf 6510223439) (lf 1004410478438940684) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 90163980402724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 837765199141748782) (lf 3691192343) (lf 3691192343)) (node (lf 16443187365) (lf 9297978760649094119464) (lf 16443187365) (lf 16443187365)) (node (lf 134705007206549) (lf 115461539381296) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 936846584397054000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 963883583041880142) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 837769591349788726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297895580) (lf 6124949611188743929864) (lf 138553297895580) (lf 138553297895580)) (node (lf 3293449) (lf 1062957271447273532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3490139) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 756688306724732952) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 963886874932985940) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 828739301277106188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 1135014318145765392) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 9297942725255005323292) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712334) (lf 1004403881905946644) (lf 1712334) (lf 1712334)) (node (lf 16980549845) (lf 7748515306650433257508) (lf 16980549845) (lf 16980549845))) (node (node (lf 84626873552489231146975240) (lf 1116988376039227438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107957927) (lf 981877083783921704) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644751572) (lf 105015708975160) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609606975724) (lf 134148203708464) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826977) (lf 13087146080) (lf 1826977) (lf 1826977)) (node (lf 4362575901) (lf 1135007169977614390) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 747672308155727880) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7674755370644922777670) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 8707800062571324244042) (lf 155655)) (node (lf 1237135) (lf 138551552344176) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 9150539923744552026166) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 6567806576947399835656) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 6862972505321892069400) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 1135023662652194900) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194637) (lf 882782497342455820) (lf 7584194637) (lf 7584194637))) (node (node (lf 114909770817677) (lf 878301993096364056) (lf 114909770817677) (lf 114909770817677)) (node (lf 1071961176664260750) (lf 9297978754052024352796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712272) (lf 1004411578487455764) (lf 1712272) (lf 1712272)) (node (lf 7986667575) (lf 8117477209723059650596) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 864791194952532022) (lf 10268893333) (lf 10268893333)) (node (lf 135801968320663) (lf 927833888658145320) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644735128) (lf 936853738202202168) (lf 16644735128) (lf 16644735128)) (node (lf 1056891) (lf 990899676335603760) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 756683908678221840) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268019740704) (lf 9298113878533520130106) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 7748461248061741924360) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 837753098675372056) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1004379691844468744) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 828743699055116308) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 981870486714155036) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056095482002) (lf 1004423674189283364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756607032) (lf 828753594928267302) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 819750794793762862) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 1004418178778546244) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 1098999263142838320) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 9298023783451228373008) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9298113881832055013440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023655) (lf 9002956938666584981512) (lf 2023655) (lf 2023655))) (node (node (lf 85771571798154) (lf 3539325) (lf 85771571798154) (lf 85771571798154)) (node (lf 4094042155) (lf 83570400526360) (lf 4094042155) (lf 4094042155)) (node (lf 113813078204559) (lf 945860934235734024) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 747687702123823140) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 963877533915988008) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 9298275991627431346204) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206611) (lf 1098983323848310826) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599019) (lf 828755793951522858) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 107215269396544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416524441) (lf 954858784151928878) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556749) (lf 990902981514461258) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 7748524324844804292664) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 7822122132363240767512) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436399685) (lf 7516979276) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 107212048007184) (lf 13892968591) (lf 13892968591)) (node (lf 7315365925) (lf 7822176177757792567324) (lf 7315365925) (lf 7315365925)) (node (lf 62127843434513) (lf 945860934504169484) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 1098968476816900132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 107214061273134) (lf 12282175639) (lf 12282175639)) (node (lf 134152768077972) (lf 9150422822457658785832) (lf 134152768077972) (lf 134152768077972)) (node (lf 12618104422856248672278) (lf 134153237332016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 945857082320945200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489035404) (lf 1117005970372755534) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 855786745484361882) (lf 7600923349557583544374) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827035) (lf 7453115184498247565320) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 990906273405468732) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 7084234350616960499728) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 1135007169977909302) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 74770817613832) (lf 1892547) (lf 1892547))) (node (node (lf 756688309946753158) (lf 3162467) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 31339370061833) (lf 783709904489005080) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921869) (lf 119854284406874) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906717924) (lf 7453367388276404027404) (lf 15906717924) (lf 15906717924))) (node (node (lf 936828446616682632) (lf 927848735823216664) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477615) (lf 837755300114546716) (lf 4362477615) (lf 4362477615)) (node (lf 102158438020455122562727954) (lf 105014366699556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 8707809048879858073636) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094446217) (lf 981891933365026870) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 9150539916047970631720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1062954527768805432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1062958370958917680) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 7084333429808762830864) (lf 10805780625) (lf 10805780625)) (node (lf 140750441922720) (lf 927847081589702720) (lf 140750441922720) (lf 140750441922720)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 3959775243) (lf 864774696439644184) (lf 3959775243) (lf 3959775243)) (node (lf 59929625468941) (lf 1004392885984198664) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722499121) (lf 990873288056373268) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 107212853608476) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 1134992876326453276) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995624981) (lf 105014500917286) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 1062940778772791334) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 107214866874426) (lf 12550627475) (lf 12550627475)) (node (lf 12416639145) (lf 9150404811357684154414) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294605) (lf 1062972120760156228) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 882806686598266936) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 11342749829) (lf 7822347307946563190800) (lf 11342749829) (lf 11342749829)) (node (lf 1026937276495052932) (lf 1116998268758130752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 95668450910254) (lf 3154255887) (lf 3154255887)) (node (lf 2885984269) (lf 927825093638864920) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125265038) (lf 860268902083624972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 6789167521225479897124) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876933) (lf 92369916395560) (lf 10268876933) (lf 10268876933)) (node (lf 12416606373) (lf 783718701655769128) (lf 12416606373) (lf 12416606373)) (node (lf 16443482325) (lf 107764957872176) (lf 16443482325) (lf 16443482325)) (node (lf 16846315707) (lf 891806189405831210) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 1135012670153392192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136902151184553) (lf 9150539919346505515054) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733455517) (lf 1062972121565462608) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 8707800052675719594040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 9297861658262689251352) (lf 100617059360903) (lf 100617059360903)) (node (lf 180325276237832) (lf 138546787516492) (lf 180325276237832) (lf 180325276237832)) (node (lf 15906726091) (lf 882782497342357516) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 963877532305375248) (lf 26939175854089) (lf 26939175854089)) (node (lf 11068532865974057336844) (lf 9150341751067296202780) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 62128917192781) (lf 1098983321835044876) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549875) (lf 8707691955289546227748) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 954858784151855150) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 7822284270745919422504) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 882810542271004722) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 107756703416368) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 116561319690324) (lf 221199) (lf 221199)) (node (lf 9224227823600260169882) (lf 9150449851752004452406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 6272631650169745866760) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 7674755369545411149892) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 6420169578360718196752) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 864793390553235514) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 936823494652854280) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3285391) (lf 5033287691) (lf 5033287691)) (node (lf 11342766245) (lf 7084369463003828371480) (lf 11342766245) (lf 11342766245)) (node (lf 59929625469003) (lf 1135043453861691504) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1134996726496591896) (lf 1204243) (lf 1204243)) (node (lf 35737416622097) (lf 7822284264148849655836) (lf 35737416622097) (lf 35737416622097)) (node (lf 133604958691475) (lf 882810541331480612) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781943) (lf 9003074047650059616292) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 107214598438966) (lf 12416393353) (lf 12416393353)) (node (lf 35737953558553) (lf 9298140890235679752232) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 115461539381308) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 945870276460675120) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3309881) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 7084369458605781860368) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 1116998268757835840) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 8117450172732132589576) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204361715851) (lf 864774698855563288) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 860288693024784392) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323012656) (lf 7748461254658811691028) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10182728842672787832836) (lf 783718705078321192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11289920815357227327522) (lf 954848890426392604) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045637) (lf 105014769352746) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018041) (lf 93462515286058) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698373275) (lf 107215269232704) (lf 14698373275) (lf 14698373275)) (node (lf 106115288719513) (lf 9150422825756193669166) (lf 106115288719513) (lf 106115288719513)) (node (lf 51133398229021) (lf 945864786217418822) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 7305793459875714990136) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 954842293356625936) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912860231) (lf 113257214492748) (lf 6912860231) (lf 6912860231)) (node (lf 16711999657) (lf 738667308729532428) (lf 16711999657) (lf 16711999657))) (node (node (lf 9731956875) (lf 878294295977984016) (lf 9731956875) (lf 9731956875)) (node (lf 7315218445) (lf 9298113859841822457880) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412365) (lf 860288693293219852) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 7674611236765148987428) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 1135014319756378152) (lf 14295474325) (lf 14295474325)) (node (lf 16443138213) (lf 819747497601056808) (lf 16443138213) (lf 16443138213)) (node (lf 16443416725) (lf 111063492804656) (lf 16443416725) (lf 16443416725)) (node (lf 9298289549712696230074) (lf 8707755008982864412714) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 13087014988) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064487979) (lf 1116988373153480750) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666338460) (lf 1098993770618060882) (lf 121510666338460) (lf 121510666338460)) (node (lf 3482023) (lf 9003002001051137835064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 7600815246673852039192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829040082955) (lf 113257214640206) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846250187) (lf 1062926485121531916) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 89619862257680) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 25841409253391) (lf 783712102170083356) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 105013292957716) (lf 6510223377) (lf 6510223377)) (node (lf 16712114405) (lf 936838887815741476) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 107214061436974) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 9150449844055423057960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150809) (lf 945860937054306354) (lf 14430150809) (lf 14430150809)) (node (lf 141304224653533) (lf 115454224334896) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1319063) (lf 1319063)) (node (lf 4094124061) (lf 100062001201206) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 7674584199774221926408) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 8707800059272789360708) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 9297861653864642740240) (lf 4362346521) (lf 4362346521)) (node (lf 70922862534705) (lf 1135009369000869946) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 828737102253850632) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 12416524453) (lf 819738702581776408) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162629) (lf 12818571312) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584210991) (lf 8707800028486463782924) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 5570453523) (lf 5570453523)) (node (lf 3288670225) (lf 9298023790048298139676) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 909832139095752740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756623476) (lf 828753594659766310) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 1116985074618597416) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 134153237332028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 990907372917112880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 7600923328666862616592) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7674755336560062316552) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 954846689524023320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912858300615) (lf 122604673794056) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 8707745989688981749780) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981046451145187332) (lf 107213658619944) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 9298140883638609985564) (lf 12282388627) (lf 12282388627)) (node (lf 14832804051) (lf 882810541734133802) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 1062942977795948586) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 963875884313002048) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297241) (lf 864786792409727022) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555767837) (lf 1098987173548294214) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 8117450199120411656248) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 6715317487938654404632) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442498) (lf 1117009263874179148) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15436906664) (lf 8707610877302113878028) (lf 15436906664) (lf 15436906664))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 4094042125) (lf 1116976278525575192) (lf 4094042125) (lf 4094042125)) (node (lf 7583965263) (lf 1004411577950584844) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 882795691481890852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 16443187349) (lf 7084387486198430908456) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 122609640030256) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329235005) (lf 101159096746032) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720662262378037388) (lf 113260637192270) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 94905178124558541550600218) (lf 7822257256844736544822) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 6272523563778688778248) (lf 794719) (lf 794719)) (node (lf 3457291) (lf 1062958370958917692) (lf 3457291) (lf 3457291)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 756688307798474776) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 981901273442500692) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 878287699444989976) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 7084369465202851627036) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027440272) (lf 105013293056020) (lf 14027440272) (lf 14027440272)) (node (lf 9298276040563618513108) (lf 8117450188125295378468) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330320810210796666888) (lf 1116999921649516590) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107957911) (lf 92365419806760) (lf 101717107957911) (lf 101717107957911)) (node (lf 14363033752) (lf 882806688410271800) (lf 14363033752) (lf 14363033752)) (node (lf 1153060609606975708) (lf 891820483057057840) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 136352529055840) (lf 1269911) (lf 1269911)) (node (lf 8389140541) (lf 927841585239539766) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707773038774536716358) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8707854105766852788298) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1135043456478969976) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 100063075106870) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 765686707470549000) (lf 1876131) (lf 1876131))) (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061861) (lf 7084333434206809341976) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 1117009263874408532) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 909804095509331980) (lf 8389501005) (lf 8389501005))) (node (node (lf 114909770817673) (lf 878304192119652376) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071961176664227982) (lf 7084387479601361141788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1004417076045676564) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 8707773020082839044132) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893321) (lf 878307492667850806) (lf 10268893321) (lf 10268893321)) (node (lf 7010591510958326464662) (lf 927833889731887144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1004417078461595704) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 1062957271447273520) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 756683909751963664) (lf 10805813401) (lf 10805813401)) (node (lf 106115624272032) (lf 102262098362426) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564517) (lf 8707691939896383438856) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 3959808043) (lf 7822257240352062128152) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468997) (lf 860268901815189512) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 882786895388868628) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 107212853313564) (lf 12013723795) (lf 12013723795)) (node (lf 35737416572945) (lf 85768350040092) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 1062954526426628132) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 7231952430489609371686) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 102265520914490) (lf 10537361547) (lf 10537361547)) (node (lf 11511056563710617518104) (lf 7822239238048180518958) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332555817037) (lf 990899682979577924) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023615) (lf 1099008059235991600) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 2751766533) (lf 954842291477512208) (lf 2751766533) (lf 2751766533)) (node (lf 125358554259650) (lf 105560633245760) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892551) (lf 9003001974662858768392) (lf 1892551) (lf 1892551))) (node (node (lf 85771370446980) (lf 3359103) (lf 85771370446980) (lf 85771370446980)) (node (lf 3288686605) (lf 1116976278525280280) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092566125297862) (lf 1004423672310235144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 7674593222366639472676) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657349) (lf 981891932425502760) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816619585683) (lf 7084333443002902364200) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 105015306240048) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 7231952432688632627242) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 105564055928896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622825) (lf 95665028431918) (lf 16711622825) (lf 16711622825)) (node (lf 51132995575837) (lf 1062960575552520266) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050817) (lf 9002902921859335503928) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 702645111196188696) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294601) (lf 136347495694412) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 8707628891700623392780) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315169293) (lf 8043537106642709839900) (lf 7315169293) (lf 7315169293)) (node (lf 6510223437) (lf 990896930777956364) (lf 6510223437) (lf 6510223437)) (node (lf 13724936103172250566740) (lf 801730897652367396) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429659287) (lf 927848737299611694) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476094877844) (lf 9297996775047603634216) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12618104422856248573974) (lf 134155384815664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852565098911132447113276) (lf 990893079265738800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270363) (lf 1135020368882270286) (lf 270363) (lf 270363)) (node (lf 1126004372998078634) (lf 7822284278442500816950) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827031) (lf 8707493781512778776584) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 1062963868517138492) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 684626313297985552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 864793388137316410) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 882780298319101960) (lf 1892515) (lf 1892515))) (node (node (lf 756688309946753156) (lf 3260771) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 10920724719606218145800) (lf 783709905562746904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458688581) (lf 1135026961187078234) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913375466) (lf 7674728317161321299980) (lf 16913375466) (lf 16913375466))) (node (node (lf 936836693155233932) (lf 107212585041944) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3288719377) (lf 9150422815860589019164) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 860285396368900132) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 9002956954059747770404) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876937) (lf 100066497658934) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 9298113868637915480104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1098983324787834936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 936859778536783920) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 7822203192758487072784) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231119008) (lf 954868679756578880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 7453367386077380771848) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 7181131819) (lf 7600923333064909127704) (lf 7181131819) (lf 7181131819)) (node (lf 100344827885064449117683724) (lf 860280996443275272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577380161132323242064) (lf 1062930883168043028) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 927827292662120476) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 105014501015590) (lf 64327135158341) (lf 64327135158341)) (node (lf 2040053) (lf 7674728331454972461094) (lf 2040053) (lf 2040053))) (node (node (lf 14698111123) (lf 1135009371618508858) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 9297978763947629002798) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605909) (lf 1098986074036666436) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 891813885987225656) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 15369314469) (lf 927820694518611984) (lf 15369314469) (lf 15369314469)) (node (lf 1026937276495052932) (lf 1135012667536048192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 6272631652368769122316) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 878285499884830736) (lf 5301739535) (lf 5301739535)) (node (lf 7315218469) (lf 954846690329395224) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 860277698176778252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 765702100633337892) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295441557) (lf 107213658914856) (lf 14295441557) (lf 14295441557)) (node (lf 12416606357) (lf 7084369471799921393704) (lf 12416606357) (lf 12416606357)) (node (lf 14832803989) (lf 122608700391472) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 936842186350624810) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 1135014321366990912) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184537) (lf 9298113871936450363438) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053766813) (lf 1099000918584492112) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260675) (lf 8117513249515194957880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 1677860873) (lf 1677860873)) (node (lf 6715398561535624495238) (lf 6715371531134182948888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 180325276221448) (lf 1135043453861691468) (lf 180325276221448) (lf 180325276221448)) (node (lf 15906726059) (lf 909804095509233676) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 981891930814890000) (lf 26939175837705) (lf 26939175837705)) (node (lf 1433647) (lf 9297915703657241051164) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 860277698713649172) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 882795691481989156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 963865988708352046) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796967) (lf 8043645199630836695080) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650839) (lf 1004410480989077554) (lf 16577650839) (lf 16577650839)) (node (lf 139105067180253) (lf 108856349261872) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 117660831187030) (lf 188431) (lf 188431)) (node (lf 4362575931) (lf 9298023804341949300790) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695200) (lf 738665108900970504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 8117477227315245695044) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 7084252365015470014480) (lf 4362346525) (lf 4362346525)) (node (lf 35738222010417) (lf 9150449853951027707962) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 945830694041813000) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335497) (lf 819738700165857304) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688525) (lf 105012756471820) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 7674755338759085572108) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 1135014318682636312) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 864776896805077020) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953375891) (lf 1004410480049553444) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 765703200144965670) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 1116999922186387510) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 92366493712424) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 120959097602108) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 990906273405468720) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 9150404794865009737744) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1135012667535753280) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 3187075) (lf 5167521805) (lf 5167521805)) (node (lf 129205167022219) (lf 9150449835259330035736) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139655) (lf 1004403881100640264) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188794928) (lf 9002839851673342902292) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10182981046451145187346) (lf 878301994170105896) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11289920813158002606098) (lf 9150539909450900865052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 860285396771553322) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039993) (lf 882798990016774186) (lf 2039993) (lf 2039993))) (node (node (lf 1286173) (lf 927847087293972544) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 9297996778346138517550) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 7453367412465659838520) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 30239321546759) (lf 79172354179088) (lf 30239321546759) (lf 30239321546759)) (node (lf 5302181895) (lf 981901273039798348) (lf 5302181895) (lf 5302181895)) (node (lf 16711983273) (lf 7674584201973245181964) (lf 16711983273) (lf 16711983273))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 9731956871) (lf 9731956871)) (node (lf 4094042149) (lf 9298140881439586730008) (lf 4094042149) (lf 4094042149)) (node (lf 62127843434573) (lf 105012756185100) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822122132367603810436) (lf 819750800632234030) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443138197) (lf 819747498674798632) (lf 16443138197) (lf 16443138197)) (node (lf 134705007206597) (lf 114362027737136) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 8707800044979138199594) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682645) (lf 13087146060) (lf 121506840682645) (lf 121506840682645)) (node (lf 32439015923739) (lf 1135002771931398190) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 1098999268176199772) (lf 138553297944732) (lf 138553297944732)) (node (lf 3383707) (lf 909834881834975292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 7822176175558769311768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 1135020364117311566) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 801717703512834060) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849072136) (lf 107212048302096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 91277957943850287122169894) (lf 7822203199355556839452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965201) (lf 860285395295158292) (lf 7583965201) (lf 7583965201)) (node (lf 16712114389) (lf 1062939679261163556) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143619751945) (lf 95668451278894) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407855638) (lf 9298023796645367906344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711868569) (lf 1004418177570586674) (lf 16711868569) (lf 16711868569)) (node (lf 139104664527069) (lf 120952453562416) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 119859854573658) (lf 1319055) (lf 1319055)) (node (lf 8389107771) (lf 100063074943030) (lf 8389107771) (lf 8389107771)) (node (lf 827459) (lf 8707601867903835865096) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 8707854102468317904964) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 6420223621556246741008) (lf 6509830169) (lf 6509830169)) (node (lf 96716463925156082222497824) (lf 8043735281518988918842) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 11342749833) (lf 9150404799263056248856) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 105015709261880) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 8707854071681992327180) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 7583703081) (lf 927827290380402716) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 1004417077119418404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 91263492030502) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107144219) (lf 878307492936286266) (lf 6107144219) (lf 6107144219)) (node (lf 35737953443865) (lf 1134999473396514856) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029609626) (lf 1004411581708681284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 1062964968028782640) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 7822284257551779889168) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 954868680561950784) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8707773004689676255240) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 963853888912982040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967755) (lf 1004410478170505224) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 8707773011286746021908) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 927833893154439208) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 85769423945756) (lf 16308953267) (lf 16308953267)) (node (lf 14295916741) (lf 945860936517435434) (lf 14295916741) (lf 14295916741)) (node (lf 8389615675) (lf 801734196187250730) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 963877535526600768) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 864786793483468846) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057741) (lf 1099000917913403462) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 8707746009480191049784) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 6862891440528599253016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 1135023662652096588) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136354878750888) (lf 765688905688498188) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892706443) (lf 878304191582781456) (lf 13892706443) (lf 13892706443)) (node (lf 7315365937) (lf 1134990677303492632) (lf 7315365937) (lf 7315365937)) (node (lf 5436465169) (lf 909832137485139980) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 891802890870849572) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 5838921751) (lf 5838921751)) (node (lf 16443023509) (lf 7822257249148155150376) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 120959097602096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792364093) (lf 882806686598234160) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 113262784675918) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 6567671468958578475016) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 936859778536783932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 9150341748868272947224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 981901274516242516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194667) (lf 7305739392490930634764) (lf 7584194667) (lf 7584194667))) (node (node (lf 114908697059465) (lf 878294296514854936) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971407) (lf 819740899189112860) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027440272) (lf 882810540257738772) (lf 14027440272) (lf 14027440272)) (node (lf 8121147479) (lf 8707745998485074772004) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598996) (lf 1135002774548742190) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 92366493548584) (lf 101717107859607) (lf 101717107859607)) (node (lf 136353804877976) (lf 1004410481391730744) (lf 136353804877976) (lf 136353804877976)) (node (lf 1153060609606910172) (lf 909834881834975280) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269903) (lf 138551552344160) (lf 1269903) (lf 1269903)) (node (lf 68723839311901) (lf 927841586313281590) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 7748569368537659473990) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p26331 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e20783e687cb103c1f24275847e09d213bc23f04ed0afe12082be8a4b10fc292451f887e147a137c23f04dd118e21d84628ae3179c2b8438788220e1a1c5c41107150d2e121834a8583090416044618876118222ec43b08b9117e21d845e890710f42414485887a1212291c43f0a4510a62068428884f103421345a18bca16822cec5e50b39166e2f2859a8b3f17942cf50e5877a4392884c6372121194621f8650a1670904859510784564292835c41120d544160239038a08f08fc823510382220174139510182fe43fe44187f391621fca87ec5bb21a52076458881ca1f720c4439c88910e520be458882ea1f308b408850f78352077287ac84f115143ce115842ca1e308bc21650ef8fd622a2227c635089d43b612187490e860d2a875c0e101ba0092874c0110c0a0322873c60d003209ca872c4110e1a05941c550e38bba1f0c2f750e1863a0c7c5204521887e148286fc3fb0b7a434a86ec23d0c92425c0048274a1b706740e350d98c56197a401c8491005434e11290d2a1af08b40cb50c38e920f9a2f9c5dd0be51136020844c969f179c2bd4a95882205941c34a71910622be45888ae94df2a545a78a71072e29ba5a7c3a3073a2d3a54ac3a507360e8454a4b598c92196a290c6d50a412a7e5ac8a9e961f430c58d83ef161d43567c48eb10a623e82290c12f0a41434e2ee87c30bde41ec3eb50d1887a19e430d43e9881e0fa25f6c1f303fa065a5accbed073e0e545ac4bed96ea0e645f64ab783f608240cb4a9f953e29fc1c98ab6a19f431411381fd03bd43360928522a197179c2bf50c98696009415881b107d5431e02c82748ca317942f3851c8c9b194432687ac866f08ec19b50c5844e065a861c3f507f6305a860c2df05d2394285fc43f024a148285ec74907d110ae3e3842aa17710fc29047db90fa1f6a85cc941121a0e7c4dc50438876191c2304271847e19241384825a08620921f5c40f07d542de207874907d542d60d481e0a16719e405482be860f104c18350b1881a08ac2135021a042399c73182c91d15399e80882c51ccd408672f8e6b05a639d274fc2dd20413a6635386a30c353a4674c90b11d22124474f50b19d3242c42478e92a163125474cce9b1d32129c7464ff7892e124c7fb50af8066391e3108444909f21f442747eb90fa1faa721c8510fdb20ec3f64e359c86391c2978e349d1f194c74750ad8c56192481550ab8d3a102c18c80cd05f142a645e88bf1131429e06c810ea14b1f1c21644238f6a101411283fd0845428e34e86830d6542862ee87bf09f217c284fc2310859427641387e4a13740ac3e287ac8e571cac39a87ac904f22dc41341138d061a14634410d822607dc0864ff9a136189c3118ff8a1373bfc30f8f00a13304bc292437788120dda84bc631019141e62029078a12b0dec74750938c62424602280c8a11f0284240508d8356069c240508b8bce05ac844c025034a083a843c83d210b2324412508391021ff645f87fca0571d143a1861a9feb036408842519dc23c8413f8e14819308f412840c5818a002c0644273847e09ca74bc0a109053a3e11f902a9c833e642488f8e9c7b38f47fa8e8f1fd938f671e849309223a7271ed00509563a5a718ce311c82124471e442f881a10ba747c49909223a3a189c69d06261ad2265c5e901ca132a840c0a1090941fe315866d0d1941f62ee822520f217c483dc845110f22244435079844a109283bc043023e009283ac5e5081e1d4c3d641e58de21df20f1c1e303e6079245cc39f07322f8a3ecc8b90fb141ce43688c90fdd41c60db813aa0df02fc0e781d5041d41b63ad86e48fa31f4445386e4a0d71c5c0b8838a90af215c45b880e8897007c005844aa0d3189401b853b0889419e30b8603089d419629981190275418e10c81f10bde2014464887ea0c310dc35f81190a19417e09d905d90261fa644a87e8a0b71c9c39687aca0b3057437f818120af1c8c82ac7f7111222ca829c1f703ea0c1c3d1838ca0a310240ad870106f21c8c827c82d119222b2826c7470b39023e04f80be811b023c004808ca0971964824c7290e661eb2090c43d0241411e324829906fe018413a41218cf202a4241411f8242047c10744cb8d52132a182c41306091e0e2f486a9099d1e063c087910f0541162f484caa087232444b5041916e215a81fc4951f0940f60b3820e90d31f44434503b8872154c224481b9172206a81cc4390c5e112a180c413060140de21c844c903322dc40c50358872112a819c0f90fbf2214349c89f0fbd05ae0b5816f00491a3e34986010d1d40c60b68169004905860b18161004910b6206842ca05f1d1c0d5859ca05b033418a80f6a057019413a47d7880a108a3eac69d09da1efc2ef80cd044617c443f88850fae1f5443b87df113a163c07a84990d6540a603c807f0049409e8128e5f05ce3cf2812c2db05b20b0c73350239ca23b8c16a8ecaa0430b841638f509f9307d40fe81e09f6f40847e484ab1f6d408624c84931f7d407e0fb81ff03c1407629a85291fa1406e80b89c911c60c644b05017a02e25e418a88f6a033123c2c489d2949f293c629c4e909e613746294a4f949e319427a8a4a949f139c27584d3149d405e18b832d11b1405602e8061041d404e023844ea0230ba416f82d31cbd403e16982df05ca3b2a806c2250841) (q (ReplayFast.packedGroup 6 0x3e628eac73d0ec9474e01e8086a383218c44250638b7647023b1c5ef20c61d8a292c5250abd44ee3da913aa3a343ac18351cf887e10f42cd51cd81ca0c1a8e5c1a903bd47263828376a38f132c85990ae9fef1ecc10a868301663fda8e2c3b3085e1e4c3ca91bca387200c0e451c18d060c9427c87b5214245a4537c8850f1629ba8dfc407106e1f4c1ed8159065e0e2a8ddc26306060c043d191baa37b098c18391bb840a0e32857c0e5215d46e64048024a36f07fc08851b5808211228d9c6792089447e112911ea36306d41f44e419c823e028d7c86f110546b643c8880a3571f5c0e48801108946a634d80cf1fed469e8aa91a590da21fc2f951a3834a069c81451a1817a422a8cfc13302fd45d60ce9174a33b06940d38024a2eb0fe48ba519b82b60602852c2312149217e43c885ea33301c43f15197835242da3bfc7930f361dfa8cace731cda123c7375193854e3cd28c8c4931f0d463e38787aca31b11cc34f84b8a3171b3c3d651898d3e0be285ac22b2169461e3ca8306a30b461425484971efd46167c284931f21460e066869d1fed46060ce83f1039145fe1ff87b70fad45f6429846ca2f71a4c44285eca2f3170c3da85f0a2ef1e741f551758e7e0f728b9c66f057545c631c90369ccb0b64732516f844a1f0c2f9503d8bce40f28a4c7b710ab1f5c3b28891107d02de1108321016e45220a3c855110904fe0a3813f004945b603780f68d6f032c0f686b6a2d717cc87f8180a2d31efc83790a0a2cf011c22448c58f8223128b2c301060e1a8c15f5163902e21428b0c083045a45448afc205032d45763a084730b1d456e818838ca2b3034c25d51218b8644828abc7530b41448610c84f9064a02cc8509121110a07b434980f4a2ab114c382915382be159a8a8c083045a04228a7c1650715453672b8e65058639c28a5c043018145263eb87e101e9451e06b8110918b44ac45186b29007200c4625145868e0e1a8a1c1650719450602c8272a27f0af41f6513d8f6a16fc343913ba0de17c289cc64904e544de0d5859ea26b1a6c25c51338ca6118a085c1ff021544c60cf85b7225f1cf42c7512184324482896c2230d36438688686b2917b1cfc45e869d054e225c842883721c20be235bc3dd054a0c12358c6b70f121ac2895c217224d448e8919129908a221c2f951278f821f5a3f0c7e11089449606c8304a2471f0c3eb5121a142420e84181c8a23f1f0c3eb907b0be14476316865ea237224c35a5119833a072288bcf85093e39ca88ac0a1018d444e24e8e6ca223420c2f8510f8d36114c25d48a3908e228a886d0c10be543860f683dca193202404450c1910e2282857c6a9060942b632490c6a15318bc22347e381ee1f8c35a50a3a1521d9283ec5ef20df1d94831c8911101414e3ef80f6a0a3211444390e2a06708ac217480980aa015c1074007800e2022816c4f920664282806c1f10f1d3fde07a86b30fc71f8c4514e67911e17f2723cedd0c4a3b9254fc52f1d4d29be44986b2907320e444548cb84864322464c04320dd231e2ee90628fab169c3ea48bf85ba399a45ec7b3214522de313906c880b101483e48b1873a4142453c31b21c1227e24c8ff6913b12ac857489585ca4302444ca6f153d21f611f90ac90f710cc723447983f2414a0f2c7c503c91096202842485f3102c17c4435886a11e2424c221205917c62ee85f086f310241bc42618472098212fc23904bd0dd6204837485ef102c17b424b846e092a19cc23b06710cd611d83348bbf10148064421880a108220fc405083d111621984448a1710dc285458f8bbe163a25cc5e3097120164248804908f21244234839909220e23fcc8490ff11f8e42487e283e322240f848019112200242dc88910b5219644488649077222443d47e191121f823fbc8890fed205e41d8816905720ec415400790fa001a04cc89f0131224e44f889c90c7227c4314855913e2152411c89f104521be458886e90a722c44294891917e22f243cc8bf10f1216645f8858904322fc410488d919222323e9c8c90fa521de464887690db2324436485d9192217241bc8c9106d20b6464882c911f2254453480d916e20323e6c8b70f99219e45b88668f1f232c3c7488d918e1e3a2fec88f0bf9203644685fc9017224c2fe4809912217f20f8c80b03e1201e40481f0900b20340f847dd900e07c23e9c80503e102663ee8098800f1f4c00347cf8f9e001a3e6c7cd000d15660258559206d0f6e20383da87bb101c1ee458d8bbe16322b1c5e10ac515962f085648acf17842b344bb8bc612ea23bc43508ed143621b850c8bdf17742f745eb8bba17aa2f6c5dd0bd9113e21c844ea1c7089487150dd852a4372861c40f2185113621c844ca09b1794826442b881a10aa863c23f218d404e21c9012a1a3090486850bd881e42f2866c43f219942563299094a143088c85050798f8641e2846c43d2119423e21e908ea1331b5484c5081887a4202834c43320d13a5e21e8e96a0cf011c833510b808e40d2817c5cf205d40ee025903a8607104c181430988260c22267c5e9099d0ae612082b8857b090415e42bb84820aea2ccc5e50b31112621c8448888f10e42234481887a120223fc43d08fd13262f484c8898f17a426344cd8bd213321c4c41107110e36208838c871f10441c7451d887e14721f6c40f07d9) (ReplayFast.packedGroup 6 0x92c407881510262064427888f20d21784662804f08ce36d439b864725a64b446e98d95116e12442fc8dc304be4a1c1788d3e8bc3092c40788670232025435f85e10a1536061a88cc908ce36f439b864725a6359416d8dd8993f00e41228d2b04a6327c6c48cb5012a363c233862d1b021cbc32392bc9a07329c01c92670206342464f8d891b0a046429880951b1e18b4365824b1af620543f5884f027611140e0849d1b16363467cc7770e5e153437e4095812a092a653ccf91a06329c684c2a1082210340ca873707a1340e67a84671a061cdc32392d305b63422969c62b0cb14b3e695827b259e334a968cd5b193a0252967cd2b259709ec6978d350596352a459d2cb19b1025635f8533023210dc69582390806203c40a881310ce1fac447850b0a1a419409c86e30dca1bfc0ae873d0b6e067c10987b10e464164459804f107607c43e680950b1d4b36027817900e94b2e9658d4ca0db14cc35f906ca59734bc1618d3ca5274a7c308929319b2364494492c3859634f2949c34f1a5600e494988ab102e092c960c27b04fa3522949d29f0c06184435c835724ce4a4c6728ced19ae14bc37288b70eae1a446745293a53e184435c812306ae499c02192c125264a2496286e5259634ec3ae92c31a814b2e16592c98586352a963c39707462a0a962cd9d05963512944c40f08264a22961c1db0a9e063c0ab52938086149c9618dd50a524a4c6eb52c38a4e010c297853525263742960c34f253e180c30582451a56094c151865ca57f0a8c44452bd8546197a95dc52f0dc54ae620784130cde4a2223bc58908ed4ade1878321177d4aa63168551206d4a0e08c90650dca16dc28652799aca0b5c6ce4d2b9a564a0c95b8411082609c414d829524f24aa4208841304e20a6c93c92b91aa2119c65852b985ae0b0c93b8d3aa56f10442098271052a34546a682c324ee34f295ac72f0cb14ace08c92aea56315342c252af881e1044933834b0d963752956c71b0dc54aae315868ca55334642338caaa4ef103c2088413057649dc15c47dd905e1f72953cd3d05963642952c11d0f994a8e2ff92a18c121a3294fc40f08224a76091834aa53700f40c78086a5330cb418c8bbaa52f15840c88580a52b0e4c6025293831e4a460ed8156a51f18cc3bb86fca51b223c371528b8c121a42944c09f05814a1e2078413250b19e405482c0a50718bc69584110826192413b800920694a063f5813a958f2b1c93ed27d17f149fe3048482a4fb0e541ce8c348fab068c3a087d4a4f7189c1254a0b94160e5c50652798822104c329806504ed49de304801304ed49d63369080a4e7021c00980c0a4e31c6c2c245598c5e1562937c56924db016c23144478c72111a935c54d0bb5155e31c85568dbf204c44786dea4d32e8c1ce8a86a4bf011c92f50138d921bf22abc5572025499e207841124cb04bc36a834aa4c719b434452618c5e490292fc62b20694976626839d17d534ce2078413081a2a8c1538a869a5f103c209924e8c7b013431e90369a5b013481c4d2b9a5a34bc699925b058a34aa92dc40f082645ca699cd2f05be34ca92cc397072a495e09c9255a1de1b8a929c3d506714946922824aa49f027c15c524d806a04e482e824aa17f15a485f524b8ad249263238462a48f1b0c08e850a889b18e42a8844ca48b1b8c921c88f102549060209034a47f1b04371523d8d92433291dc8490fbe489a416c82d107948e6120823f0605462e369918aa46f1cfc3b25235868a04c436483668fab0c643ea510b8c72442a919c7cd0fca04e2438c66f0d11218e37f815d0acd1e26067887110da218c43f84bb0f12489a918c22f084d48be0da87530b391d8e3da87628fc3035406b802480ef069c0d2807d00ee00920cdc7e1084902be057819b039148b60ce873f07b548ae3da85a90be1400e2d3847309aa400a914c7c3244f088c27a85f2a44b1c140af8378a44708c490cc3cd243148860ae86ff0ac9487e77b8e2b05123de290ec32f0db20da290dc3c324331f2421752178c9209d290ac3c30cc1484e1d58426a42340c4012833d0715483e18387950859483690491f8a0ef027c1209076a417027c063520984620efc213520789e6136c5975083a10617ba8f7c39d23dd48161ce815b0e020de2901d2031cd20b6c729520385ce0b8476c52019d060b6477641138226324c3438c64a3ff05c42b851fd8e7a44ea8fdc21f030147be0ad91eea00f06940ee4fef9d22227c7f784ab200d04b60968129041d47e684f91f58f92198259ec5bf0b82169c59e4adfa3ea1a1456f51f7899e13ea8fac6870d062b128f9c5bf0b8216e459c4bf382b605745f951f18016004c04551ef8f7645ae10f916aa3db0efc3ca842ea3d7002400980c6a3d30f040cb51e7881e06a410751e583520faa8f1c06f233546ce15e86a12365478635480e50999477e1668d0ca3933b6c73582cd1e6946a60af91c894df027c40fc66f05790f7641b83dc85f30a9c1f782eb103e208c842884305f21e243eb46638b921a043d9821909da45e4537913a8cc319842ff86628fff033c10a84e3080f45e40bdc7df01e903be3df8223235103b601d80be81d70674203821501da070c07580ef0fba1fcc0bd40ed8ffe1fec3f987d301da05ea8eec04f04c1473635491cca3b70c04102838ea3b301bc0c051d78a0a))) (q (q (ReplayFast.packedGroup 6 0x76c31f41359a26344468781f9040204cc08b803706d21af40db81df10d205d41e481350fca209c2fe86cb0a8a34bc6908d0b0d86494a2fec7770bf91b2e36585fd8bfa349a434c731256120a619c882b10151b2e01b8117257218cc68586fd07aa1ae436483391a4220a429892808d7b344c35e85370d96348a0f8cd2b081e100c206837104aa07c44228b65078a2a8c4348aa896cb103c2068b5d16ca21a63de84248d9734bc68583d505a618fc3bb8d268d7b344c207840d1a5e342c1ea863f0df62c2c1fd8c108c7f103c206863f16220ff4583463f881e10341fd8401183117e666785f91a4e344c2fecd2f05a6342a2fccd0f2572342c695836f081e10442068d131a1a0f5420b8bd88bef162428643db822e00dc09c909d066d0d5e323926e82ef17e419b4095a4ce02541ed8d15199e34840bb8d2906ae0d446778d111a2614c46978d0b0bee3434695840f08261034178841717622eec57983f90df62f0a2fbcd131a5e342c0fc820103be34446958413081a343417884170a9a2eea0bbc09507b6333c0bb85e19a5e342a0bbc09524ce0f6c69086bf02ee333c68a852f0bc24a7c677840f08220d2c0068115003600dc01182430bfa18fc69392750b0e143443587ed0bed18fe04a926707b634840bb8ccf1a2a178494f8cef081e10441a5800d022a006c35e906d1a2517f6690852f0d7e1af4371871b0dca0a942198d2b04721e843d582011a3a168433388690bfa1b2c31f92d30cf521a63ab80370fd221a409d850d036e16dc2eb8d228d9710cc6958239109a17f4834863f0922186c3158d268d7b00dc29788a90fd617de09d81b7018d178668986112512342c1628d0c87b70f6c2f0835506a605dc93385f719b2364469786bd1a7917de2fb8ccd19fa34bc67982c519e917de3cc867d0f421dec2fb86cb02321afc29d803703f2080466b81dd20da229445488670fd6143483285870382175c67346cb9a5e1b2c69d82df1a691b2e16982c91a9517de6728d951a5e356c1628d3e87b70d546768d9d1a5e0f6a2f0c3550bc217dc3658ce91b3634bc6a182c51ac51b2e0bb86cb19ae496c66882c519a51b2e92d926722120d4c1a686cb19e634fc69c80370a76046464b813902f20a7c6574c978d7e14ec3f588a90dca22ce3ab868e8d971b2c6bd82c51a911b2e88486cb19fa365401b853b0d7e04646a58cfd1a56081c0fc841108260bc414f8197197205e4699925915051b2e8848433058a33d46ad80370a761afc08c829f19ea34ac11c820703f2104420981971962013c0bc81391a661f9492c87cd05522a0a35ec2c51a9905de0bb86250c3e17de6d582f3a4b635346c882c51a7905de04a9267081e10440bb86210bc21b2c1a5835506ae045469082f319dd17866ec925b1b3a0f6e6b282c51a890bce29880370c4218742fa85f71a5608e420784110d960d2c00a83551a26333c69392b91a160bcc3f288670a1614342b0858724ea347404b87cd00a6492468c42f38276070467c8d2282ef34541aa8dae812b0254314862319b236ac95c92a6812b499c695840f08224a4c45980390d7a05dc6728ccd023214c404a8ced0d960d441a58cd5001a005413e824b102a1fac09c817502f2021c651409591664a4c35e8177199a499c67285310232325c01c840f0822103435f82f30496025440a88130fd6223c09c813b0dc61b9410983da85e734ac13d8cd282ef327c69581770e3636042f0827b05e60d446b245e1a4ce33146c68039081e104412588150fd604e409d8175036e178435d834b0d9633240bc87371b1d360601c9267081e104429d8d810496205440987eb111e1b8c35c834b022a41c42f04d818a7600e4695827b018a356c0db86bf24aa4192662c5310e5e37520bbc1770a6214ec95787dd8036003406141778072499c0bb82f30fba092c40a87eb018a06dc832813d1b1205d40bc8cc50076021c650c01301851f761798039048a34ac129840f0822363412588150fd604e409d8175036e17841a5860b0c064af435dc03b24e51786006801b01810bce9608d2a82ef0d4493c83910072499c1978d2b081e100c20885e10bf21ae435f86bb069632840068115002a36546c082790542092c6ad8cc5101e205402788190fd6098412f81390276056c1bb82f302ee06e43ee4d81807234ac208840d07a205d409c87e90112204c66288b784fe092a2f0c3910072499c6958411081a22dc1e881752596103c206824b0bc220544098d950fd6223c09e86e507f20ffc5ae48b7872200e493382790542092c2f08813198a223c2338db50c8e4b4c6e988b71b291af694986bd199a327e67a8d2f058633ca35ecc9f11664a4c12292671a061af46c085270a6214dc6ea8dd10c5a1b2c39786fd0eee36541728dd29b033634695803901d209f412588150fb64b343f58d810271363608a92b29b0300e4122840f082236046de834b1b1a04548384dbd8c221b2c94492c49b1b00ec20784110696361600d80c69b0305d41c88d2b04a610442068cc90e5e4afa1edc39d07460f6c1fc8bd88d7b1b641c8836a87b71b64933832f081e1044206839d07462f645f3819d0abe168c0e487fb106e0f6c91686bd0dc9340e66b8ca785ae334a64fc8b300724a4c93392cf193e325c6728ccd19aa02541a88cec993f00e49338d2b194e340c64f8d810a76) (ReplayFast.packedGroup 6 0x3f9c1648f4e905310dc41442f9861a0be28c1c3192305478e14292cc837b187c0de518d8b5247f23c4c4df0f1103be27280eea313086c8f148bd87ee22f28c0c30f24a54576321918882f7088c0bd4cfd806a092a019c03319f917de29685f6845f08bc8f4512181a646320d1c1a322b9443e2009120a133137488748b18f7622c20b6c16d2301340e1fd90988aaf155c6814d218b8e34821dcc165077148b61fc922ca17f150c85f517f842e45fa8bcc21922f12276219889c8bbf1f0c2ef5133807e44ca2a4c549247943c63e390f0a05f1794817525983e607fc087525585ae0b0c7a752538616234a88ac047222933962998ce4a4871644242522ba2ca0ae28ffc6430c8a1eb21bbc70106ed46ae31882a2a34b027c04d8304a32b18343028658a31319a4315861aa30b192c2304a5780be083a524ca4909ea13cc2738a4a9493461452b84e91491461627b84eb18c94606134838ca2c308a406b820ea2670a7c84b50fb9a5609fc13d8cb09fc317a406d820e9fb3159487d91a89faf3f5c25384911fc13f5e7ec84951fad446e33c80a90b9e1212877c6a10c3505ee18c80cd09f205ec85044058f86101284ec6830f661aca84cc3232255165e0538597090941c604f82be902f1f2440b506d844e458404180bd017605840cb505f8446138c9155051842e460256dc397072a2b6a672c03519c940b636083369bb31eec10f91a5244137562d48ac88bef04642fb4dd3865603da6e1c03520be092a27ec5e909f922b643688ac98e731cc64084e314a917ee31d9090812716242fd80929b7b14cc3714db5972e136c5c34dafa486092a6d3c5e70b061bdc2be4d9d8c22180c3484d95813e0af2403c529091e201a6c8c54f0ba93636111902c9053047436188289b131afc3714d8189f6368a69ec54f1a7935d627d8dc09adb19bc15f4d3f844a1f0c82884249a2b064468a4c9f8a96327a227c0590115012e025844e9a4317942d88d209a7b179c0c7857c9a530b646a74d23a1821aca690c5bd18c1339635f8ce520c913f608184fc9a07011c2a5844f1a0534762f3854b0af929c653887229a331b043724d158a9e432a687c3a520b133e60ba85e719f1340e3cf87970bca1dec2e947d18fa2213267fc5ff251533f62498444993f07ec10185e5193d100e201885099f34ab42c14cf789aa13845624cf3957613b45664cef8dca43d42224ced8bce179464c4ce98bce160a672d0ef0dc933560aa81de99a30e2c1c6833f199f09ac30d4ccda2120daa664c0d32311331665385f09973328c2124caf8f7e13e48508ca7a1821ad2651d11b1085327e0ee85d49937049428f4c99887e426264bc5e50bd2308e336847e9787016c22f4b658dfe1ef41d1842511532104435c8af0e4521a63a981b507d521563db873d10a9206e8c29194902f08bc1e7842e9023019489943b987720e3219cc1170d8204e484e8338821707cc085447780a6097a049c093092e11da2fdc5fb0a19202e3a38598900f162462b47cd8cde1a32398c66d09051b2e33c84848d7b06ac2d046658b0a1c2c2be463f8f8a16120ded06d037a22a43f590648a8f0f1c2c2447590d6100e3f6813884b7029c05483ea83771c5c8ff41b99036204204cc11b012a02640dd83691a0618fc31480390a4e06e467e8475022e203c40a88670fd6213c09d84450a4e15042a68d950a8e365a0dcc0390c5206e440a87eb101e205c31f84030df6209c21985270826103408b813b038215342a08dd10d860ce419b83d507f20fc46a0825b178518fe314803919ee35ac0dc88150fd618fc0e0854d1af118fe293813b023215046ba45478b6a151a0ddc0990236025466c8cff006a364431f81b90c4606ec6d5463f9b2235b467f8117006a149c40a87eb027607046d3854d06d1096631386c104960cdc413880e84af08e412b8259000d17f62488ce88bf3085c8d545e1881e10442098bdd054e2e9a0f8c1f10495151e08e86c30a19026608d809919ae151c6978d3a8a8f151c1678d9a8a8f4ae49648d3a88eb34ac125827b1a95026608d8099194d096e6958239081e104c12e825b10161f3433280910581026608d8095013211d22a2cd2f1a7911d60dd82e51b5506ee95c92c281330d841b48099059634bc69b4099813206ec201c2cb1a5e33ca0ddc2cb0a6e14c40dd4335878a16120ddc2e51a5e350c69f8d410c661b243bb87310df906e6695824b04f60b2c0dc40998c5200e4695833505960264125827b037334bc69a4099822e10cc695823908061044209840d101e20543f5884f027611140dd81b9038215141f88be717760dc4199825d04b620343e6866508ea034494480991936201a2a2cd2b0472103c2018411082610345ee8bb318220dc412d82550f9a2d7c06883c718461ef44638c20866b34ac20784131a5e33cc1ea8bb305e233d20f8c815109e111209ac7370cb1046e04a8d15199e17e4687813519de1784688835d1a5217f436086250086344c3d0840f0f320f542a281150236047469085470dca2294413833503e2076c0aa877d184907c668983d51a2232642a18d2b081e104c2068bb31822055c58582f105ea085c0ba83c903e1151e207840d0eba348c0ed854716160ffc608454587aa1b0419c8827114a15122fec0430a4e14bc29a8d211a4604940c892908a8b1b943ab875d1a46)) (q (ReplayFast.packedGroup 6 0x2fa2525c4dd1871097e303930104b506e630381cd0cae0c8c188860704b60b6416182db05ae28f40e693010c5e292c14d81b91b6a1aa43ca86ad04be3cc47d9839d09ba30f2798c4dd17c9097e2ff86a925161e5435682790c3a1a5462487b90d5e226c42988af04be3a56380839d0e45097e0348be508da11bc01c824b101e206412f847702063cc26dac7950d5a2ef20dcc07f00f21e5435682790c0e181430e85ff0f460e3497b903108c62ef496580319cba3a5401881b894971e5435682450546094c5de86a904ca0bf452591851b694c0616d8695043e4bfe27992bd8f7e4af42f952fd8f8645aa97dc12b041d3ede06d8fb6a5f31efc279916a9f6f02740508fe125c61322740cfb71d0639f42488e80806300e40188e92947b096c51e92f8837311dc0dc824aa5ef05c41c652f58982115e2338e9488ab00e4125425f9cba3a5422b845504bd28f697a8a3ca13f11ac84f4a4b9c120bf47004a3d84b628f416d82d714821aa427f8a410d52292c7f34a3d9482096c16d82d706460c943548a3d09ba48f627f8fe688ef190423b51c38c5a0daa0e6c1cd25f2096a43cc4fb0219079e43c883e839b079c0e692f6a13f18bc7a94b6b833e470c8ea41e784b64bdc0f38b6a9e5b4af42f84db59ea6119c7aa4b6b969a036435482c305b60b5c7a8923d013e3cb413d8b6b018e00ec93a4b6b820a3f9c6da832316d5079e97b8b4d01b2096c16182db05ae181411480bb017a4bec05e822901b2181430186010f3a1ea47a8907123ce06a41f481271196015c94041cd8f2a427a0e5c1cb03ce073297dc7ab0f5240c48f3820f22ca06941368024a5ef096c97b92f985ae0b6c16c8e8aa5ef229c97ac79521e60312960c4f31861429e85392c0a5e716142c1853d0ae14bc60d69028948329041918325062228b25b5cb6b09c22dc2977c3a515694b96030827496af29f45b9839516ad37ae14682811bd539669728e58a5834b040874bc798660c345e352ed8a961122962c0a1018528c6518832506220c7c50f48a7a58a229c191832514414bae78482e11cad4ba662d868318bd4b9e6268beb188e4b863808a709e231a0c61b4c3b89b6177c61d4b4d969a0c8c188831f168d3be677c8f071dfe123c7884b4da5c22dcc1868b4c84e7019413951898d061a145c150578e02415c8c44e599dae0b1c72c52cb81ba4b2a972c2e10592393a416c7bd043a20b2528cf0905923b52525d2e514a2134c52552e58642137c61d4a31a5ca289c1858a30a5cb0c3c18e8b4ca5c7018c2b68462a56f311c1868bd094834adc520830d14614b8618d830b177d4b1696288a7144d4a0606c86a925014b7e3dd92dd843e17ca96dc15b22d545f6260806508c121868be8860a5b308b493a52d789824b560329042905b48144168420828f051c2f94a718f7629c2454c8a908414b2e04f83009427089450952c3840a0422960c0db0d55177e871907b0bbd284e3e191290bbd1ab6118842e84b71814300879d0f2a284c96582df059218c493c8ee91d9e18b404f877b057a0bf417f86ad25820b7c1648ecf0c0249e404f82bd05fa3b14140825a8d5b0b7c21486ad06460c9434192c31dea291408191aa94e329c42f952d184c60e321dcc26307714b2e31692caa59f12fc09052cb85be4b2a782c7010e453be67828efd092a3be2782c491094e3c12435c8830e0221aa966c34f03b94b2e318879d0f2a1dec300862f1dde0b2493c8ecf013e0af435492cb054237cc23584fb1de94b2e3ca92cb085a43cc11880c4a5971e5496192cb173e0c6c62752cb8f2a4b0c3438c3306364a42964c05b20854b16190831d16e54b0e19183250d060c7c515909f16ed3a1e35484fa96df06a41f44a138c0a1804743862d16de18c450982c524f23b5c04f82bd05fe0bf4960d1ab00761eac3d4836b06c6048c814802500ae2322509ce870c5a2dbc3188eed082e3c543ca84290f3a1dec3028601058a49e476b809f20e248f415e8ec90d520bfc1408a1316e54afe3dc92be96df2dbc12782a11bee18bc77f846b08ce3c2478184c109f54afe38086af0e464a26457889aa50308a493ac4fb022146e606c830096df1e743ca877b1d0e181430082c50c6249e478a8ed7013e41c491e82bd1d921aa417f8a1325120f7c1a091b925020c6c5b751b9858a3b5c93c809f21e648340768df7050649d25b7c7ab0f522dcc45382831bee00ec08091b894270b1476b9279013e1eac3ce87a90f2a0c8c192831f142643cc0d48b69024228845bb8b6b07d23c1c05e82290eba11cc1078f1116de05ac2d085cd0a414af644288930d5d4ae639b86609d0f18c477b4e859d0e124474252b381b208a408852af89263a2a956c09f01854a9e0f981ff021118e61f591e50362031a12dc6010f3a1e549488b7f0ef649e416f82c90c723bbc7678491093a41c4779825b1de94a7e01d80c284b71e7425f825b09054a4e11481dca5232dfc3438b9e96bb2ddc1fb8b5ca517016c23052898f3a1e541f481f3035210b4940831b189e100458c5281973e0ff45b95279a4f20b7c16e8e58a4f339541708ef6a47b18042ff923ca4eb2e7c2008aea94270c8c1928ae1085a08c4515840114252b865bb840115c149be1148108a4a7045c8164e899d120b847f3523d85fa09cc00982bca3fb029415e51e9a3d20b7c1628f56a3d3) (ReplayFast.packedGroup 6 0x16320e3c1c70ec929ae581839514d53a469af834a98131e743ca9349269e1dea41cd179107245d25efcadb18112aa6554839517bd227e7488fef113e12b42548ff0a53323a426a88e484c3014c1304315a532310418a8bca947f28fc52a8317145d4d9e11285f2a61b4d7c0124e29825e148a521ce2908ce3f0251bc149218928d619d930d07d122a638083971151284601d80869417284450583a3073a28d2508ca4314220e5451b445b88b6019a9b2c4db09ce274252eca61072e29729b1caa3072e2a4a9b0c5d10b094b360d492cd07d14d7e3d587a9024e4bea978c1b125e111b61c58297071d051e0a3846ca6bb090c095902888431ef4210535b824a055a1bac15b06e93af62498ebca31b1a048c6535981b61322541c39715054d5e3dd87bd188d22a63de88a8a6ab035c033451b8a361b5a92eca9d072e2ad2605cc0b24b94d4e1129352905b311c4168c06a6a7086410f8a60a6a305b4908534f8c5a4c029a3c64b08b94b0e0fa92c28bff17fc9a3534d802e004c00482692062019a987c1f5261d4d2e5598213162d4d263159300a68f180435553458b9216dc63045158f3a1e8c30b86d70a2a00929a1c67109054d0606d84faa67f027404d820ea67b017c2305207813a481a99dc67305794ce62e08b78a66f029410745df8b7a177a98bc161262e009296cc0d925b14cd60a68149018d4cce16d8f5080f7089c0a483c5219e077c040807b034a069c012823d04860d82998c1cf018d46de0f991b6a65f0cec85e930d83fa0e2a917c507245d30e637d877c985b30e427384db185930e661c84d31861495692a8ef5058a3b52944c1ff07d92a1e0fa930c941328241878321150d231e2d5819f118d1c869448720a65b0354063532b802603848b2532980624bd2993c0312601315626d84e718a94c961ce83a317d54c8e045803b021d480e1648ece9d3f3a7c8105201a4064802798c0b91e612dbe1a18b6ea5c30e749705321877e10ba98fc8d5064a253a8edc241047e090c8ed4e879d0e0c7c1928a2a9bff37fc1448ec6a637136c229931b0be54c76321865ca63747048ac504fa09e3c1298cc7770d214c5e0a08196a62b08fc11e82a2a26f0ebc89b53138446138c2f951b1868646c28fec3e723fa0fa2988c1b105794c3e1028110a61b081408752e1843e4b82985c1670af54c26334868aa60f08fc1218388a60b19cc6ca52ff8f3a1e5497f53038f3a1e543bd53018c86196297fc77b25eb19a434650ef8d4a43ba87fc34307d105f687f817ca55f3f8c9578fdaa113058484452e7835242f295bc3ad04c64ada2ccc26307764bda289c5130b314afe0218156a56f0cfc1c451c5848610fc36a861a88f30ecc8e2826308f14a061df8428a40f074c06351ef867e0e2a8bec3af229d450601d808aa26f0cfc8a747878d1a1dea392c241047e46e2390c7250f0e1c8237fc6ff0e452946018868c9007200c52851038f6a440a828c0b920a1446610c8a16a20716fc2f5485f81460af20d1c1a310be4482401c2db2205071e40181c6a2073d5c1618f08a20314f42d050258f6a45aa72cc1191b852d1e8a09102941b409472c4a0994120c345064a2d875a4442510c5cf226d287e88085ec86372d1c50f831b061628b250fcb47143e0c345104b47863a0c841878b46a2230cec835509f82e20e3a798c5c11e6141ce96591649e6344440f84e87973e0c7452c4e6180da47ba6dac7bb173930ee61d8e530586398261dc2d9058e3b32605c3a3072a302a566d0730301292e1d6836a947b087c95e4779872e3c1222bc33b21790dde05c85c103e1097e0fe838e84b7056c1bb41f184320fd488c41cd8f7e17ca0dcc7bf0bd500c631581f10c0e28f40e681b904b60b6416182db054200c20dcc607039a28f40f8808303721e5410883bf0d590846108831106462a1a108cab5061a2a3a0f8c60704b60b0c16d81cd08ae07c41df8607039a096c51e81b908ae0b6c16181f10722036435482d7042213ec87c8ab5159a2b6426d8a128423115c3038a3d04b606e416d80d90d5213ec191869521f20444559821125fd07c6122825e8373181c0e681f1077e06e230ec039088906e630e860704b6073451e82d7037207c41508e870cae18b494080d9022208441c88779188e32443de8421108222bc3918701075a301a3bcc0d90222084435483910ef2284c1d692e68ef31e743ca8c3b09b6481c2d185c30ef231e230ec1f10c0e073415084578c0217fc3558607147a096c16c82c305b618bc30084571b2a04346f392f51d25115e704909f1ea6119c7ab84c11ea907c60dc860704b60b6416182db147a07340f880310f2a181c51e86ad256d07c63038a3d04b60b6416182db039a07c4018c5ff0d52091412f928b05de09e430e862f053600c4122825f053646e4316807901b2181c30286010f561ea408092cb20e241dc81481ad041e049c1b3425f854618bc17e825e83e3181c51e817504b60b6416182db048a073422b82d905860b6c16b82790c5e195c74586010c3a36545258f5309ce161401c852703e1115e30085ff054618bc12f8d95021a379c749917d08ad097e2ff8e09213e3d4c7ab846722fa3d520dcc607039a06e41e381b90c0e07341df825e9497040c6ca8f5684bf097c0dc83230622181c12d82db039a2ef43548a4b07221a541d68c49257e)))) (q (q (q (ReplayFast.packedGroup 6 0x196432384cc814f029c2425243801e00840ab451d8ad214f42c892430c22147242bc01502ad1316262933c886b215c21a54238a76000a816c11706de40b2a10c0a10049507e3178647206a0024231862f0cb215cc8544125824a0092361c155018d0cde3618336a83b1f1c214541b839a46bc2b354198f7e17c2a09c4110e1a1eb2687c21b00da343a190c32128251b2e05486caa02b405413b54178c12180432f5059843601b482c4e739f463e4424c8e728d9b1b4436687ac8e1f1c3c3d686d10ae13bee2958efa9e1714bc78546c781ba0c12362c6c70d8a1eb2a0ac215080202cc0e45413844250461fe87d6a81f050c0a890eaa81b088419083ef0fad1c8e9f7878d0e45502e3e08225225313cc89447098e121c1c30d5409884a07bc42087f323b1501e3e483c32065066e110819aa80b088406787c10d3613943f1540387920f143305143877a450a0cdc19b01ed0ee638683b8a8030cb49bb510d8f921ab2189d10d0625476610d91d8a5f301cc97c53ff878610a29fec7bf27f91c763dc84f927fa220c44288af11261c743c686b4a7fb088c27c85f2947f0e8c83c4315862a28fa9fdd1ff0cb14f9e9f386609487290c7e353f99ed21d647b5534790220c1c3549346a7ef48e401290eb00b20c1a9fac23f06114fce11093be8e431c849f753f184421f5a9f7c7b90d694fb60b28196a7d7183c3038658a46b185c30c923500494fa67c08f970a6e3aa29f3c2a30c9219629f2c60b0cb14f8e7be93e18c8e1962756cd231f0a3e9429d8eaca7bf14dc7c153dd80b602229edcf851f3a14c475653d98cd61a2a9ebc3290d36137435a53d58ba21e025efc7b909e62f7a9e9c7bd027b089489441378c5214c408c924c800704f40018136a7a3191c32e4cc585324ae2432c7bf04323312357c4730d361ecc34085b30e7a1abc450883b10ca163c0f684b8a79f190c95a4a9b873e0e4c54d53cd8f7e1ed46274ce58c4e33928f1c02923c506f601781bc917b0c4445e53918cfa4e429abc7b926ad4bde3e39280a56f1c4495b45998e1a166212dc39d04b546c63a991b0a2b31a7c8ac51378e2244da5b7c74d16dd28863a38a20a5831c5c97b42738ca609ca896c4e52259466627b9198a4034b040e64e8da4023da476c82e71cd1130626091849c7b0e7c1d08ad298a738f4629849d094a122c746417d843e05f29e5c49b09123dfa9e4c6430c5e19729d6c04125d90a3e147881d10813a4e4f989f70a1227b262ac67108fd314e629848d093e3fc2629ce93090e3a6a269c4d318a63152269cc5309a6319286ac4e9172d134e62984e709a631d231ac635248131f62da85c118f9408e27681b8953f4eb454f90d49e7b18dc0644eb1894612a47c04d239a463ac429a8ea69a4714e429b8f88941b28348118f3c96a70e5c5a941b98f7e348c0dc53c797d20e6455953c597d60e6455a53b9935a0fc449653118f7e4c429d1d3b926ed409e19d90c29e5b1efc7964f2ba7462dca713c6430c6219725b4c07315692d465398b69072a2d42700ce011dda409c6fb4e019c4e409c13e8e009c4f389c13f8f2aa04f0a2c1428ec8a047408c16790269e7b39d477182cd1e79192e32584c10d554f0e10f8a1ea7832dc41fd8ae8a77f4ee489345ff8bfe4bd29dec07303014eee29a844496cb08745b253b991464dc2722c5350a5239129d9c2310855014e31a92f4800f014c0034eb782c2435a75ad3b307a13ace7598eb70a5e3ad29dbc28b1bf54ed61b593b386f60da29d8c6271f4d4ebe7188487093a38fa9adc54326b5391e72386270c523e227e8d3af0a7614c47e853af9f8214cc7dd53ada1aa14cc29d8f829b0b00346c246e58d7e1b929d5ce19270b37bc1678e029efb4e147c08f7d1c1d4e169c28f7d08ca38429c2d3851c293df6234846b1ef94ea60da90bca7431bec9d053a78c864e96315865ca7472d8c1f88aeaa5e71e8c97953a18de616129cfd30f236e04447f0933c82cf16142bd81670ae14e76350908126b14e6e17e933aa61b090c986539985aa39a29cbc17904214e561168a6a9c531b5471453938c46092a9c8c6211ff14e162338f8a98134da43ce8795270a30229c7c21926a54bae7af8f6108ce382a74ecf871f1a119c70c4bffa5d60b6c74e44d597ee13545ff4e9d9d3a0b64975538d9dc20b9c7385383a01e4e0a9c5c48b093a3dfa9c4cf37059e3b7276fcedf059e3ce29c3cf991e760b3c77053858de61dea807d00f1e7a0b2c771534b9e6a0b547bc501185a2404479e4217842e4d2a9c1cf351ef20b3c76d52c18f7e329a8f7d1ef09d24b02597cb2f09d2137458f4b2f9652134c597537b8b56315a985c23d049a0092535d30b032d297652e8a6aa6a71efc9bd534ba6a64d2a9c0c3f5181d4dfe3d587a9025a147a586c3fb07de2c3252ec3a314b94df6007801d018d4dee276868521c12f7e65381cc95b72b6c5ef83a315354de6127868ca6ef1f042125375872e0e8c54b53739cd23ccc1668ed8a6e31f043594a9f953e3aaa9b7c1b921834304358536d980e0e5456c5129a25241e29b5c12302ad4da633492aaa6bf0a9c17b534f8f7e4382988cd230bd947be61984e7188d448e1128fef8f86448a668c8a3224d333e1d6930719a12c0e1d6930702e24bdc8f78cce94cf430c98890bc842f4d4c10e821714cd163639e819f0b6e) (ReplayFast.packedGroup 6 0x236c3df82190be2220c45790f11d2a233a2f5d47711d2178c2d1801f002210f421f822b063a236c204940711f21eec38088f70d3613842f5887f111a1ce43a086bd11be23bc39e88fb0856030c96645eb8f7617aa3a0c43d087e1ce43a086bd11dd0c76115921282cf44b418e919528ee249c47588f711d21374479850302ce16f42d288d1239e23ba0b3c439087e3fcc804852f20161ca40b3492791ee51dc47484dd087610f421f857311da114c49388d10a0640047fd8fff11e616242e188ef101623ea493c6050c1a08ac90c865c863b44b44939107063927f674389fd0f7e280a743c7b90f7627ea4f7c94b13fa243c82c89ee863b0c744ecc3bf21610c768e786050c261a2c18e8a051d0e406440dc68513b10c768e7931f087210f4a46831d2436206c4eb548da39e4c7c30286130d160cac3419019887210f421f8f931f3e3e8c80c8f86a63f1814309868b087a10fc4a78955128e4c7c3418f931f3e16247d1442b845610aa493d12d003e00440608926a91727ec2d589f6a913138c27c89e2a90f1e442165485803e184c3ce8749057e0c12493c92729071814309868c9fef10f421f880a924f10e421e889f1fee249c21c843d113e24f48748895063a02cc7354ff7887210f47fb94830c0a184c97b8690a907227c4eb4ff79fee1814309868d087210f444f92f713b13fdea3b86050c2610e421e87570d16227c4e88927064a033c272869b1fed52060aa855ea8ff0cec1b1512d9392238c19289b511c651dc4dc89c909ca10e421e89c50a021efc896867d1c8151f60118019003e0044a3dc47313651abe35789b2a8ef1aa4a3b547988a61e248aa5477887610f407284cea8eb07f40fa81de82cf10ec21f81669b531f0c6d451cf8356473aa36c79d099d1e0e0728782a7bb089c0a481dea437007c00880c2a29f0cec6d540338c4a00ca6d4cda9281944460d2814303bd42b611581dea07b13b434093109d1f3a3c8e6407d8cc2191c936921b25924734856864f01ca42bc9e8860700fa180415f83b1222101f602d843b001647c49ee8413045a01f481e8195014a51b48a75185a39a461418354738eea1dbc3d65323910e489a90dd21b1461456619d838e876b0ed454a5083833a17041fa80b92105218643091589663169c2e085b91661486e90d86609b8f12ac2498dc6a277170c10c913a8e1719dc15e464f8c9e1c2c936521ba646041c90d8b4c9b8b12a42498dc4a8e316fc2dc8b8ea647016c96480db169a205c1189322a8df19a433587aca3f7056c1ce91faa8db04ac012546b8b7e2e02938d2710859483e0fa8205241d28761fd8a1ca68719a433791248d9347349a186c8856b0ad43519124959b1c140ae8acd22a51b2609083028a471b24291447d81be11f2377c6e90dde186aa34d1cd0241519e3379466a4e307dc1834ab1a4e22ac2a33cd6d0576028c183447d88fa41128e0c0d9060d4266067909923824ff2357c4d70d5d4b96337907086271efc27983128f1f1024380878ea023059497248bfa04222fc8084895912a0b5c93c4895912a3b8c1718e74a13f1c5c84f463b8c7603222cac6750b2a1212a32c4bd25a9518e36590af09015186301865888c312f4230545f84c60c1a917d22f0ac9450e3869142a8bb0e5418b93a296d716dc5b5545b872a466a8c7d18f14560cb45bb518f86520cac52247fb8bce463a1eec3dd0ff5197e30586030cbd495e8c5834a8bf302e42fc518d8d064c4267bc6bf0232495a56ecf331eb20f547ae41e98452077a092cc0b15b903e601e812481e703cc0f480f88e471ee44208843115e224c39148058812056c4024cf389da4632565ccf315b22b0c26b8aca99e733dc6794cab9a5632ac1418d0ca35b07f41f4458f8b4e11cc2f891ad0b1d40fe248903ea4e349c456993ff8f924ffa87fc74d21fd5166118921aa8af02e434382eca8ab1a1455e54538cfa1deaa28ccff21b1513e27c90c121414cde15c80a3266d4ede13e827f1c153c769db8f1c994f0c6434e87bf27fa13e46534eb39fa23acaa26ce29037526ce4da89b300490cde08e8336a89719b424254498caa195c30d4c1d87fa0fbc60e544784822832977c3a125dd511656e839f1899510e34286871911325634286871929196e30686050cb5510630786070cb54fd630a86070d114bee30986050d1148ce30486010cb1447612093f4a1eb10440b492fb1b571c341c54d4d867a0e1a66cc79d07d115168ce81dc847308e4027817924650bce1798dab1a9a0b84164854519b136e6397911c9b5f00fc14f808a9b53211444392289ac32c8462f85c318b134960249096998f36bc6d48d611a4a44cc66340078472001a6d7cd611a5a34920d9c5e70bd206ca663cdaf198d059e39781669b5f179c2f48467036636e2019c52f006643d43724d998c4e36bc3724d619b320b5c6b0541989da5062a1fc1190a661afc2865401a7fa41eca00543d83ea10ba841c219210506ce323845c835f06cc0d7542180765082a1dc4cd01b62922a1cc29b0cc150de1188426a86b180c9f25433836a1d4c1f454318c8e49b2a17c6070c321bf2278ca2509e22e5aa16c62d0df911663528459099906be0d78024a0af0e7482b542b898e13243d182050ae150a63a385a0a2af06d48ab474f8e961d3c30d54278c4e14ac3ae86e4a84b036c266533da602)) (q (ReplayFast.packedGroup 6 0x44348ca49ef872205ec3d7919493cb50740bd49d39f4640fc7c849cf887610fc4d281bb130517e63cd877c833f067c2da83fb0bf127267eb8fe31fb6123c7f549c58f72415a4e0cc09136526fe27c83250d6526ee60491c09373219c92349b580de236a4d9c43b087a24324cfc5cb1fed265e2e88439087e1beca40498798764dca4becf331db20b3c7b4422b803e0044115497181b2517a4b0c5c321a52546186832312f124f64f39477130124e604190d68d3f1a7c98d492f89a24d622c7c58f127924ae19d836487f30fe486d431f887610fc18f4929835242b2493c5a90b7e274a492c7c30f6e27fa48cc4fb0a0a243606d84ce920b0af450648fd8f820c5c35a48f98d361a744ef947712e90c66196831902ce05ec481881712f9177606780cd0bb923be196831902ce25c2455c62908a920ae31286c1066e20ac45592ba91d71154297924491cb1c341c448e383520f92463c81702f522363da88c690cb30248924839882e1ebc0bd47ff928a114c4a047e3852a09d23eac33b07120e1c3cd91ac8d7b1a7434d85dd92ca51dc4e842618c82098218ec35f03c506e63cd877a82f727140bd89250432059c4b089c9136a068e34e831126a505ee21d817b034626e421e81b9139e036c60484ce834706e44e78167034617744cf41a382ce258421e81b9139e28844e0831d09a227140118019003e00444d985a70345177600f861308170af48cb431d938a05ec0dc89cf087210ec21e93591372136c4da831d124a28844e0847320063fb42e8844313750c764da89c5087605ec21e93591372136c0b3896101a61a7c2ee81b9139e102c30b8023003210e4306843f043217042f6887f10ba12ec8908453138226fc8ab8ff70b961af40dd834b1376066413b898708861f4c79783711f5507c63428e9c82f727140dc89cf063a3fdc4e081f1015a059c4e4896111c6008c00c801f002205ec2d389b2863b07c405689c911c6059c4b085a302f627120f8c9c51392238c0b3896103e2168c0bd88e30372273c21f87d5138240bc18e47d591c61f8c2c3816712c2272447185a3214221fc84290ab054a06e44e789b50baa1f548cb899e8fc706e44e785d1063b26d405a892483e3238c0f8822302ce25844e4869d20360c7433e934e8d7b10f421f94288d5f174432dc6fb0f0107c627c89c8837306e434389b4837327244e281f10b46196c357816712c21a7418881b883e327140f889250eae059c4b091cf138216a497d83111f451abe21d843d09a213849ac89b88cb7059c4b0869d11c6406c2c5c22309f24c420f8c9c9138a08644da85c902ce258434e868109da3cb20b3c167241a520c21e8439136a007c00881f1018e314c26cd47709f507c60b3920d28ee26e43028613139207c44da868d0d0a10f451089c1136a11cc26b90051f263f8c21c843d1fe210ec7fe82dd1d36040c2338e3e83e3059c90689c90c0a184c4e7868b02ce4834a3b89b90d0610f421f84d907ee267c8ab81f1138113660b3920d28ee26e400f8613087a10fc7f1858b057e44943ce86bd09b1162ea3b8167241a26e40118019003e004421e843f22ae51ec4e044d9a8fa270218ec439087a227c4da41f18046006400f80110d5d059e896816709b207c418e422b817e28320f8c22b03e251dc32d858b125224cc49687b30fc61ffc48c47e3a8ee24a427283bf12564b8449787af8f9210a22c5c1f10b46501c0ad821b02ea10241b694770032183421d843d087e42c487989fd07220efc3c987910f2a09d435e920f060e15c406589ef0bba52242f8887f110a21743e986930b16253c7308a028b171ebc4a08945128e254489a858b1bb11ebe10d806d1ba5196e0f885a328ee196c432890d12261a6c858890f077e23fc1958cae8cb723f41e09230845743c488388fd03e2168ca3b87c7085a4bdc115431d89b244b40b381f10b460c743d787c70cb611e4a3b83ab045610ba3d7d477087610fc3f181bb08f20eac41c892d129e27cca03903300da057450187af074a27eca44916a907351dc41c888d1252276c4a094071a1e2792446c8390ffe42c448c47ff84361ffa41cc7af0f6640cc49947ff8656033c34d91988457086c1158929123224ac49680cf00da52243df87ff0be11f8e10d9477123e262c4cd9407132e1ec485883bf126e01b44ca80cf09ca1a6c19587e2863b44b426c8839063a247c4828865878242c241cd10721e223f218ed12d08f213640b381f10b4651dc18e89291266246449684e50d360cac84e88a1110e4284495431d863a44b240dc68d18a5196e883891e89b344b40b3865b09b11ffe19590528f1f17742f189de8e8324e48ab894689b307c405981b7003e004405f85a328ee1814309868b09b20c9473a868310351366059843d087e278c50284d908021d044fb9157135a27ec39f87ff22760b2441c4741842a067c0e487fd1102417c4fd44d989b2275a39cc1b70bad196e896941d25ee0f0c32d41f183e223ca2f5d477253107c647b81f127fe23e222bc683246d0c7e46d81bb11d907c618f88df0f7e168c2f588d1043251dc47484e10be222043fe874103e10c7e3df85a30bd6234410c947711d213842f888870d36178c22b831f11aa11e43c788da863f0c7c4324457887e10f48ab88ef0b461cf447d87c70e72115c1d581f3085d1d0605c88e48e73) (ReplayFast.packedGroup 6 0x314c35e85dd269e0ba407a41f181d2181400f86130872004421e850513aa030c40d4147828e11cc27988f2828f051c4798007121e020c06786050c2610e421d89d50d1a07c2115c08328ee4b620a3d1950f8a27bc06786050c2608947f7831f07f6051c11580d9290a1bcc3c3422b93de1f049b3888b108e089406791950f8a007c30982bd0456465c3a486670d3a1bcca29934e845727bc1128007232a241c4ae8577181226944d9869f1345051e00f861307e2237c20588d0819f001c1c89195019e059c0bd87c90d5a205c467830f1205033e0a38319000e1f7ca3b878f083a106c1c89195107210f421f832711fe25042bb857909be033c3ff89451296250c3c494790be624dc43f870d10ba12ec3c6878b0ace158c0f58509237e1d020a3d19504560c643ef9477083a106c00388cf11aa23a42bb828d11da23cc22985eb028d0c663ef94770456107420d8007232a1c6c52783f10632244c4f185770772163a1f8d477149e001c8ca88cf11d223cc47b85770772073447683f111b51f7e80b822b84561ad630286418c1a1972115c95128ee08ac19189e2845708ac04180d921f213448ca83b90aee107420d83230b1f26544fd91a713e50fc68d791548457001c191891281a7231c8ca4007800e034c8ca83f10c82163c10f84f30456488c0bd839513060c7e191831e8457001c1c89195045644340bd46418c0a1834320865c8ccf340c48e4641800e0fc41c880d313fa05ec10e864109e6073444288930f82007c30982bf23760c8c7f786b507de1a744ae464193fa05ec3e089a911f211cc1f7832319461f5a1f8c007072227f44fd8641000e034c1c8817b073e253c10f8175087610fc0dd857d0fbe26b44cb892d07e2199a3efc9ad140a0fcc333c43b087e06ec4f987c3003e184c21e82bf237625e434f830d13c624bc7f746418c8205ec1ca89948c83001c1c889fc8b1f001c8ca899107320e544a584b9a44605ea239c43b087a134426e84f326b2277a218c4f31fdd0c7e1f78fee84570e541cf893681e34edc78e40078c0a183432e80d30722465400f800702ce0e54078822b136903c60b3843b087e03c418f8431139e06ec6d489908863059ca3b89db13e623bca0240f182ce0874a3b8019002205d40438439087610f4218898b11b6033c26f845308e638b471d80f109262622218d195003e08ae1318a03040a4592003c58f097200640088175010e007c069861305820e448ca872f0e6609e43028613000e10c480d92f721e61a2c1154431a32a1c6c21c843f1c2e383c70d8def1c8e025e35f88ea800f46543978431087210ec21e843f052a280c47281f506a6486480d8e031c22385c7078e131c3637ec6f486bf0c4a00dc04b86670c820464003458f8b1e01bc46c458f80de23dc188806f003e034c30982c111be0a9c2c747638f3a1df22c7c43908763ce42338f368973007c0698613058200640088175010e0e4430b80230872183421d834b04ee12e40bd858f0fbe237c46c82a70ec621241b78f1908ce3c6a424c43908763d0c2338f408fbf0e4406984b902f6163c8ca80190c1a09dc0118617069600440ba8087003e2124a03806f123a02fc3ef48498722034c25c817b0b1e006430682770046185c1a5801102ea021c03791950f92007c30982c107221d8c819801f002202fc15389210fbf02cc6ed836f1bbd1d8e702836f1bf1163e00c801f0c260b040088175010e260c4da88db12b2163c48f80bf054e02cc6ee458f8c0a184c215899b0d16265415386831c1103de23280f689730e544da88db12b211cc42484f7132911ce349888524522642069c9ef072a034c2c7847311b612e44ac89910f8626d427a923a8e7b1f7c42444b9a8ee262c4ca88db043a1f0419684e513224c4c4428693136a03da239c9ef072a163c4c889ef072a163c21f843d22ae263439e898b01a6265434d821d09c2073443f885d097211cc4c4473da8ee26cc4ac89950d2a30244c48991062e266c2d386812045163e1c889ef043a0e7c2c784d9a32a0cec4728263229e07f400f861309b1163e8ca839106761c34997843f087a455c4a389550e7a252c2d490e906c60ff436c876289b30af41f240d38b1e27bc1ca8391043a034c4ca94771316137421f843d22ae26348ca84d9131211cc7c788391fbd163e0ba89ef072a08741cf80d328ee07b420a843f087a455c1c891950e1a0cec99788e504c642e44aa89470f6e1cf44a584db0b1d034e1c8919514421c3443b932f01a521de0659195003e184c21d843d019a033c4b3914f067625ca069ca210722249c51080cb0722465400f8613087610f443b896511b2453c19d80d312e707f4267879d227d2596510896512ea034e06989de92cb46543868c3a924f465400f898111f6034c8a7833b13ce07f44b288e490ef28841c89195003e249c43b8979229e0cec06981fd11ca278c4b2c9b30f3a4e6c1f64927a32a1c34065843b087a236406988e928da28d243bca2103da10fc21e91570722249c4b985a921c621fc43b912f12ca16a4871888511260e448ca8cf308e613b4340883912ce4dc434a89b2924f034c18b869d232a1c3421f843d22ae249c81e89d1187726cc3ce8a34944310ec21e8959019a034c46d898b26b226cc26889950d2a30244c4892513220c5c87086811335280e386838c93fb))) (q (q (ReplayFast.packedGroup 6 0x9047748fa91e8a072479242478756090c11f8389070e1e4ca1e4017848608fc00b83b512ad005e40b83c104ae246c1f8895b21e225fc39f897b12ee1ee40758017047a181c30a823f0d161a0c3b088bb106e48b41238ec906de3bb2123c0eb12f60f044bb87b9002e0fc44ad90f112fe1cfc3418761117620dc30386150d16095c124824684af090c11e814906c109261f8895b047e246c916917506de0b0c791424784823d241618f6883930abc1568333066209241238256838f1bec21590f12485005e00b80eb87e2256c1fb83f512fe441c48d4017802e246c36c8243047a501c4bd836902aa25ac36e910712fd005e36c8243047a071c4bf81c912020d8c1b48391077e0eac099895702b6429449a890107e2256c00b800f11ae02140368cbb01d638320e4c1c721e225fa0e3c3f112b6071c20589010426106c09981c907f2200446182d512ed106e36c83c3048608f41b3440b902e071a16ac7b308ad071e36c8243047a25ec36e896b038e24040a783c106cd071e0e381c98b92258a0e3c21312f61ec41f8895b0e7e0674121823d039224d41df83670266071c34389628393084c4bd87b107e2256c121823d047e0e940e482d512ae427c1d5896f06ce05748cf42d587e2256c4bd87b1042607241d280732335072639f819d0fde1fc441b87fd112245d40e482d50ec90fc6121824107ca07cca4383e681eb06d407a43b984860904861432f800e036c20881710e2e11b47f0935d013a043a18fc7690f0a1d9a18cc00f002e021a160c73d245108ae00380831d6d07c6380815b0fe620bc457817f04b61c7c099921c82f7192414d90c682cf15a4408415987d20f940a3c6771b2904f637f88ad10c503de07b93cb1f22121c7c240f79f1e3e5c2478f8081eb090c120875307d9034e2d0859b0e8e176a066ce6f1efe12ac7c940978f8232e200fc62b0d1100461329354800f1ad4008801f019a10e40038f5f087e3d9413c91950e361cbc14f8f6b1c8e025c76c40238d7e491422a401f878e4652008c011232a0c8c25c801106220c94191816711b1006611184f9230500468ca86b5078e00440038019003e184c21c860d087610f421f872f132a034c7da80f513da15cc4f989fb02be114c4f1947712f209dc793813d0abe168c0119157057a27dc7a382f101ee34fc496940702f503de00889950812001c17882f51a7e223407b4023827a034c8ca86b5078e001c21c80110032183421d8fb501ea27b42b989f308a6278ca3b82771e4e25e42bc872f0c2e008c00f861306960b041b38f471b5e0bc4975413da32a1ad407a89ed13f6034c1e380070872153c0aa8fbd125a522c2e1899f140903d621c91950d6a0f1c003843f01a63eec21d8fb50e5e3f046be8011132a102400c801f0c26183421e85271d663f4429580f50aee063c0a489f31d2627ec70f892d02be114c8ab84690432278c4d685ed28ee067443f897904ee0b043e98f2705ea3d1a07ac913027a27ea069d1950d6a1cbc1e380d3028e03d414f836281eb001c21c843b148614bc07a413d80222654003843b087a10fc0ba815b043e287c09e857c828f465435a8011132a1cbc1e380070e3610ec21e843f13da15cc2bc89f313f6244c382815f043e051c7e18fc71f8a2b348a986bf0c4a11ac43a886d0dc61fe443f88a502fe17b443385f6828f00448ca86b5132a15cc4f9815f0af2244c4fd83c7000e119c232902525fa03de4f28a0481a746540088995000e0cbc07b89ed0ae615e44f989fb12261c148d4821f106221cc3fb915308ce034a07bd1950e521cbc0038439087610f421f85271fa2407407b85770ae227ec4898159278604f6268942b26c903de21f843d0022008c30b834b22ae0cbc4ca800713e63a4c382815f1fb1034e003919a802346541d88010819f1f0c09e401180221ad2066c007087210ec97540118022033c489821d000e10ec21e89fb0f8603344f1947712f20c342128845110e17cc268935909ea23da066c4db0022001c50983ef09b226b2008d19502f61f240b3801121ce50f450140118022059c8ca817b2446033c21d843f0376001c21c891313e625e447b815d0436033418791d900de1fd470f8e210d2603da008d19502f6033c00c801101a6488c04340d38032004404540cf81a6033c8ca83bd000e465421c843f0af2063c4f6872f1d65033e0b29195077a001c2bc89fb13da28dc06785df125903d60038439087610fc7e28fbb08ce3892067c165232a0ef48a78a372771001e302864113de033c00386050c2610e421d80f50d1607c411583fd0632243c4fd8083028d0c664f780cf087610f41128fef09a24d649b2422b93de033c0039195087a10fc4ff8917140a0894279831f1fde26c41fd91570af208ac49941f193de03d4492919503e215dc18c89ff11f627d45029099194e24f218cc9ef019e0ff418c88f711e60894218431993de033c19088451086221c449922913f623e427b909c845706a42e993dc83e31814309868b019e001c00c8439002210ec04389171226051e3418e9c81eb051c07a89ef000e465448989fb11ee15dc11582250f8627cc4bc869f1382278a0a3c0f513ae03a4008801f018618143098439087a1a342828c5281eb051c0f889ef2452221434984f70442033c7f780e90c0a007c3098439002210f428280c30d1a) (ReplayFast.packedGroup 6 0x2eac5d48ba715e20c8c86f473d8dea1bac2184725807628440128101267d1c7e0bc8cf68e130464298850a8e03189429a84a70eb21f4443d46ff8a7e42a2377c80f2725101e05984068dbb1ff4a0a46c780c6295a35ec5bf28311ad63e38c388d5b02a433c82bc8d3f06a40f4469b87de448a333c22717da0772124c69b06460922320c0e3004917361fd911e81df02f494940058b9a06ac07740018002001409c450d82321432033c60f0c92191c03380248c37010c04e46198e8e1dea04ec09d2661001e00386ee8c2f001c8e840f9800e03e2309c0072891183600394208c0f001c3a741af800e06ba2a2c0070a89181600393f68bef001c8d045ed800e46722f5c0070e11178e003940e8bbf001c8ad45dd800e3ada2e9c0072619166e0038cce8b1f001c5814567800e4c2a2b1c00725e1157600391a28a93001c9a64515800e4d42284c007262d13de003935c80f7001c03d44df800e43ba26cc00720d912ee003915c80ef001c03b44b9800e1f8223ec007242104fe003813e88e7001c83b446d800e3a6222bc00711951156003887c888f001c84d443f800e422a21ec007205510ee003903082c3001c0b0416b800e05aa21cc0072051009600380248863001c30d442b88560b0c732442b9daa0b1c72b4421800e104c8d2908901d91076090946318aa1b1a20dc243047e0ec4472440b88a62182204c243047e0ebc54a401180f200421fcc69d11f90fc613d93b68627087c18943ed844a50021ecc62d279d0f5e1d8914e877743ec65543b58aa2111a0b4c1691a990e1e3e193cc86e31a8423e4333800e0bbc00790ea86634c9441643198c321452186c441275d0c2e9ce94248557105452e425f8b8e31f212ec7bd0ef109560788ec11db20a146f742498d0a4efa11ac0db208907c672f82cb1ca100663df80188197090c065823d27d61bcc39b83628393181c307865c81eb1a743df90ab104a26fa065c00f01960a9c07a824127ea07c47a840cb8392032c007823d0482267418693f5270507c6120823d01ea003c1538ecf05b619f49c141c98392090c12083e503524df20e4c1c901eb03d4065824304820ff420083b511c6248a07ac0cb048609044e680f507de0fec4d788e3126103d600780cb139a0c3412080f512a607c412a899904be464c4d741f1801e032c4e6830d049103d606589cd047a03d41c883ad078a0f1c0f840f58486003c18582a7055608f41b1872f047a090c1b18361135e03d42a4825f1332032c4e6800f046a08fc503942f072e15747d48ee91e4a3ec47d6825d0c5220a2185c0cb139a090c11f82411e2e3cfc7a2836f1332052c54a8a07074624520f8c999122a281c10e87bd084207c4420414b848608fc1dd88e481df089c0a581de8197032c30386150d1603ba065c0cb0c0e1854345800f047a09044a6830b2705097e121823f04820f9c1f2879b04bd032e90480ca81df003c11e824106224e0a065c0cb047a090c1b1836101de1554a1740cb877e003c11e86070c2a09048c0868b2705003e007823f048246e406540efa80e090c11e83c3102e0d841b186f72485032e065800f06621402065c00f019603bc39283f10666138c47a40ef81960fe400780ef048608fc120872524720c0446986950f2a1e7447a81ff03ee0fb499088dd047a0904470822506460fbc79d8ee1059e4efa077c0ef07f2003c11f824124720c043ca81f7063210b449d4319801e03bc91c87a323b6090411f830103ee1e743d487950826181c18c898524324fea18cc00f07f2032c077837107ae271c3df8387047e48e43ce87a90f2a03a4209823d0c0e0a8c18c93fb28f215dc4de438787220f141e38909070e272a1ebd239048208fc18081f723d90e1e43592de86e348e4120823f060207dc3ca8331136e4c8449f40ef8196088c00780ef06e20cb47f7800f019603bc1b8832d048609041b9cf5b07aa3cea1b8c3d3082a0ccc1c392390f46476c4c98a13072a0e5c4888a010aee51e44f840ef801e032c0778243047e090491c83010f3a4a244d5433386622782077c223065a3fbc1988333134208f4120837101de0b4c1728ed486e308f412082d105c63b52065c00f066227741fc894913f21a6c2f18243047e09043929239060223c41f887a30f2a1e7406581ff03ee476c1f6898f134e0dc499089c286e31024121823f04820cb43e082211eb63cec79083d707b20dc41b9900c86431edc19043f98c0e183c13c865c87e3003c19883f907e223c21fcc00f066213e427289dc87e3138447343b98b86447a1dac9cd07ee26721c3c9c707de26aa199c24304820f941f381ff0f3a4472198c0e50d52447216ac23d0c0e08fc307865d055f1cdc15141c78d1a08f4a23400f801e08f412081c727060abc1619332855f08f412082ada4063bda0e4c23d0482072412382579caa0b1c767424785860b6473141c9847a09048e441c78c0e03ae30a868c801f003c4af83ef07fa256c1dc897e803b13b400bc5c1223d003e1238957002e2404007897b073a072449a80eb048608f4303861504820efc1b183611dd23d140e382cf0d163eca007c1c9126a091c4ab80eb0486007411f800f0f920f3491188d72066246c05f80b31cb639ec1b78e768393005c480824712ae03ac1f8895b119a0e640e483c304f25102124c23f1e3d0726121823d047e)) (q (ReplayFast.packedGroup 6 0x18ac22a93d88d8f4f9437e406b80d61b1a392c06b0e49108603584208e5701aca37470f80d651ca366c06b20911b1603593368ca301ac92b464d80d643d22f4c06b0e1d179e03593fa8bcb01ac99f45ab80d61b322d2c06b0d89156e03590148aaf01ac86444fd80d6504a251c06b22c1125e03591fe88e701ac8c5445380d6479a223c06b08e504b6035812c886701ac404442f80d623221edc06b0c990e2e035872a863701ac223423780d6416a107c06b2095047e035811e841301ac3d6420380d6083a0fdcb3d0b5502c62a9863c80d707ec0588209040601ac2f492c908ca3412104c0b1006e080c03585e70bca17a4232820917861e3c3fa8d831b7e189429d90690fde21444268d710fda223c64c8db702321afc67c8138841317a42f3806b1786080c05884650bca12742438dbb184636ca101c1fb092e08241018d068413125c03591331a3e1e3c6c382871ab1080e1018cc7041214f424b8dcb0232149c058803700d644cc68f87f51b9e36643ab82368413125c05881fb1a0e01ac3c787f51b9e14ec31280371b0e08242f387a50afa2d3c0ba871b19ee372c6768d730716128c1ed817b06de34c211bc0b10c52080c66385e50e72370a106c059053644e2058c0b100d6080c9d68cc6816301ac05891331a2d07ee03582031a7a331a058c1fb01621f8a0fdcda300d61e5c0fd85e91a9e1e3c6bf842f185a105c6c941b38c16180c32e40b189fa01ae2ab80b100d60e441018cc70412179c0fd802b0516083411b85270a9e152c29e81970b061c6c0d987f70c4e0c6c92842378bce08dc2be431b8ece1afc2338db6846f01ac1c88203198e08242f28a370ba908361018cc70ab601ac1c887fe81630834656806b0722080c663820903f608dc09981971a3a02c468b4237841a32b467881b320761e7a035c20d00d60c6c11b85a51a2d08de106806b195a02c60d9878880d70c6c3bc87a90e6e114c3288441086600ac11b8203198e179c233857b0b06149c2a6853d02ea06cc3fb8db71a0a046409b8139080601ac3f480b10f9d114e3d4877908a6119c0d98cdc8f530c6c3d487370b4a194468047a988a604cc3d487e39a52336a3d4c203193e331a3bcc453194a0b64659445388a6155e1068cad197a0b5c659445388a60c6c1068203198e155c0d987790f3f345c3c4c4671a351de61018cc70aae17a46c087370ca206cc1018cc70bce119c3c4857b1a0a05d429e8db71aa60a2409b465184063454663445389a2080c66385570366114c3cf8d9e88a706cc2688203198e155c235879f19810c6e0fd8209063604cc0cb8cb70bce114c2be431b996e33ec0d9903b1b06119c6bf420d8636083440d8cb708a7080c663854b1afe06cc2338d82841b206c29387f50406331c3d4854b0a7a153c3f18825036608341468d670ca20a3438d8d4f051a189438f8d5c841b1fd441281b310361c6c3bc8203198e153c2a587e30a7a083441485270bce17a453c8a750fee114c6828db71b3e189467b47799036080c663854f0a961ea40bc8778904b20a4674420d841a1ea640d8203198e152c0d98cc1092e1e7a106c81b0406331c106854b0a9e1de60d986519a0a119c680420d82f20a5410687a9060e1de44148825141219423bcc31b0ef120a640d831b0406331c2a78ab6904b08340fd85e924e9206e1018cc70bce1794412881b0af9209618d82090bce07ec0cb857c903705242ea47ff83f608240cb8da68ff343fc218431b853a1694318909103f61cdc1068797085a04240d98ce9075e0c6c6a78cb308ce354a18dc7a9041a4374183831a8b4b080c663854b0bce1cdc2bd455b8ab616923fbcccb1b62119c6df47f58406331c2a685a48127410443380928fe300ac1458d988fdf41a44258827022e1b04929862520d2100c426839d25191f8e3f18037005a32a23f1cd01005232fa3f0c36f066d1f7e32487e28ca317a428186508fa7192432e479f8f3e368c2338cc28f3f11942348cbe8f1f06543c4c5e70e6e160a3b0c6271a3119465278d58880741a401b84028c3b22ac31491630c3916be1d0929489c7138c63845a58e5e2d3a251c6b90d7e1b043288d7688970e545fa4203894616942d181fb0406112c3c481de8897168c0fd820319aa112a2d4c155215916962d1820327ba128a044cb830b522dea009c0130111128e3b084a30b461e7c3cb8c388897112c2f285a518c231a42d78c588f13168c3cf879702aa1df437990ca8b4b1e242dd85a518c51e2662f85a918ad1e1e6ea8ac08ef31e5c0fd842e8ec3112c2f285ab18d231842db8b268b5712a459685a9164912a62d585c318c5128e22585e50ec2122624485bd26f5122659285a51641120630886030d19112e22585e90946122424784811b01125e2f484fa8903120422584a30bd213ec24b848924be338a240c481089717942f48c97089611fa251c5e90946368424d8d74894717a427d84a91b82497c2518ce08ed3002465047678d7e1b046d28ced1add120624091050ece37242478dac8ecf129c24a8da0895312a425084951b8112a66e484891b9912062408ceb092e3722240c4ad092a3382225c6010bca17a48478481089612a46d684ad19b512a625384a919d51d862f2876116662c9c2d68b3a8ec31794690825f18b11d3e2df840489cb0f0c9d944e389c6139464047419746) (ReplayFast.packedGroup 6 0x30c95980c685af0b5c1fe83fb167110861fe8a1c85b703649a184f685b3041443542d7988a100458a42c380fa3a8c16f8ea084af285c2008a44848f2b841fd83fd15dd021603e825724f101f600082d705860b6c16c82471d163d4404f808501b201f4183922b00624c9c98e82af04d31e74065803b020201e42b185d307d101f604282db05ae0b0c1238f5105b23a2c000874101b2104c314807d1c56487c233846b1fba3f9c0328167198a1bf47f48fb31d7204640bc8531249901f6081829b1fce01f42328fdc810b0b6c16b82c3048e3d4416c8e8b000202143a091cd04d238ac235923c810b027c20980cb05f60bf40428e2b243e1d04324809f0c52119c7ee816725c63fa42178eb90a62046406281b71b85021601d829b00b203b4210808490d7010c37e809d0f11218e5088421844e10823e3c17304051cd6319931889ef294418344b78bd60c6a123c051048d0cbe9d388a70f8e49c2123c001065e0b5c161824724be3d2c00090af09fe495423584651c0e4b247a6432fa68629448924135a20a3bfa087d1051ddd0006000832f026a043c3158734865f12dc000927909ee0b1416f8ed71a4e0cba27bc4b724f200046898ef705920cbc767413580022d3415084b70c5621ac162886314de497c6f684f708ce04d4769486b8c5600045a682a1096e37cc4318a6f24be13dc2338ef1026b191c09a4863896e095e31587cd04ad20d65e3832306222ee23edc2c505be3b5a12bc257058a0b7472744f79dde0b1476844b780020b5c16182db05b213dc25b4741a20a3f6a27bc10f000218ac27b8735846242942168cff0e6a196227bc2c305ae000427b8a6f24be3d2c5a682a11c0e119c7a687370e4b191c96944f78c560b5c3e68246896f3d446cd8e8b065f4c146ca86090c0219dc1c58658821f000452083bf146101d6118810e80030cbc00084b700ea365433b86010c124c14689820e896f01d4197805124f10cbe03a832f1a5e4c146ca86090c0219dc10743a78d9a505a197c2db00020b64745805100e909a601d92ac830f061c0c9820280eb000443b82691d9e0b241638ef71caa497c7778075054637cc324862b1a26115423584671dea12dc7784075800209a4767820d1d8a0bc41638e5500ea040c77a887700f203ec080803b286e0b2477b925f1dde344c43580cb08ca3bc4964864728624b8c7db8fe1065e4b4c2b9843f09ee1d041b78ee680eb09a40008ecf05923bdc43b83a704d2000476782c700ea3952134c87700020b0c16d82471ea2497c7a582690546381c324862b1a76115423584671e9e3d3425bd2d7041d09a613480010586091c16d8f5110ee040c041807924aa03ec08181010076497c7a58d3b019611947a692c90c8e50c42b68fb70e4a10fc6c2426980020b0c16d8f5110ee09a41d3c2a30c92290421483478f924b4a134c001048e01d601d8a41246242c4939400185ae0b1416f80011dae01d41348d0b0c561954346866904ef19ac1074269858a0b5c00082df1dae02fe31592a10cb101d64398074811f1794061407585ba0b1416b80011c9e290485880c480030004028c66f2555009e5e083111899000643b8895013e0ae46ca86770c124c1443582d705be21d4356841710f6023c0749437017e0a8c6fb82690012009c021804704ee3a8c77f836d02f20e9c41a87eb0fb601d402880011e0614c40b38f0c84d30b7c16b8f07112a105c1a380d704d2019403084cf1e0612dc22980c6896f04141168f09096e30f45f2839d155d0d1e065802504ee06b41a38158817f027c15c80cb007601e42b180bf02b1023e44a809f253e023a05fc3410049023e4468895013e0ae46ca860905be0b5c693886b01960a8c6fb808f017e28240bc8ea32296010c0e781590f12218c2ad40bf90fa02fc0b081a9218a1e2409f487d8012010c9f68276811f225404f82b91b2a182416f82d71a4e07cc0fa81f702b210bc75181791412089c047800910f9223644a809f0572365430490b1084e023c07681f300120a8c0ac887d867609da43dc2df05ae349c366487790e628c243ac281051a3b241068df690d721ac16b82c505be0b747668eed14de394a439d437169921b62f6820290d73ba416182db05b23d147d98a6f1cf51d7e3ac875f1ef5218e1a382b7004900be7d18f931cea00bc7cf486197fe4e347cc485d9dc239c41718f7290a3302418d484983f2082c08744d589e61352092cc0b24ba049241cca83152120c6501838d0c8a1962416cedf1f1920a63138cfc904b090c27b8439024e080a401ceeb1ec609ec794479785020a1c763442b90064e1a166d14d015a10ac77082cd1e75136e26e84db192506fe20b8bee8127181c2cf402f823206fc01780930fca04ea0c4c1ad0049060e0218183031217943cb80c1039e10ca40dc39507462fe2251c4a323d512367368f81091a3dfa404ce4127163e4c2438f868fff4e7c7be47f789e645ba3fac1f722bd1fbe34e935e8fdb4b7c83d8a3e8fc721a471447cf8c8e4b8a3d6c141029a0cca3d4c7a909e61374512942517091ea65cb8a2709b650945c347a5875e28da0d8c2b1036245dc182479f8c564f423cbc0cb0bca010c09f80c08f1f082403584c08f13018402e82028e131afc3844779807e18ea3b3c1cf04051ce63dd8e9520aa47ea28ac3ad0a291bf6082844688ab))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c21681f7040a1eb40cb40ed80020a74013809d0586105c14a888d002244cc126824f019605a40768257061e11b45b7832481db032c21e810e813b004410840858d4611b45b782be8023009c000829d052a44cc12792090022021416192c3106202741578e9e813b4b0c16f82dd082e39746f380ed06a639e41b78beb06222e8a042c011004e000489980850c12191c6ca809d041e21d4233910510e502760009133058a0b7c7aa8e0908ce44147a94085802248240138001049a093c32c809d034a0b1c9828084858f0b24000913310ea44144398467041e041407e92e3058e20d2164cd3b0592366a163c5e50406031c90388bb1391083e4638f4c834b02740088027041e4c140d2420f800244cc43a91e908d6230a0d2c0012266234c127820f0cb10276000824f0cb20044013829d2266093416282df058e441407e8105034a1e8c3ca879d0f564c147048f5308ce3d5439784c10c961e3c0b686110c7202747488364834b0b1c08280fd220a0b7c1628001049e1964013829d052a44cc12683031a8638247a984671eaa1ccc39792e31062179410180c7013a114c0d2865106c90c0e00880859a5e0212163c2df058a0044013800122660b1c9828e091eae11ac45642c78002093c32c8d2d05be0b14013800122660b1c7a98e0908d63d5a163c0012266234c107c011010b365433b86cc8023000414a9133049e032c8e691c123721e8c3ce93270d4e1a8c236873d002241c443c401181b2158c03e834303fa1b5c008856908b9009e013808514824bdc9408cff068d02160008295049a093c06592f50645009e0428001053a0a54899824d049e032c9619209207220c497a91c1041e0b1c32a864726aa009c70e8fad08ce3eba163c20f010a00048998295049e4bd48e092a701964b4c18182c704ee12da107d209010a00048998295049e4bd48e0829d258620c4126903901960b7410786550c8e4d542218027804e08b48a880d50a11110e6f08e7d08ce39fa107c001052a093c042913325ea470412688c924124a9c1818870810b0844000829505b629bc904808524be02b414e824f0d1a1a3c97a88350c1219ac96986f30f8a1df41078d2b05e634ec6bd8095088635ac1b2836f0a9e1782469c1f904160442217c72b0d16302425b4085810a08460008295049a10bc1088a40885f44cc9658505085d0216000829505b629bc904925f015a0a74126824f0d1a1a3c97a86090cd64b4c10786390e5e1ccc1008095010a1df40ed8364855f000469682af106923469608582858f335c1638d3a815710e425c80aa919f2c641fa8c14919b089c0ee48cb975a0e5454848c9a54e032c937887b2525231e1648fdc918734b443948bb897a4232108c9d90189009e0138210915b34b47a942e193b24bdc17046918d221d0c218488d877e1f6a43ec1850316080a1e1ca31286e42941e194508fb7109c21481f7230d0d3684b800b069a0f0c9939417060e49c415f81ff0fb500c606580d9060e00c423680c9001600fc8b292a721fd21ee0a184b8861f032c18781430c2d0c0e40f830328cd0c9643b8325189e0fdc60a487794720fdc5224421a54e4a4a187c0cb060e185c0fb900686070adc03242e185c20c0c1878bd708022be2181ca1b080229620b4d327060e038418180a303ee0004065824d0a12159c2108169085a0b0a157c6ad0f9a0aba43ace2b0592381a439cf4b05923f6a438c08510d70fac3a8806490c70c1c30b82050146451415f47f98242314a12bc41704ae0c9458c840107ea313c60a8749021d181604f815905710c8e183861703fe0c0c3029467068242f2042c08506462c323edc79107d119ee5f7839d1571193606581ff03ee178c0ee46058c6e21c22b1c1b10ac6159a210c6050acd095e210825685870b0c16f82dd1d0512de25b868a8c0b35b42b1c1ad00f910b6092832514150e0e1298d2b08e60e0c395843085c30c941888a15080228ca161ce7b05c23eca157d2af05c23a12156c5d70bb6181c8804027824a0c8c0134269849e1454218879b0f4619ea09ac39517ed03b616f82dd1d062d347268939272d0216042831101d902160428b1881db2ec41fa8af2804f009c18880ec821f1bcc3e2877a81db0e745d1408588020fd462790b7182901f615980658196093c3fc4001800214140764001810a03b400080d900ca0c1c0189327020604d2032c08501da0414081800101b2158c156807d082609a46f98ef70c9244140878eef08ce3bc466292e328ca4b540328ee91fc23bcc2238bed09220b0c0bc8aad06462b12134c08501da0414081800101b2158c156807d08260b7c6fb8649220a3bfc2338f03198a059c971946510224b540328eed1e1a3f84223841717da0b0c0bc8531156215cc0878aad1df24ac41b5410fa86e10b414c91f481db02142b182ad013e043c01d80c3000203b408780850ac60ab404f80d920e60c1c01886a704d21972076c085021e00ec2b182ad013e000406582fb05fa0164157886301d90abe042810f020200042b182ad013e00ec17e860505f60a6c0bd9439089e0ef43264135855e4c72087c563010a01f40878df71e1211ac09a410f85be37cc77a846b021d158e31585630002014497a83028e8307fc0fb81de8ac71924315800108264ca422a820e89ef07640e98202855b01f43ed82ac885f) (q (ReplayFast.packedGroup 6 0x22de4968a7d116e2dca496d2ef2889249e30486010cb91ea626887a8924b1e7436b84de92471ab4506492187e62d8248fc057140622e645c8b50923b316452384f918b515165e28c5b185e2fc42a28abc923718ac951865c921f11b418348b787462e7207cc0f90dad1386319877109c120b601588b68e3f000441646fd81fa1bf226bc5330e3d092626b82488a8b087448744d981961512192c3c509b10bee17d83248d37000434d47ef80021fba254c5c10951241e000938e833f00040cf4617a472185a361c4010d851c5e3e093d68b1f1c5c2c748f78002403a401c00121391e9600090de85d7000417542ed80020bb2140c281120d09f63a688f6836309f440140dd81ba06c2369c1650f490f8e36983e2884700042114239805208e248bc53319ed243e34e945c85ab0b549f54903865a4fca361c00128ad16be02286c288fb4c1c23e448d8a82404a243c487091a3e3c2498e7081cf039c1014285921e0a121cdc5af17ce0e6c62142c189ea0b02060c03b0182004e0058012917322e448149159ec23d7c2328f629227129c7cb44a5986e170c589413f819604fc466449f893e39d48898e70893f127c7c084ab1f31127e252849f1f0d0a2671182891dd5243e487849b09423efa488cb8d16da0e8c53b45dfa60e177a487cfcd1f72129c7e5409d95b60272225c44b158524261ca8c008ae32e345a98b6c8a233ba47ae82891c39019e32286470b0a160c0b585710a22019a142cfd31f7a12747e5412b8256080a140cd2b050a0a0465849079a5635241418cb492072ab41c98a9684fb34ac13e82811a1924066b184ab19a523fe1cf83931531200e4018d2a91fb05bc2be48fb819612e246ac8d515710c3e1878a8091f346dc1f543e586820f9247bc34307cd0f0e1e1836891eb184433b8719041123ce10f8aac91db16fc47648f191e237942488de691e312ac2498e3e8b7b47cc6b085bb0b7a2cb2477c5bf0b822c72476c7b520de440a475cdc519cd144e2d1851303f51366041931509b1053687c80d501ae05343fa48b1a0864b248a348ad841a4b04a184303860608221f8c0f11db237c41418ec281e303c41f88289050e37f2401cd4904f634423cbc8030f2e22b239cc0bb017a0092245c48b1c5d09fe39c827f11610f6e0b783da91d30cec53348e7873e033a470c14302a20092139c72f06d506ee84f82730375237e60883f51629237606581e103c600f42f648db8b4e170457348d987de0fec1d18a5e91af0fbc1fd8b08917716fc45d43e387c604ac1a545a18ea61682053c1af014d23565bb839917dd23263da907c918f29ec5b8839516a91f1e21987c691870cec8be45b18912318462c85b1164d122659884888b73230c57185b915c9230e2de9338917f2e4c2da8ae89177172457445a18b3e168429e90ba915b3b84790827d1ec5001e06580070ef51c7e014871e8e230004388485d8cee0aea40dc81b10ba2c1c1fb8b1c85cb3d7476c82e51ed122565cd912316ed0b9e0008cd31ac60b9c686488d946e0d32431c8bf0002218a388c7111f0d21e600093aa90eb00044168e9d0e22119c9c2487380024e0a438c1710e2e4562167c0011a6a358c1678d0c8e33191438c4863a696408242ec3ef07fa2c4241acc1d181e0fdc61b481b87f610041fa8c1889b3052426c47fb800234d41698d628f9344147b647ad9ee638342358f6c8f1f3dcc3c78f6c8597000469a82cb1a191e3e2328f6e85c7000442e41f180021e3c0f882e305a23b2a0f8c00103e11a2e92d868a8f1f00048e447158002225476d8e6b05ce3de2389ccb105e6119c6a8471180024e22346c00112f91a2e0008d3523be334a243c48d093e121c7374509847a0f1412685088cf73ccc9cc8f68880b31642028c2e8ccb188c9d84211958e08449ba8aac8423084493e45f7820217da325c06f1451151e5f693ed0a8d100e29d840285bf169416f463983f2081c0cb42bf814a0afa20bc62b082d17de07d811f08711786312862927223c522d5c4fb0142133a2b1c1850699151e324855a829b053428444e18e561a32260c179026d12de9198d948887365421542fd85fa0a8a096c0f9013204b2216c74d0ea2184a0b0c0fb020200ec03b80bb02c1105e395868a87b702ec2fb43c3a4ca157a1a6c5e5018d01ae0358462868f14fc31e4325a4ee07dc192432f820a03f4101432590be18242ad432380d6117a188c7c509f90c3e1ca8b5a84eb0f6c13a43038ff61c4c21842e18cf6314204ecbe9013a312216fc5ab0abd0b761e2854685b71d4421842c9949a138452942c7808a4ab2161c12d2175084640d8210857b199410442af9d7a3afa12bce491c9a12447254211873a2f8a107c7150e2210c20b0c1610405069615f8611069505f633a820882d305f496e40ed8e7a19ac11b40318cde10c2008c0a51ad90006000801101da00c431890972122002c74f933b057a0ae433b9417081e1b32018c0ed0022000431890911d3e19743248031114e0d343ed40ed81da00441e18b4c81db004400086370cba192467f82db065d02761ce8ab2804f100455c4011804e000414e824f0022027474f80ed14821ab4940842705c21e543e481f70cb2191c26781a481db000414e8027013a0b0c74f8011052a44cc12680cb239a22340b480ed034b293c2818e8882d31824321865510c6) (ReplayFast.packedGroup 6 0x8b4483c907021924fe2bc866089bb13745fe490f8d1e4a8c4b54907a682042247ac69d120d0e3e5cb8b7d0d022e6a073c0cb0876039c1c748c987de0ff45b348bb89363e1a435c0cd1069122e2458e36905b380c1698e0c893338dc71784991bc5175e06281d9011d0b2e1658d4a855b14d42948fa0831b0634017428988022322143c5611371095612a828705110a0e45d82ad15dd07ee14181fb164e2d042d98b3a855b17045cd41af8bae06bc156480d9f3a14bc7d2454795364f1a254c20d0a8d021612080848947128c3b444078002101a141c4a905051ffe065890e8d33189c416468b8f6e24fa173c68b05cd0bee0ff82fa85ff19cc17f4031848200c2033c60f00cd09a611e8268825b008409645bd91a61ffa16cd27705b102ae03f80aa8a27144c2de46978ce623d22a3c6390a8d0216042933a80fb01f4435438384860e0a003c7c5000d06261a1818889c71a5c34c880c859331cc27182c885c30b8415548cb91962f024c2c3ef1615260e3b1930888b7000422d44e389f2138a0a9c5ed03c105160a98145004926060e08f7292ff40747e0497d8fba03148cb834a90bf51a435642ff85fe217a4bdc263258111b6199846d06090dce1b98f7292f3169c56b497796b203c24bac223223116c65808b37072e2c522cdc5b11c69083e0b2820f0b350a0e9a282828d4b082c3d5904488c7411426486a508c524ce6728f948b6b3e6c3ae8f9686470a84191445f801a0d2a019cf811ce23e547c780331f350c8e0ca802e81cb3f8419140e381c6160a070d34701c2039422f428398d216d4647427b850609ec6fa477181fa47da2f3c76b0ee2179a477d4692509215e19983008f073e0c7c4852b1f0913fe8e691c109fd16b685786cb0f0514b69ed852d27bd0c0e4998775060512965cd8b7717421fb4540448983a2215a12fc4890b5a097a1bfc8ef0949039e3c4837f01cd25ce4b991171f2d25ce7588e6d093639c24b7c1ff03ee0772320c3330609037e06f86408ec71e543b148db824e194245fc8db117d17e63c985f883af15a42c141d183ae0744101470f8c8a1c3a4b5c43d0ef9259e391892c9147259c4518efb1e01259e7898f0b1df916c67228e330a5638e212fc48904be16c2490cb9b12422dc22d6c5b10b5a171c59d48578012215a4b2cb89019e2db2451c5350a523c3a3d3c0b501e51e6e45186b086071e6c3d187a706051f8e3f192648ae30cec461879b07cd0e6e1cd857091af235c9c08b128b4306d4a1983410b41258e4b18c4b08022c5a4b1c3fd07f62d02203c223080d257e21e877a929f00047be491580022452013c027129e2982013c3fb004d25761ce8bd892b72f3c1538c2492b330141ca8c4292af0e741d18be692ab11ac705495387fa43f24a8cc3717f60e54564444b889630c24a7c3fd14d91d563aa839f07322f623aacaa307262a4a292c3e10ea905be7bd8f790eb23dda071c16f01c50b7e2b982df0a49116e7348f3305a23d72071c0e308b5251e00092ea85570aac57e8a61073a2c6a170c40107f60b8243bc87707fa251a4a6c365024e159a4a3ca4507de28ea11cc437023208e2476c6870e7e23b2497c54f0a9a0daa488c94715720fdc55148d5922238f455883a518850a361b1929d06d50a1e143828d1be90c3e46a892f061d123e2478f928eab19dc3aa494b83b60312267c647099d0fc612089450e7901ae323806a84ab3b8470a828b1ec503c612a83f101e237aa4a4c49708610c2635480e50611251e1fe83ef1555247e48f8ac4928b19cc33b823692873c446194941824e0d2a08fc11f257d1b9e1458efe8dc338641458ee28beb1b9c2fa86e0927f0004a08493d908624de4498904925b08749bb491f8d062b22482c0010d061ac2467c69d269d1b2606c885e85cb00041724671a3124a42300cb9909f228a20c4c3e707d20ac40c44465a6ee10949ab8c90886743b43be425f84be2cca046cc2f18b21a6c60d405b81720baa017c001086600bc8a0805b011a040c6ab8d5108ca49841794433811a00bc8a086010202186c219463589ce4352300c661005e424c39b82728b2351342bf412b812a049e093812a89c32c3446744ab89c21a3a157c9330d1d095e12b82af093212ac75d447f82fa11fa28fcea70a523aaa248c17d0909033624880cc89e314c430e417d8ce205f203ac0db00e912fe5bf84f316f912b626f9424892b164428f448389e213bc2768a268117505c9554041941e2b1427c8ac2807f1044386872a805f0004045803f0082247c92091b523e234b422786010a4e40ec976853f005e1b24482402f9ce600bc25684951cdd00be0178eae811718d401fc001125a247c8f8803f126e1244066808b0cc21ccc49387290906121425f907512620ae4506493b8f16452249bc79f011a00fc07f881f8d1e302483f91f68e63124449180cc811712f493f928a807f47c4046891f093e121c398803f274e509201fc91f090e127c02d808b007e207a49ac7c50ef924be1cf83931541207e40f80a903e1207e34784870e62512c497881f03e124be49a91c706764ea2248c491232239d2248c491125d24d674791e092673024387492f893239b248fd2b9123e50dc046430f861e235248fc661257224bc499803f0116113c48f493392361c52498d0af21661e0a497d2b912363a34496c03f212d))) (q (q (ReplayFast.packedGroup 6 0x18c7f040a988c24b3c053c241121a0fc4054867921a223bc36580250bd61d341a4851a80d3008403b802f05420a7c03a865700d100c66ce803080d3040c4c387cd1d19008e0008f628043008c03b802f054200849648914804701dc01782a1053e0a6c03a802100462a1c501922300d20b34049c077159630b41ca84d500ee2b2c1ca809280d301a403b802f00ea008c42486570caa0904018870710a23672049c4dd26d901a603b802f05420a7c14d80750042008c0538a871406488c50687f90242112c394807500ee00bc14f92c9150e134c399824105420a6c50188490cae488c32a806910a20e1c070879d0cee181c8e08613012617a41b3840b17e604cc0b440e180ee00bc03a86570caa09044248851053e2a1c2699259244601e403f82a10d9a19cc85386130d5608a407082b1035e144c41a8fe481c3009491a834501f1029e42486550e4e1cb4053873d128a1cac50640a78cae071a011c0750e5e029c056802100ee00bc03a86570caa0a7c15084d300460d9c0708243013e02643948733085e10aa011c4d300ee00bc03f935b00ee03ec080802f0246047c293871b04f200047238f9b1dc23e040118f94824700046ab40e1820203ec0568099104a0d9a053c077005e0a7c15080a70176032c1b58363024610e2053c72f00e9008603a872f063201dc01780790042029c35280cb0c19029e03b802f00ea195418c8021020201e403f8fb701960092010c319020202b406d812b00ee00bc14f80db00f20c64080801b015a04b403a807f0cae00841b89425286205ac2b9864f046a029c2ae81430261029e03a873300ee00bc03c80db0202006c010829f015a04b438d82a1014e1e8417980990dae184c23d8d9101c1029e03b802f00f20404010807f040605f405343718f46174c492431980ee00bc03a865700f201fc1b8801b00421cbc22184df097e0d1418c44bf8042137c3d180770afa14641a28924888701dc017807510920dc4010801b046a110c30886cd0e961212221c849046a184c33a86cc86e301dc017829f00ea195432b81c708721c541b885eb1092214434441c78c2a071a03ad261246601dc017829b00f20a7c13c92ab0ab601d417791cd01b2461426980011f163e647708f211f0211dc01c88190ddd01d62ad92332556498403b802f053601e414f82a10886134c43980db00ee1ab425f846318a63a3403a92c10421110e22188608ab748cc955926100ee00bc14d829f020613ec8e680010e6201dc017829b020648cc955829f0542156c74688d10421156e03b802f054250da205cabf1512102c55d45258c5a1b1a230c64708c1145e29b84a70c39018e2b680628933246c1e380be886710cc1b4422b92861a1c115434d96e634fc5cb4109a586042406c86c484db09b483941fb878e02fc0fd41f18d3a1c820f0c22903c2050c0a881f083f707ec1ac8715017e07ec24c83590196010c1a68229018e027c439434d80864c3c088887b0699126605f81fb05320d6424c41fb8e6e02fc0fd829d0e2912fe06d91cd04f507ee91992ab03f60a6414e8077093246dc98784a3097e263c6ca904325e6470225fd23325560a7443941fb897e46dc0f48d8524664aac3c0943505320a741d683690696145c4c783e109a63a5c2cf800103f5145e91992ab10e512fe91992ab05320a7424cc4fb131e21ca1e4c78d14e10c9659484f3164d0b3e30281a9249d09ee04f91b284e70fec616406380c605ca116d44325d108ae3428c4e830f3254637868318d5058603b8adf00ee247a071c07701c613ea0a7c75d0ebe3e9a09fcfa30eb63e92049c4730a4a0822041c58500ef024c0a48077012608044668083015a053c8b390930131020e03b8207078a24e203bc0930292500c0498077017602f406581610bb901de04980830392262403b818f12de061a041c093010649bc06a80d7254e04fa0f8c8fb03a1065613d8dfe80231c5400881f082c7166c14588a2829b23c424c41418c6a12fa070cd2b0f4208042ce825f1b1635e46e88dd706de20aa069c51701a5024e04991330126063c0ca808304e61982049c22d13120504049811111a64c3c1e4814c8127262404990930126262411680e10086061448d9335069a027c16740e18282024c4938567029e26248b38577045a18e486b93ed17da058c48d84fb00d6485c8e68d9510e9024e2b3814f1312459c0a08577045a000439787290caa195c0708045012606148f5888d24921c4a049c04500024c5407e8817029e08b431c8bed0456214405085db0ee2024c756937f0ab503860a086550e661ca42b389890aee08b415182531a56158c408822d064a13ec35480e120ea24c22b3c3c9028105363fa804306990506330822d078a4c540a685ad0c621964323898901fa0a549808575030a05049aa85ab0acd16b61e282a304a634ac4c4822d0aea158e02185628aeb0f140a793948ab70b5c7ba8f771eda201c7b8447597e231741cb8c2e887b17847fc43df88ea4182192c2531a564fb45f6855a834b032c21e8934814b029409383df0349038607085ac829f15e433083251316053a284c82d1c31053e0a7940321ae4c3c4c6814f280647ac2bc85750cc22fb431c822d1322093c28480a126021dc6035877093230a8c32491c30cb1263e8e684b6931b26244c5c083127d07ee0fd8f969313) (ReplayFast.packedGroup 6 0x11490544618a7a125400d851c87bf04641ef44578016425a225c805116a3a52223c79f1ef9095e39b829d0cc10536740814d02f2095a221c8030d061ecc85144378762280a210c62310ce229434386e4883717442e78e28857b0af42ed85d50b0a1f1430c42bd8a9a49ac3b9876d0579105e00c85f6857f0afc5a3434988360d22204c00112a5053e21b814e831700640c5420f8812083a1f2c0190df906b60d683e4881b1104404440b83aa00643b343f1844a085c03b897487c325341b54269849a09a21edd07908c90f4e13c897685b303f416c438b819611b20a9c0cb02a50e0e1fb88ec86e346c42d043498e1a145212dd04f04b50d068e684fa867f008408643399dc218747c0408b8e6e022a178c4df04690b7e09284f301390b1626d8c7909e631da140d1cd0ca64782100c631040108ee25e84fa832b19240ca41bf8c564d2432c870f19fd063637882de82df41ac1c192c081571ccc32a896b0155053e11d92a4827f4c042678658823703140aa8149039e076c1a9835906be032c00c86311a4a0a5481d811b027e02ac2c28655034904fe3c0813e8237050c0ea81cf0032010c2f1811b088e215a09fd0b1226618140ac8a410a1206340b7814f027d06360c6891100de21da0c6cf351eda3dec7bb853512b5060e253848e825704ac4bf8fd4825704ac7e7852f1f7904ae80e852b1f75046e3c4932b19b2185a063c7870b7e25e2056c1db0f0101a60c180198032076c02180c7018a006c03b854f02ad0066056903b012a0bcc19c812b0032046c01c80011aca351c6af853524f6204c44787610eba352a00cc0ad2076025419c8413081a34bc0348a410f321e843be840f082635946a38d5f1a6a352c3ae83d505a630a451d8c2b00322eda034c18d1a5e02b481d8095067234ac3d0840f0f32104c1ac877d00d235246c78d7b1a7235a43ae82f107aa2eda034cd2f1a56103c20880691aca351c69a8d4b06de0f543ae8be080d334bc6958411081a0a041b7806905e2351469d875d037d0a066b582c51a6d01a603b8411082610345d78ba3175216fc034418d9a5e35046af82c51b2d04ae13c818d06b204ac140418d84f20eec0c681b086730d7c69782cb80020b2a194c553236907060e08537006e04ec7218444863318cc2f34317a4a63d62055c62b19fe02aa0f0c421254e4b0c0f042bf81b201fa0eed071057e0772040c0810cb902260448b9b0b662df2044c5a70111028e05182ff0e160e2a035c14900d601dc2824311808a0daa156c4c705fe1322035c579215206a4113840f0aee01ac39783d300ee05d438d82ad23c2293c0008ea91f363e04312853b006e0ce448b8f5b0a423e52156c733055a15e485481a9044e103c2bb806b0e5e1cdc0db84a9062244cc000807702ea29247548f9b1f023b843cb882920ba508a188c07714823df2166c7330e52105a156c3cf20650a3e35f8dbc81c301cc10e87c1051e0382150c253258103b63bb854d0e6a367467f866901da4a3a14bc36b06c6010c4a581db00ee4daa144c66b0d2109de2e1828884bf04f438442518c9203c2100c2950fa5071e14b802e83730a2c26041af8c5a4ad209ec6bf02321fa444786e502721b8c3d881790279066e313802b0516092a0c5c18b0ac5065639b90d883131e2490b412d8c5a1cbc2a6812d285905f606587c50caa195c4af41698d3a480209ac1550b0904c63c981b8825b1dcc3b685a5129104ae0c7802e824718bc5ac41218c5e1f4a08fc783055a2032083c0cb07b63f22080c28d06c60d041f0845681ff30c405c8b1681870654128409f8c6e032c88480450d1e03fc972866f013e1d2408089bb018504061328267031210c207fc0450c6e21943ee92f50c8103e618880eb8e861d1430940e186520e7c21240d382ba4ef2066c3a312cd02a610d806f0f7a0e8ca04819a80ff01dc017811080eb01d43df8db480eb2e5c3dc8b98806310342088888804301dc017807f00ea195c81a8077005e00840188103053e1c52053c31719a20fe2034cba5072a2a22018c03100ee00bc03a922300d2029c618821d1585029e11288f280d319f4018802109a201dc017829b014e01a40668077158901a6069803100d201dc0178075244602a409a8c328153034c053867d006201a40108077005e01d4911829b09f6473426892bd01521a741ca8ba481a7008403b802f00ea195c32a829b0542052c96094310e1a104427d92f510a2498c48640cda57a01dc34a869d23822a22054c4d1147a1a5434e91c11771029e03b802f00ea0a6c15080a702962394399803f067e184a053c03100d201dc01780752446112a018c03120fe008427d803100ee00bc14d91cd02060a7c4914031806201dc017802102060a7c5068077005e01d432b8655014e02a4055d30904ee007a054c0a7004203fc03a87c52556207c327872a814f01dc01780750cae03ac01084fb0f562434a1880310206080403b802f05e601d40558573014e034c2ea825f11d5029e010810302864a4a018c077005e008408180750cae00c417992870f9a371c2fe8cde8063090403b802f0536008427d80750cae195403c807f015200c43d1885102064c2400080cc806301dc017807f00f20a6c03a86550cae008427d80a90482473408380ff02060a8405394310c9e22b418d8031113e06bc21f855d0036)) (q (ReplayFast.packedGroup 6 0x25e0a980dd00ee025c0fd81c70681025e20a8077042e13440d38a13000227ac4f48acf19023dac20f88410e4616142be882f0b3230040ee8695012d07760ad8001224a470402882531ed20dd41bc861f0cfe48fc36087031ccd069e268807701de01dc093c97b0af903be23980012245037606e822901b201dc21780ef04ca0f8405d926f11ba071c1498363051a1b3c157871481df0364839802124dd037606c81a9024e099406e80ee824f036418082b123821a8c353879d035208a41f48127087207ec03282fc82a7036420a8153238211dc35386a305ae069c06e81a900ca0f8411e807903f5069e20a82d704520364180805123821a8c0009073265642cc0ee926f11ba1564435415381b201dc129826704c60994212822909120f84005801b056a02ec0d3815324de071c149838b051a180c24883030e2912466ce871487c308a447080ef07c215740fd448984a6099c131842504ca036406e81a901df08a447080ef0342049c012442587f6105416b847f0e9201dc59a8a6516021f0410e8001072a1094432884100a20acc4178007240a2cda23fc3fb130911de06c91c106020144981423d81b2470411e830088e7242456743bd84ba3002104c2090e8e0ef21e4cbc907922f3c15e8bcb0fee13cc49b8884879301dc54582bd001e11cc1d18395179a2e9c32a86570e1a0f22239c2bd17961f0403b8a8b043a0004894444f908a221c3fb443f804207ec33042bd887e0af4a2c800100ee2ac461f821f188230bc276868521820732225c001231910fe38d8082885f036413192b7075a470418087ff004218c417e42bda41a310a00cc019057910ae00c8940831b00640c6431980320c620f0c01903c102ae00c80aa837f00640df40ed803203b2096c0190259062600c8188820f006408341fb803207ea084c0190211029600c80a4883300642eb40e78032039a072c01901c9104e00c84888607006418141d180320742208c01911b5103e00c84f687c300641f043d580321242093c019024d0b0e00c82c28793006442842af80320aba1dec01908fd0eee00c84aa874f006434b438b80321f1a197c019065d0da600c887c84eb006413a431b8032128a17fc019085d0bee00c86c485f3006432842f580321792179c0190aad0b9e00c849685b7006423942d380320c6a168c019087d08de00c82368413006410442038032080a166c03d089d0b2e19684f92245083639785410a49062e10d916c8103439419e913722860ef403b818b00b21924106913301024a6c1b540818032032c37a873d010225141c5418b8596450c36986490e5e08049d2818b27690b2e39782ca8363006411385e503610b2e00c9143052a292c14d86d3226e00fc166818b83161c5215cc21d28b50ab670c81791d5d0aa600c86cc832b0a640ca4281843e084c593425b97be13cc1e4423d80420bf211cd4350695082e37686f90861081e00c822710d907e635484d2837b434414086ac811f006404741b1844e13620d0c36904ae0d920cbd1e10d5a0ab20a7c29516b104f631793d0807f032c3e2817d007e184a06ac0cb0e1a1f54a3f8a3504d61bd437582da81a308f402284b902864cb2051c295212502660008f6905a63cca04ac09512ae2a641cb8ab0812b2564569409181b603f40fb88b1012234b400080fb01fa3df2048c01901f6036406a809105fe1b24385809501320a8c05192328133036404882ff0d9203543858095040a0bec14c80991b5648ca04cc0d90122035417d833b0571025600c83a6812303ec43c80fd0856036c0fb88b108d21c7a027c46b0e2100c60378a22803300040188d4904ae013c6b2801922160b9a027cd0d012a33d431380350062352469580911a1220a4658880f10262064433888f009e351c9338d5b0d7e04642998d99051e142c92687b1027a096c130404f9a1a025467a80911052204c44788150fd6203c4338827103234ac0188d491a1232c40278627006a327408b86c124a602646ad85331b32053c286924720ca0a3c92687b1034204f4109844b01a211da04cc0190a7e459c1734091803249841dd403180320e4404c8031012a33d400c926119620e44695820703f204cc0bc819701220d1c31e8d5b0a4e08e2048c411013234ac129840f0416104c048922b1a6a34cc15488388133006469680991aca00641c8903b19ea1c6c6958d0d0362189c414880f1026209c447828f1ab6499c8168d4681331cbc00c8099009a4aa204cc019072200c66958253012a00c493082a280630e4400c820703f249840cb8030812b40ec00cc0190002352a00cc1bd1a56094c20787ab0596519c1688001012a34ac103840f03f2104469a8cd31a8e00641ea809919ea095c8998d49032e32c41b7817915250b461798493000241fc6aa42cb881e104c165924f0ff50b2e0de82f3000224020dec001037a103c2098d4b1a6a45cc6978d6305d2334a0dec1bd09520b2c0008d4b19ea095c6a4820703f244cc658819702f234cc20c84bd1a560bd46a5840f05a20be455244bd881e104c1f78a8485970a9416544a9800200646a582d119a506f6152867d037a006443141bd8cfa0a944398257000233d46a58d490952351c933809506aa356c0de8d648953352c695840f08220f541b78bda892b1cdc2c2448f80ee29f2230c56908c111b625e8e9688cb) (ReplayFast.packedGroup 6 0x4f54854802f00ba0dac31880790cba1414323894e81070524333913306d5017624c802504ae1c52012c079220e1d5c0db802500ba00340238043008a06841b590ed114e022c3c093d5021e074c0ec841b153e062432f941712fa36548e685010592023202ec0830342017412b802500f2026c956887281370144240897c811b3b8475489331f35020e02e849901590176012807900ba046c0ed814302aa05241b190ed126a161202ec02500f206841b591090f024c0c16381d9232e0174208842b0f8a197a02ec36b22121e0403c82050831009603c80cb010607fc0fb8205011a009402e841903bd017604d81db11c217e402e85de804b0234041809b03ee07fc03c80cb004a076c0a1834f0bc617e406f80e6804b0ec41d7808d0106026c0fb81ff019606840ef833d0b9e1744012805f0b210236041820503ee07fc01d8043008a1b4c9da81df086e4d82041c08d0106010c18840838196020c04685ed01ae038c07d85d1212e0a5a07dc17128ea05542be40e3881e080c3c081d51999035e0b28206811b0ec41d7813503420df4207808b0f01020e3b48079a20e08a403c80d7020602f405d80fd04364444065873901f61a7c0f494750356020c000808d0f0206842fc836b090210ac28a9108811b134403b86ed0de61be437d852322e206ec046800705de0bec08380e30c7623541e98964820f10ac04a8add1ece307c2d38c2081c707742a44083843603ec06b8229222201e4081810701c607ec37d8082837714b428f93da81c7086c114911101f6041c0f481ab0d3e035c065873900f203f403b910707a209b407186fb06a2148c0dd857e81c7035c8838079043603ec065822922221ce403b810704ae040c75a80e2820f095c3e286f3076210ca07dc0d700f2073c1978229043603f4083815501f5086e03c80d70ba202f406580bb01fa103c0b580fb80ee15f206bc2290042241a03cc33f00f202f410d80fb01ae40e4821894e80ff4a8c31592d305120aa203cc22900fe044403c80bb017a032c168855d082e01dc0f485d10af9086e11480db00fe044403c80db017602f411480cb082e157416881e908c6173c840830b0c1249b20f7c1ab0b51077631693e082a7054c8e941a7834e077406584ba834f4fd467f81a683bb0c643b58236834f12ec31692d3034e10c20e3c0772741069e33582368317010c962415380ae0154205405380a64aac33582a92465038608991230455024e13c80e12126038405d80bd04f201dc0178391012608a412880f1047e0afc21d832f1b72186c1b540e184f201dc01781e081270e44858827900ee00bc114839101261344086930f236e4acc08880bd063609bc0488f3d01e1024e03b82791112151c0708093232e1bcc3e2874900a21dea049c07704f2024c45c868500020c3c2df936e81c301dc3aa8279117203841c1830e81c301dc13c88b9005e024c444839118121bcc3e280e104520784000868502a603f4208909306c5054e13c825522123e62070c3f100ee09e445c80930f7e1d540708399073e3cc457e40e180ee09e445c80930f7e1d5434d908314c1024e03b93c500ee0e7c1c98a9c811f00ec047406b8076074c179400f8002001c517806b1516086c049800f02a6062c0708bbb072a0e7c5d38b490e1a2f2c32a8657034e2f3c169869524022f220d3cbcb000e28bc0708bbb031624f419040e182a60e44a0e8153179e0e440708bc88317001c0d38a2e82a7001c5178bc902a601ac0038bc9145e2a2c0c093fd17950606037821b110622143f98693030207bc0c541a789d62f12035cbc9179601ac0d390f11775069e0038a2f27fa222c42380931b52340c0d3406b97922f3c0498007145e2f2c8878af700d62ecc0038a2f04462f3c1fb84f50e7e44f45e241a795ee01ac5d9415389de2f12077c0010b9903865e58007145e42c48878af681272f344b4896d000e28bc5e487bb09ea088c9138883110a214c3498893179603840498b49065601c42c286b124021c74079846f0c3e227442590f109c61b6c5e74093979a1614049923081c32f2c0038a2f0f76489c4458847110a224c44188af09ea0c545dd8a3f22461c74358825d15161b6433e875b174e2f3c09888c3281a2eca049c007145e0ecc1e58ba7138a2a2a003c093057a01dc0008007171629dc5c480e1171e03bc1fd83ef15ca2d7c3a4919716f20144276810f0fda2e32077cb8900ee29dc10e8b8b0f8200048938845110e2de427685f281c32e2403b8a77043a2e2c227868a81bb0ff489140d3821a1a3c04bc0910221001e15e800100ee001c5688c81073e033c2738c5a800f01dc15e8097000e0e4447f8e3d073e2b3c27980d315aa24f434540d38e1a4cbc34d8aa6812f089410e8ace800f0af4000807726ee210c4498007159e13cca2a86b0800f0af4049800126ee210c4498845110e2104457881d0fe601dc03980e10fee1c5c069829104a62f246388c7b048a0c2406c805101ba001c642802f012d037626886b10d0a3162003c30908b2132c859867910e21d241de80071905025e34192b91c01024e1e48093012e099c0d7409787b24702049c3c9057a003c04b833f001e0af41e480210002054c06e8097034e098c0fd8093099644543d64093a5aa024c7b18e0b08d23d82049c41500ee024c07741a783f6036418084650479)))) (q (q (q (ReplayFast.packedGroup 6 0x18608180610e5e0eec240856f070a1c62030c10900c2411c08387df07020d92083c10308aa411c08480d70c9208fc9d292d30d1e09e438d82a90eae000425d8ed91ed61ae431386df1051040e081810b0c924b8c82381070002048497541078c92040c085810f25c6411c083410f84f2192408181af0402411c08480d70e3600040308ed91ed600d4332824b101e204c413888f051e3d942b5812902e60db41c0831682170a6c0174109a08e040c084903b0c920b3497189468213000414d90470c924b8c81d92ea8207061408141078cb218bc4a341038c9240448238089052a0daa044c649035d014e21f8504809b014c026400b9492441429f854b283e134c9ac94250f461e543ce92612072042c005859d07a901667ca8f9b1dc20164754407981122dec03c8b94820351c45cd85c5171103ee23f88de81db0204155812511ea027204ac0090d1d01368829039009a1c52047c095011d039e4648b5c81c72064413817723b9037e32381ae81af000475240d5a49e0422051c4f30399026e30881fd040a05ac21582b707d502569b183a312b9023e5548c168117151c463408191964b1c934406581020194047808b1625023e1c88065072e0e8c1d08aff14c62b8c59380771432105459482cb27fa235c43f87d50ae2421413182a521562bd2040c065164e02045898001064a4f4a040c0650102286403b8b290116023c531408180ca022c0328001164e088c12d8b2880cb020450c806500ee298a032c06507222c9c0008b29012a502c589409596522c9c0328b2b076e2bfc0ad8391079a4be4571408180ca0e445938b290f7e2cac27c83ed01362c4a032c095162602045318b29164e00040328aff072a113c49640958f5e2caa032c0651656028c032809501ad0196595870d0102298c593800116260c940679123073e235c57187d5146a0f5c06a826b0ea207f403240819656020457f8b27165201dc50c84f904462cac2bb8b2302be1c14282909928362c7c22891e1194e2bd206bd41d1659028e8868a1881370e441e783b7079a298c57f8ae300da4b6a04acb29164e13e400086830eae1a3c07491d6811f0004593828104b5022e5948001164e022c5318281074a0e745ef8ae315fe1a7423c8af481172ca48788b2d0f7601dc50c9227110a224c27a890480af3e1c81f8f7e80ab063c02a8057082501ee7b18e151d523e040dc8f9480f316fc5c9406980d2054c35d405d8072097a02cc035105220543f5880f10ce3664a1f85b720c9012e77084f11d51011e2109246807f3d9c7af8f691eb23d947528f5d094e188408e81c080771cbc1ec9233286a04b2011c6252775004684082348013011c00880230df61bcc376800900f2089c0a4803f06c2012c02c805d12fa4ab401d8a6a80b30524113877f28ea1d048e590cf05ea10ac01d847d00b20e32025c149007e089c008802300f21ddca3a808f219d00fe01186f30632008c1a892e700221bcc004803f10e6505c83840118012011c1138149119a43dc0084009807e008c06591070ef20d7c1ad85fb0c761bcc37d83550cce0c744b78009001615fc97380ed0ee61db4835827511120004915867a808f4e84011403f80461bec01186f30b0a01ec011876d0ee618b417386f30cb100960128f9911763e8a012c0251f0212847c24025893a244a011c04b004a17440118149007e01163b7862b25ea0aa40df403f82fa1612011c047004a0dac12792ff00f201148838a4100961744023836b0c7a068420d8a9f004a09342d180230f8a1dd401f804b0f8a1e4c012804706d609342e880cb02da14542c28165036100fe01f850510124b1424f403f923a11d42024023804a008c0be8079004a011c025802303420b6c01f8505008a441c52085d106d618f420d8a9f049e19f49bc87cd013619b48cb896f090e104448e82270a89008e0118025008e0dac127804b0ba2022c3bd8745011b163c107857e81174a8c0b7857a804701e402291071482012c2e8804706d618f40d0841b153e00940459379013619b42828a49090e11d4011408b80f201148838a4100961744023836b0c7a068420d8a9f01161dec17c885d07c61f7446680950cf5012e023804b06d61e04025808d00f2078c04d81a0811b012c02385f903c651d4051838c80971e043b1804b00f2023406b862b0c8e069405f40d7899a131c0c5901e811b01e4282404b82aa012c03c8045220e29042808a4f0bfe009413c80cb00f618fc2fc8f9b1f2e3e0429a890f041218dc07b833881071d243be4045808a00943c087630106093c04f901f01ad020e0238025008a1d8c2fc91bd01960dac1b185e3028605448768307060a24d4133826528c20402022c0790a0a01149b49302808b020c2658079149e011c022836b03b60b8a022c083099601e40128a4f008a093c046864d01af1f34182408d80023dcc7cc82e91ce1011602287dd013e0b1c19993030609020e2e7911b215e1072023c0470106078c2e880d6808f020c0d08025075a01e4046804701361aba046c025011a037c2e8833481bf00941d683c504ae023404187810e821d8c2c283c30e9247945378299060d011e02392ad20ce25f206bc08d066a0092056c61d1dc102361e3802481171d243bd4083804a055416e405da7da059401d8418804b017401280831236022c69287148117) (ReplayFast.packedGroup 6 0x5413c80131f020ce40128f7d0c5601aa014c013005200c47cd872f0c5a0d749f34031805240ec7c080230a863e5c00985350066064439b8581005715a47be40298026005416a8e1520763e0401680231f2e18c41af8f9b1efa191c85f86590d721c040558f98802b004c01180290a4e00548548f7c802b15a492580152176180c368865f263a0aa2014c0291d5240ec018802b0067008c00980c11ef900c600980291d5240ec01187371efa197c85f40298046004c70a802902ea05e47b1873703ae004c70a802902f23d8c12b80131c2a00a40bc8f630e6e008c7be853f22ce048c08680c3006100a601e80230026385401480370fd200cc0998139022e3d6c08a93d1008e14842b5804914ee15dc117896516b20e44960839a80931b5412180c304aa19241bd8431069609c415987e2808f008c009853f1ef900f60098e15005200dc3f480331dc204e408b8f5b004600f42b485210a7e14f47c080c11f2e18ac84a8f990186145a01ec0130c5e3df201bc033006e3e6c3978660806f3b844098013004620a406182550e6e048c0b38f7c8067008c1a3802b80263df431893d0804700cc0118f9b0aaa154475480df008d008e01980131c2a00f40118ee103363d8c01585531d5220a413c80c30e6e048a015c023007a3e5435f86d9006600ac01b8ea88057153c7cb80131c2a3b840cd8f631f0200ac4558701018606547cc40239f2a1afc36c80330a4e004c70a8d2d1f0200b431280371d52153c7cb80231ee603dc3ae8cee80471b642938f73004602842d7403d807a34b401e880f104e1b647ca803700923aa201ec813111e1b640198f951dc200f401b8ea90a9e3e5ca138f72807b189c0098e150056204c44788150fd6203c4338f950d7e00cc29385530a963aa49418f9680673e540098e15007a3e6c35f80331dc200ac313804b1d5204642998055101e205440988670fd6223c286813b0dca161c0db85b70eae17647cb405580963aa40198ee1007a3e6c0098e15033620a47b1827901861cdc09180368097004c70a80331dc200ac01e8f9b1f2a40ec7c0852f00963d6c08e80551e42030c34c8259101e0dbc4338f63248e1cdc94b405580263e5401e8f9b006640ec0258f5b00aa064424a40559f0214bc7708e151ec6066c7be880f050e2042025cf95007a00cc025903b002601ec7be404b9f3640ec7c0852f1dc2004c70a80c3069e3d8c19c82a30fe22e2c34084471f3100ce01e8f9b1f2a004c02a8ea900d23e042978033009639c444e884b104e01261ac8f630092425c1a982951eb61f84790404b86b2046c0688f73236e4c3c003943704060bbc114835302b203ea019c0551d52004c0348f95007a3e6c7c0852f06b23d8c3188f990066046c884809f236e01441a9829502b2012c7ad83731e420dbc5ee4033807a0154754806906b218c44598f951f361afc0098e151f0200b42978f73004604340198f7d0cda191c97185970cb213143d7820306d2074411940239f363e043128f9712e616d43e8802280d301540588ea880ab00f431e8036807b00f48548f80807b1104017c01301be3df2009d261005e004c754402f8042063c01e80870652063c01780ad053e3b8401e801502ae002402a8f9704f23e04034861d0a5214d47ca820d1f3502b602a818f005e149c2a98f8100d20a7c0178279015901a6034897280ab153c02a40c19f02030419c808d02ce0d5c31582a327a103061ab8254811b1034230802480f73e04035862b1f32385432381af1f363b8466281671ec63e5429787f10eb63dca035ce150c8e06bc7cd8ee10c524f4432c871b0e6e3d8c151819b02ce204c7ca888f0a5e362202cc63100d63df4025805880d7004c03540598c62191c0d78059006e01ae1a98ea880b315a464c91c524ca117423d837080973df43e78830808f004c7be40379f023e540098e151f361894025805900d618ac7cc8f7d1f36095c7c08013006e09e402340379f363b847c08531006e0ce43438d98808f3b8429881191c2a030c03990951022100c7ad8561008d01ae0098e151f2a3e6c7c0862500964f8a02cc13300f63b847be863127c1012e38d873709ae3d8a009cf81006e04cc191808d1f2a012c7cd862500261c6c48b8175005e195414f8106802704cc0468f9500963e6c7c085310232008401b923300b200bc009817503260f7c2018587090a03dc243806b018101667c08f9b0c4a3e542988021026609e414f833900b23b847cb8e59026e06fc0db81750d76127a025c0cb1f021cbc01d866104f20a7c0258089004902361918f63019604cc084862d035e1cbc2a08609091a00ec330800925ee3e5c9f4808d130216c2084d133064604cc1b540e3806a3c841c880e30c92041e0998103835e0daa071c035052a3c8201acf5b0722045c13c825306de00d470a91ab054600a40bc80e30fca20cc09c83a90a4e1c6c31e93e2806b3d6c1b7811704f20a7c770803504b23e6c226836f1f0222ac4078819104e098419b8f8b06ae3e52076c5271d5a433408f40d780ee03b41084089834e50d43748d9c80bb022432480150fbe05ec90b82790206000406b8015001a3b647b58e0b1052189c407881310ce223c0838f5f25d6119c02e924b1ec9041e3178659206e1c6c29f828f1ec9040e32481af002a1f7c293800d0892035c7e8812f06cd)) (q (ReplayFast.packedGroup 6 0x14a0390b104ae321c1e083ab1dc63204568827f1805027e153908306ee06741fa878507b9008e000809f1912008c62080a1006e3204273874e8047008c88680a30cc102861c8807715a2028462080a3000a0e948868c86814701dc91185848143320404f8c89006e139c881888b108e108a04fd0a51882002459a80371902139c2e080ee80db2954193839f006e01b459a8c8109de1d3c04f406d806e295405a806c813f0024644406d873e2954193822100da1a4c42183fb083d01b652a806d064e03cc04bc4eb006d00e601c858d0b122152046cc2d165e0ffc162403798b6000462c84f30062025c62c8037005e087c62d808d0002001c911869d17be317204bcc5b18b21efc2798037005e4b744428893185e025c52383f9000d025e62d8c5909e600040748030806f316c62c84f3006d02365bc8c590002316c27980130a0a01dc0038313005d00de03b803680af015c4e9408b8c564bd403f40578306015a023c5c3008d00160028087949200de2828014800b00145b99437000a008c5b94005800200dc5758b97000a2e7c1ff8960800b2e5c0458037011a2e2c03b8005010e434a002c4151e561d240f288b716fe00141a6408b806e2bac2d18001172e0fec869403780022dfc002841500ee002401b8b57069900de01b8b63091e08745cf873f07e62e7c5bf8005000219c48a44037811a2e2c04580370a9e153449540378352023401b8b8a811b2e5c04687a515d502360048409173d022e0008391172e05040674087800a2dfa01cc03922fd01e61398b2e80b7420c619402980ee2a3c5df83a317a900462fc80450261002e008810c800b002c0048101001600142d181ef00f1001604385bf00b6002c2d18079172e0e3c2418a2502aa001404680290dee022c3c5809681172dc4196822112064e8c49083911256022a04bcb7107fa2e5c3c68a2509060014046802914f62dc419687b727e2210443785731722057404b922f16c1025e5b887b7144a2dc45cb832d27e220f441b869d16961a5424186b7016d02365b8832d015229ea043c05b0016168c03c81ab0b522e7c04380051501021e8c78b9b16ee28ac2778175094a22541f68391061e055437b892b01cd016e02d8b9b173e13b45cd807715022e7c3df92dd110a224c00086710d61016e2df8001028201dc53d8b97071e016c014945916e208743cd868a80b71c6c330403784523352005c283006e023404385a3117e171c5c4800b144a02d400093c1018a39aa01bc087011a22fc2e380371711002e01b807714f6084c5cb8b7100024f0489580b90d0a09244208845107e2e14437882f1002216c410805b054a027c0cc81b503862d8409982a716961bec604830904a6028401480971016157c2388441001612ba050c7470f8a15cc27e8b91011648945aa409f972e0004895884110de01dc53d904d0a0e143c5c8815d028215943c688c4812f141c28792211721023657480878b4617042dc80870cb619f452d821f15d613b4051888511262bac00086b0810f24fc2dc403983ce44c2016c02d007237ba029c73700a633141ec808909fe095c39b9233010e365438a408784ae21ca03dc631029d017e0ff805e80eb0d7c3c0406b882a0f6a034c21904ed017e0f980a48067000401940598b860192025c93b277d00a65cc80291739011e203917903da1b744404029808e2e840148aed080200043318b80808f00a457680470b822e02023c001173a00a457680471452180405980ef1b1a2dd4878864b14fd011e03a8b9d00522bb410c8047111617ba023c8471a0642945ba40378e8e172c35a402980522dd4000804700122e841fe946b223d00a601b80010f6a42c41e0839114fe48340148a28808f2e742768b808083220c44087f30ffa05fc0f581c4806f00245d0402f809600040178aad1586011c891402f958600dc5648ac5005e283c88780650d06010455283f70e7e45a42d180c70356418c2d48abc808301045448ac3006e2b24562802f141e443c032890b00b20ac402f85a30b7624a485a8abd0ed2051202fcac3006e2b24562802f141e1a0c000944e80b32b0c01b8ac9158a00bc5078683000221a4063944e80832b0c01b8ac9158a00bc50780410d06000434e80f5117a162c1528aa510d2031a017c03715922b14561802f009601544ec8064805f00bc02c8065009600dc5648ac514e6024c341868f00463f3202cc03715922b14561804b00ab100410c85c30d06112c3c5913a80972b0c2798ac48093025c0864047806e0ff45644037806e2ab45628001158613cc004803d80ca00ee1fd9122806f00048528041006100d6268943b09a500ce2818a4f002500c62828012805f4834282402b8f8a0632014c4f50302489a012c6f302f9008e1df92148017134400540158002004e0098015004640ec7be402380460054012853d0ad2326c2c990bf0c164b8c925805f06d2104a00ac023005e0d1c01180250a7a3aa400a801300523d8c071802b0a4100be009801500520a8c3248102805300c475480291dc2009400a82790046004c7c0873711562054427802f1f3641a47be81bf011900be01280cb007500a614e8014804b008c0128347004a00a47548015052a0a747908f6300b200d2012c0251f3600bc0128f9b004615048544025804a00c637f8022804b00a47548f970a72) (ReplayFast.packedGroup 6 0x313455a8bbf25c20a9c9198beb11d23052014c001000a3024892801d0006134403b803b0052049481384e10072448c58c8c15013e30ca01cc039188d00ee0028c09224a0074001807700760204813803f007a2ef454683a317a500fe5428bb107462ed201ec4d10f7e1a6c5799083177100ee0028c09224a000c03b801d09a200ec81380d680771a740008217007600f49008c48807b1a741c8800127de2f7c44b809d182642143f7825311a100ee10b803b11b2029a01dcb0f014d00e603b8c9107462b62015c14b01f1009e02685a300ad007697b800480332f4463a8c471992421c03540178f02153c0d04005804e005c6498003167e100403b8ad90426007462387b7003200043eb88410fe600141cf802100e6198415c8c0707623872013c0170032000c906896300ee085c000802109a21a3c089802716e22acc0398e18804f00040154017802e007600c91f8802f134400b80030032007402a85c301de001403784d10b8603bc20080210d1e08ac715401d80ee085c00084d1003a2c64341806521821af200ec4d107fa00f488f40178032000400184d100ee483400e8017004e29b44738b1c802f005c62740278006483403b821700020e1c26885f3110a222c44988471a0608ac358401d800200141238aef16ee00745c14019a412000413c800300ee085c013801912c600ec6498b3f188e13ec3458845107600e441f882110b6200426884b518ca02e42e486c3229202bc25884b311561cec21a403b800600644b1802700ee085c13c84d109f612d401d8b17189603fc61887b316d6172401f86b30886228444c873b1002216c4108891015e072c25882ed063e10d4414403f8f661e2c34e8765177a23048578823054a0baa01dc4d100571f043cd87d68033000c0138019005600fc268803a807f13440018077042e009c00c802b008e1a3c53687ed168a0f1c01f88cf15f500fe03b8a6d085e00fc7b44047808e01941fe85bf0095011e2e183ff009500ae1c38077042e13441bf90c10be100661c38027000601dc10b827909a200ac00c92dd01ba220458c87fd1042216444884010b8601a48ea873b0802134461984fb017202bc25986c3096a12c421a88aa802f134400b83fd223e170c01ec5bf00c9009e00184d10226009c115803d002f2d0c023801718d900f6268868707fa016488f402b808e448c627402784561a14089800309a200f200cc4d100ee009c5348ad907722ad2001c0530005003612b849910e5000e004868f0042078400090b100ee00ac004801909a202f405d800d00c2017400090b100ee00ac0108003055a055430d83e511fa0cba001c04d00023e1c0108e19001a090405d80bd01fa01dc0048019045206dc017891116de114c0b580031d5e076c16c885f00ad000e00185270a620b0c7cf400381d2000c3f387e90fb2204c8f188ab1e460804771400d8002003202ec001216200ac02e800d9ef20004004800c80bb02ec05e800100ee002400c84d100ba0186338811302c208ac3f6839507fa061c1a489510d0a303202ec8f7017602f407e800100ee0024026802100ba01840178835055a0d4c471406180ae08ec74e405d8002032c0ed840f055a10ec48881ad00c63a72015c02b2162000402e8095013101760048095001a3da2015c2410452008400490b1005603540d481e1059e0cbc05e8147260a365419d809b05521f2c1d3402b8012014400c802101b200049378f69017619c4217802b238246ac042402b817a0904114806105b2099402e80668033014c000809309a2025400490b11ed2044c067822a801b134407040078de63024154802105aa03ac27280090e921d1c394804d000e01fc39b800f0c624f44154800d1232115c2ca400d85521d1c03a9097001a00aa007c92f0cb5001e03b821709a2000400c8007001e03ec0384019800201dc0d9804d01da0abc00c40718d3a029c9008c3e80df01dc5b4406d82c604aa033c3330bda080a023cb4307f6313a01fc3951609007e0008f5e8037095c9ff807b0852507421394370fb61e440f9801b06a6046c1f480332466007c4314033a4660aea00dc257084e07dc0f984290f224ffc03d87db286e18c400d83eb0d5a04fc019401ba7fe01ec12b84290f26109c0fa838d034208e49ff923304ae06841a2801b27fe01ec2148793084e07d41c6803f049a07dc91891330c62032c0338430807f18c432f845f019100d606f81af0c8600d4029803e806b00d400a403f8e5e021c3309437011206bc321862d004201dc30792330c1604b4324864501be0ed4151835f06aa0e24036848d007e084402380011d3900fe000803e80db071c043404780ee1a1409240239c620c34245400f806e003c59a8c810b82008c52a84ef008e0014000821500e245ec3d34047800232040238c410f86003c59a83fb0046295403693f0808f01bc0078b35004629546408097008d01be97b8c8880db4c8c422400f8046295404b80091912028462082210f6e003c56880a31902168c2f8888b108e1a2a007c0091912028462087b70046295404b817500de01b40028c8125ba0b04441800f0fe60ae460183ad024d028e05180a11881028e64080370046295411187c309de028c63f85a70be2222c423800908463222051c149044e06ac0ef40978046025c52a40a180020024116868f13b2))) (q (q (ReplayFast.packedGroup 5 0x9e00184ac804711ac00a401f801a441400f8015004200044aa401d89a60052009c0771172003e00080030026007433080bf0042000c26980db267a001c318800f0042008a00ec01d0caa000401080030b7a0074006870d260e0004010800303ea07dc50192d100260804269808b04f6008e0278878803b00340008021000601dc849801d005e008c1148231002601948f7814107f60e7c2884023803a00840008003004600dc2b9802703fe08140728f7c804f0084001811080470084000800300ee149c2be92c10c9216f200ec0010006004c010800d2126246c493870d000601dc27484e70282134c0488ad900e6008c840801d04f621e200ec733000607e483a91c6803301dc16f40158006005200bc81b146a0b82007c003096e0432006c003067d001e3548970800b00d40fd4003800a000c0038660800700cc0008029001a0a940018077003a085c268800f002e0064067825b1782068c61a4017806600a40068051000a302403b80d9085e0c1c13392330532437400b90711d190066000802109a201dc01e869d00323124559935703e24fbc36c889b112e07ec45790851d2a0bdc2c182a117d1006600084d100d64e8c391868518cd003e01980010052003402882a5000601dc00e8217000a30240078c47167e324456c83fb00d64d5c5b288451916200401c86ad00322434632802720a2067c613856922ae323201cc07715b20364217830704a60cc2007c033000200a400e84d100ee033c6268ab526ae4b7444188af001e10bc7828bea801f007401484d1000200cc0678077156a000c58c800d00a2085c002804d00421ab46198027017201049d08585026607ec0078465029900ce0008029003a000c2688033007200ec2709123189a305458c935700b500ce014800300ee007401d8033085e0274155808f0f7e420c1084033801a00ec0148032807b2f4c5de80cd151900ee0028391005200340288c0900ee00ec06c842f060e099c00bc2b30482082c2c28017001e017c03e403b8052007400180770b0628b406b4029800e0012006c005000e00146049125000200a4006803b09a2033c0018077003a085c12d8169178100ee00080051812449400e804d0042134401d8bbd18921a749ab81f127de1b6444d9435246607ec457845b25d63c1408287cf0e4a191c2368be905ea09a4346403b8002000c03b801d042e1344035803b0e462f4a01dc001000601dc00e821700d6210c44984d107f100360148001000a3024892800300ee007410b800d1e6600ec6238b3f19222f441fd88a9054e48cc60388e9184d00ee0008029001a3ccc0028c09224a00742688077019e) (ReplayFast.packedGroup 4 0x84001879d0ea21d4c0054013801a50dc40d80cb085a003432b94371036009c001801f0026006c11a802111f2000c0de40278042000c30890ff068607cc7fa91fc8037032c00680030f3a130c35086a90cae47f41a182f080270034a1b881b0196000c03b8013284a065c3d1879d04fa005c32b8026802750dc0468014801b003401680350c62006c71393d100610036010801501d20034317813d2792197412887a8801b00b40068001002a008401b91f90dc200f424e8012805b00542698021039200cc31780011ebe008c705400d801a00d4000868f0c561e7c0228983276600c47b3400d806a168c006802d0d1e18ac3cf8983276600c2006c02100060434330800d221a1ccc84985a3006a000c882803912361e0414288348073020c34782e4801b0004001800d005a1e7c92f878e805b00540a0800d0cc21c6c8498021006a0004001804901e208a4090843d0072010401e802d088a2134447803f00763daa01fc03f0be900f601e8f5e8083424c2d18021006a000403b8d2300da010c9ad403fa7f21d64370403d9dba0a2c707403b9dca0a2c70d40398b46005401080030942126c14286e71c6d00de0a0801480630054001807700625094565403383664f440134031802a000c07487a9284a0e7c616402f80023832014ca490061)) (q (ReplayFast.packedGroup 2 0x34a003c00d000e3024007802b00160072007c007003e0034a1b80cb002a006437980250f8a195c32a801105fd001e0038021005e000c000810d00461f22005c00b0c5e003a005c0db00064cf2003d437002a01e400694371036007c00180770026002c00b87a3046a0b84003833b0d5a0f9a005d4371036) (ReplayFast.packedGroup 0 0x200a40018021000a198439b80038042000c00382290012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26331 : (runProg 6 (evenMask 217) (s26331,get4 s26331 0) p26331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h86 h88 h90 h94 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7778,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z4722 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1520 22),(R Z5634 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2526 113),Z6777,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z975,Z4936,Z975,Z975⟩,⟨(R Z1919 u102 102),(R (R Z5847 u112 112) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,Z6974,Z2767,Z2767⟩⟩,⟨⟨Z390,Z4062,Z390,Z390⟩,⟨(R Z1176 u88 88),Z5120,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6132,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u63 Z3025 63),Z7256,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4368,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1381,(R Z5283 u102 102),Z1381,Z1381⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6458,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3228 u94 94),(R Z7524 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4773,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1629,(R Z5689 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6820,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u116 Z1016 116),Z4990,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1938,Z5931,Z1938,Z1938⟩,⟨(R u127 Z2846 127),(R Z7042 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1196 22),(R Z5158 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2133,Z6210,Z2133,Z2133⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7313 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z633 15),Z4482,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨Z2347,Z6540,Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z7556 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4856 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R Z5735 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6867,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1075,(R Z5024 u102 102),Z1075,Z1075⟩,⟨Z2009,Z5996,Z2009,Z2009⟩,⟨(R u49 Z2921 49),(R Z7174 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z488 90),Z4224,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),(R Z5189 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2165 108),Z6334,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3140 63),Z7413,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4536,Z690,Z690⟩,⟨(R u90 Z1432 90),Z5462,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2363,Z6604,Z2363,Z2363⟩,⟨(R u63 Z3273 63),Z7651,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,Z4910,Z941,Z941⟩,⟨(R Z1814 u100 100),(R (R Z5807 u102 102) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6934,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1092 22),Z5062,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2038,Z6072,Z2038,Z2038⟩,⟨(R Z2988 u26 26),(R Z7208 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z4328,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5254 u112 112),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2189,(R Z6388 u88 88),Z2189,Z2189⟩,⟨Z3199,(R Z7503 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z721 u94 94),(R Z4638 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1491,Z5597,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6719,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7708 u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7819,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4736,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6791,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3763,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z982,(R Z4957 u102 102),Z982,Z982⟩,⟨Z1926,(R Z5851 u120 120),Z1926,Z1926⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6985 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4078,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1181,(R Z5129 u102 102),Z1181,Z1181⟩,⟨Z2084,Z6162,Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z7276,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z602,(R Z4436 u102 102),Z602,Z602⟩,⟨Z1389,(R Z5294 u112 112),Z1389,Z1389⟩,⟨Z2300,Z6470,Z2300,Z2300⟩,⟨(R u63 Z3234 63),(R Z7530 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4782,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5704 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2551 49),Z6828,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1026 22),Z5000,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1942,Z5960,Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z7088 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z5162 u102 102) u120 120),Z1200,Z1200⟩,⟨Z2141,Z6230,Z2141,Z2141⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7336,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4500 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1418 u26 26),(R Z5439 u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2351,Z6556,Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7567 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z877 22),(R (R Z4872 u102 102) u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5748 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6891,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3881,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1080 22),(R Z5028 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2025,Z6026,Z2025,Z2025⟩,⟨(R u113 Z2946 113),Z7186,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4238 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1280,Z5215,Z1280,Z1280⟩,⟨Z2172,(R Z6354 u88 88),Z2172,Z2172⟩,⟨(R u127 Z3154 127),Z7432,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R Z4544 u120 120),Z695,Z695⟩,⟨(R u90 Z1436 90),(R Z5490 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2368,Z6624,Z2368,Z2368⟩,⟨(R u127 Z3297 127),Z7665,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z141,Z141⟩,⟨Z951,(R Z4918 u120 120),Z951,Z951⟩,⟨(R u36 Z1825 36),(R (R Z5813 u102 102) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2727 113),(R Z6947 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨(R u22 Z1096 22),(R Z5069 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u36 Z2042 36),Z6094,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2992,(R Z7227 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z4341,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5259 u102 102),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u108 Z2217 108),Z6402,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3203,(R Z7510 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),(R Z4657 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1496 u94 94),(R Z5604 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7721 u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z4749,Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5656,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6797 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R Z996 u52 52),Z4964,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1930,(R (R Z5869 u112 112) u120 120),Z1930,Z1930⟩,⟨(R (R Z2804 u86 86) u102 102),Z6997,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4110 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u22 Z1186 22),Z5137,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2113,Z6186,Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z7288,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4456 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,(R Z5299 u112 112),Z1394,Z1394⟩,⟨Z2326,(R Z6494 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7542 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R Z4810 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1659,(R (R Z5721 u102 102) u112 112),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6841,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u22 Z257 22),Z3861,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z1063,Z5005,Z1063,Z1063⟩,⟨Z1948,(R Z5974 u88 88),Z1948,Z1948⟩,⟨(R Z2882 u52 52),(R Z7094 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z455,Z4186,Z455,Z455⟩,⟨Z1247,Z5173,Z1247,Z1247⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨(R u108 Z3113 108),Z7381,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4512,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1424 90),Z5443,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2355,Z6568,Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R Z7637 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z913 u86 86),(R Z4880 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z6903 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3980,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u22 Z1084 22),(R Z5039 u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2030,Z6042,Z2030,Z2030⟩,⟨(R u113 Z2955 113),Z7192,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4248,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1318 90),(R Z5238 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2176 108),(R Z6366 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3165 127),(R Z7442 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R Z4592 u102 102),Z704,Z704⟩,⟨Z1445,(R (R Z5503 u112 112) u120 120),Z1445,Z1445⟩,⟨Z2393,Z6658,Z2393,Z2393⟩,⟨Z3324,Z7677,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3721,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z965,Z4926,Z965,Z965⟩,⟨Z1871,(R Z5819 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6952 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z375,(R Z4034 u112 112),Z375,Z375⟩,⟨Z1130,Z5089,Z1130,Z1130⟩,⟨Z2046,Z6104,Z2046,Z2046⟩,⟨Z3003,(R Z7239 u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1355,(R Z5264 u112 112),Z1355,Z1355⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3214,(R (R Z7514 u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z741 15),(R Z4682 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1503,(R Z5618 u102 102),Z1503,Z1503⟩,⟨Z2478,Z6752,Z2478,Z2478⟩,⟨Z3433,Z7746,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4759 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1618,Z5662,Z1618,Z1618⟩,⟨(R u113 Z2538 113),(R Z6804 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z218,Z3827,Z218,Z218⟩,⟨(R u116 Z1005 116),Z4984,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1934,Z5887,Z1934,Z1934⟩,⟨(R u63 Z2811 63),Z7012,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4124,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1192,(R Z5145 u120 120),Z1192,Z1192⟩,⟨Z2125,Z6198,Z2125,Z2125⟩,⟨Z3068,Z7297,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1402,(R Z5308 u112 112),Z1402,Z1402⟩,⟨Z2342,(R Z6520 u94 94),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7550 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4838,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6847,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3868,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1070 u86 86),Z5011,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2001,(R Z5986 u94 94),Z2001,Z2001⟩,⟨Z2912,(R Z7126 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),Z4208,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1260 u26 26),Z5177,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨Z3124,(R Z7402 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z677,Z4524,Z677,Z677⟩,⟨Z1428,(R Z5455 u102 102),Z1428,Z1428⟩,⟨Z2359,Z6588,Z2359,Z2359⟩,⟨(R u63 Z3269 63),Z7645,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,(R Z4902 u120 120),Z926,Z926⟩,⟨Z1808,(R (R Z5798 u102 102) u112 112),Z1808,Z1808⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6915,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1088 22),(R (R Z5051 u112 112) u120 120),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2034,Z6062,Z2034,Z2034⟩,⟨Z2965,(R Z7203 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4320,Z512,Z512⟩,⟨(R u90 Z1328 90),Z5245,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2180,(R Z6376 u88 88),Z2180,Z2180⟩,⟨Z3194,(R Z7489 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z712,(R Z4620 u102 102),Z712,Z712⟩,⟨Z1465,Z5587,Z1465,Z1465⟩,⟨(R Z2399 u102 102),Z6710,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3352,(R Z7693 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z970,Z4931,Z970,Z970⟩,⟨Z1897,(R Z5836 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6969,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z379,Z4044,Z379,Z379⟩,⟨Z1153,(R Z5099 u120 120),Z1153,Z1153⟩,⟨Z2050,Z6122,Z2050,Z2050⟩,⟨(R u90 Z3009 90),Z7249,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z579,(R Z4360 u120 120),Z579,Z579⟩,⟨Z1366,(R Z5278 u102 102),Z1366,Z1366⟩,⟨(R u108 Z2284 108),Z6434,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3224,(R (R Z7520 u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4710 u112 112) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1510,(R Z5623 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6764,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,Z7768,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7799,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4724 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1553,(R Z5635 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R Z6779 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z976,Z4953,Z976,Z976⟩,⟨(R Z1920 u102 102),(R Z5848 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2768 22),Z6980,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z392,Z4064,Z392,Z392⟩,⟨(R Z1177 u88 88),Z5125,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6134,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u63 Z3036 63),Z7263,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z593,Z4424,Z593,Z593⟩,⟨Z1382,(R Z5284 u102 102),Z1382,Z1382⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6460,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R Z3229 u94 94),(R Z7525 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4777,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1630,Z5691,Z1630,Z1630⟩,⟨(R u49 Z2548 49),Z6822,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1017 u88 88),Z4991,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1939,Z5954,Z1939,Z1939⟩,⟨(R u127 Z2847 127),Z7051,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1197 22),(R Z5159 u102 102),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2134,Z6218,Z2134,Z2134⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7318 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z634 15),Z4484,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨Z2348,Z6544,Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7562 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4857,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1723 36),Z5736,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6870,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3878,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1077 22),(R (R Z5025 u102 102) u112 112),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2015,Z6004,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z7176,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z491 90),Z4228,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1268 90),(R Z5191 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2166 108),Z6342,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3151 127),Z7414,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,(R Z4538 u112 112),Z692,Z692⟩,⟨(R u90 Z1433 90),Z5463,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2364,Z6606,Z2364,Z2364⟩,⟨(R u63 Z3274 63),Z7652,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z948,(R Z4912 u102 102),Z948,Z948⟩,⟨(R Z1815 u100 100),(R Z5810 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6935 u94 94),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1093 22),(R Z5064 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2039,Z6076,Z2039,Z2039⟩,⟨(R Z2989 u26 26),(R Z7213 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4334 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5255 u120 120),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2210 u44 44),(R Z6394 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3200,(R Z7505 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z722 u94 94),(R Z4640 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1492,(R Z5599 u102 102),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6721,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z7710 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7829,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4738,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5650 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6794 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3764,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z984,Z4959,Z984,Z984⟩,⟨Z1927,(R (R Z5857 u112 112) u120 120),Z1927,Z1927⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6990 u94 94),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z401,(R Z4086 u102 102),Z401,Z401⟩,⟨(R u22 Z1183 22),Z5131,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2107,Z6174,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7279,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4440,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1390,(R Z5295 u120 120),Z1390,Z1390⟩,⟨Z2313,Z6478,Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R Z7532 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4783,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1655 u94 94),(R Z5706 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6837 u94 94),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R u22 Z1027 22),Z5001,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R Z2855 u120 120),(R Z7089 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4176 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1201,(R Z5163 u102 102),Z1201,Z1201⟩,⟨Z2142,Z6234,Z2142,Z2142⟩,⟨(R u116 Z3106 116),Z7341,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4502 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1421 90),(R Z5440 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2352,Z6562,Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z7590,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u26 26),(R (R Z4873 u102 102) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5749 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6893,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u22 Z1081 22),(R Z5032 u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2027,Z6028,Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R Z7188 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z498,(R Z4240 u112 112),Z498,Z498⟩,⟨Z1287,(R Z5218 u112 112),Z1287,Z1287⟩,⟨(R u108 Z2173 108),(R (R Z6358 u88 88) u94 94),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3162 127),(R Z7434 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨Z1437,(R Z5491 u120 120),Z1437,Z1437⟩,⟨Z2380,Z6632,Z2380,Z2380⟩,⟨(R (R Z3316 u112 112) u120 120),Z7669,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3706,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z952,Z4919,Z952,Z952⟩,⟨(R u36 Z1831 36),(R (R Z5814 u102 102) u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2731 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z356,Z4024,Z356,Z356⟩,⟨(R u22 Z1100 22),(R Z5070 u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u36 Z2043 36),Z6096,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u90 Z2995 90),Z7231,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4342,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5260,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u108 Z2219 108),(R Z6406 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3208,(R Z7511 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),(R Z4659 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1497 u94 94),(R Z5605 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2475 u44 44),Z6748,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3418,(R Z7728 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4751,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6798 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z999,Z4979,Z999,Z999⟩,⟨Z1931,(R (R Z5870 u112 112) u120 120),Z1931,Z1931⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6999,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4112 u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1189,(R Z5139 u102 102),Z1189,Z1189⟩,⟨Z2115,(R Z6190 u94 94),Z2115,Z2115⟩,⟨(R u127 Z3061 127),Z7289,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4458 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1399,(R Z5303 u112 112),Z1399,Z1399⟩,⟨Z2328,(R Z6496 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z7544 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u112 112),Z4812,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5722 u102 102) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6842,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3863,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1064,(R Z5008 u112 112),Z1064,Z1064⟩,⟨Z1950,(R Z5976 u88 88),Z1950,Z1950⟩,⟨Z2883,Z7108,Z2883,Z2883⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1248,(R Z5174 u112 112),Z1248,Z1248⟩,⟨Z2146,Z6286,Z2146,Z2146⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7399 u88 88),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4518 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1425,Z5447,Z1425,Z1425⟩,⟨Z2356,Z6572,Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R Z7641 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,(R Z4885 u112 112),Z917,Z917⟩,⟨(R u36 Z1770 36),(R (R Z5792 u102 102) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6905,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1085 22),Z5040,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u36 Z2031 36),(R Z6046 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2956 113),Z7193,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,Z4250,Z503,Z503⟩,⟨(R u90 Z1322 90),Z5240,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2177 108),(R Z6368 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3166 127),Z7451,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4604 u102 102),Z706,Z706⟩,⟨Z1447,(R Z5504 u112 112),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u112 112),Z6666,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3325,Z7683,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3722,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z966,(R Z4928 u102 102),Z966,Z966⟩,⟨Z1873,(R Z5820 u120 120),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R Z6955 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z376,(R Z4036 u112 112),Z376,Z376⟩,⟨Z1135,Z5091,Z1135,Z1135⟩,⟨(R u36 Z2047 36),Z6110,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u90 Z3004 90),(R Z7240 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z562,Z4352,Z562,Z562⟩,⟨Z1356,(R Z5265 u120 120),Z1356,Z1356⟩,⟨(R u108 Z2271 108),Z6424,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3215,(R (R Z7515 u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),(R Z4684 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1504,(R Z5619 u102 102),Z1504,Z1504⟩,⟨(R Z2479 u44 44),(R Z6753 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3434,Z7750,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4765 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1623,(R Z5673 u102 102),Z1623,Z1623⟩,⟨(R u113 Z2540 113),(R Z6805 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u116 Z1006 116),(R Z4987 u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1935,Z5895,Z1935,Z1935⟩,⟨(R u63 Z2814 63),Z7014,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1193 22),Z5146,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2128,Z6200,Z2128,Z2128⟩,⟨Z3071,Z7298,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),Z4468,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1403,(R Z5309 u112 112),Z1403,Z1403⟩,⟨Z2343,(R Z6526 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7551 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4848,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6848,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z275,Z3873,Z275,Z275⟩,⟨(R Z1071 u86 86),(R Z5021 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2002,(R Z5987 u94 94),Z2002,Z2002⟩,⟨(R u49 Z2914 49),Z7129,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4210,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),(R Z5183 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,(R Z6306 u94 94),Z2156,Z2156⟩,⟨(R u63 Z3126 63),(R Z7404 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z683,Z4528,Z683,Z683⟩,⟨Z1429,Z5457,Z1429,Z1429⟩,⟨Z2360,Z6596,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7646,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z4904,Z934,Z934⟩,⟨Z1809,(R (R Z5799 u102 102) u120 120),Z1809,Z1809⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6921 u94 94),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1089 22),(R Z5052 u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u36 Z2035 36),Z6064,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2966,(R (R Z7204 u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),Z4322,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1329 90),Z5246,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2181,(R Z6378 u88 88),Z2181,Z2181⟩,⟨Z3195,(R Z7494 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z715,Z4628,Z715,Z715⟩,⟨Z1470,(R Z5589 u102 102),Z1470,Z1470⟩,⟨(R (R Z2400 u102 102) u112 112),Z6715,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3357,(R Z7695 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z971,(R Z4933 u112 112),Z971,Z971⟩,⟨Z1911,(R Z5839 u112 112),Z1911,Z1911⟩,⟨Z2750,(R Z6971 u94 94),Z2750,Z2750⟩⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z6124,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u90 Z3010 90),Z7251,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨Z1369,(R Z5280 u102 102),Z1369,Z1369⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6450 u94 94),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3225 u94 94),(R (R Z7521 u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4712 u112 112) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1514 22),(R Z5624 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2518 49),(R Z6765 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7769,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7801,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4728 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5636,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6780,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z188,Z3761,Z188,Z188⟩,⟨Z978,Z4954,Z978,Z978⟩,⟨(R Z1922 u102 102),(R Z5849 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2769 22),(R Z6982 u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z394,Z4072,Z394,Z394⟩,⟨(R Z1179 u88 88),Z5126,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z6136,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u63 Z3037 63),Z7268,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4426,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1387,(R Z5288 u112 112),Z1387,Z1387⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6466,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7527 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4780 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1631,Z5692,Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6823,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,(R Z4993 u102 102),Z1023,Z1023⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨(R u127 Z2849 127),(R Z7083 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1198 22),(R Z5160 u102 102),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2135,Z6220,Z2135,Z2135⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7332 u94 94),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z645 79),Z4492,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R Z5434 u102 102),Z1414,Z1414⟩,⟨Z2349,Z6548,Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z7563 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4858,Z864,Z864⟩,⟨Z1737,Z5737,Z1737,Z1737⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6873,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3879,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1078 22),(R (R Z5026 u102 102) u120 120),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2016,Z6006,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7177 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,Z4232,Z492,Z492⟩,⟨(R u90 Z1271 90),Z5192,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2168,Z6346,Z2168,Z2168⟩,⟨(R u127 Z3152 127),(R Z7423 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,(R Z4540 u112 112),Z693,Z693⟩,⟨(R u90 Z1434 90),(R Z5474 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2365,Z6614,Z2365,Z2365⟩,⟨(R u127 Z3291 127),Z7654,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z949,Z4914,Z949,Z949⟩,⟨(R u36 Z1819 36),(R (R (R Z5811 u102 102) u112 112) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2700,Z6939,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),(R Z4016 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1094 22),Z5066,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2040,Z6078,Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z7214 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4336 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5256,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2212 u44 44),(R Z6398 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R Z7506 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z723 u94 94),Z4644,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1494 u94 94),Z5600,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6723,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7714 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4740,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5651 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3765,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z987,(R Z4962 u112 112),Z987,Z987⟩,⟨Z1928,(R (R Z5863 u112 112) u120 120),Z1928,Z1928⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6993,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4092,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1184 22),(R Z5135 u120 120),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2108,(R Z6178 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7281,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z605,Z4452,Z605,Z605⟩,⟨Z1392,Z5296,Z1392,Z1392⟩,⟨Z2318,Z6486,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7537 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4802,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5717 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6839,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u22 Z1031 22),(R Z5003 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1944,Z5964,Z1944,Z1944⟩,⟨Z2875,(R Z7091 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,(R Z5164 u102 102),Z1202,Z1202⟩,⟨Z2143,(R Z6238 u88 88),Z2143,Z2143⟩,⟨(R u116 Z3108 116),(R Z7351 u94 94),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4504 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1422 90),Z5441,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2353,Z6564,Z2353,Z2353⟩,⟨(R u127 Z3263 127),(R Z7633 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z904 90),Z4876,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1762 u100 100),(R Z5750 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6899,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3915,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1082 22),(R Z5033 u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2028,Z6030,Z2028,Z2028⟩,⟨(R u113 Z2952 113),Z7190,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4242 u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1316 90),(R Z5219 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2174 108),(R Z6362 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3163 127),(R Z7435 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,Z4550,Z697,Z697⟩,⟨Z1438,Z5492,Z1438,Z1438⟩,⟨Z2381,Z6648,Z2381,Z2381⟩,⟨Z3317,Z7671,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3716,Z158,Z158⟩,⟨Z960,Z4920,Z960,Z960⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z5815 u102 102) u120 120),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2732 113),(R Z6949 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z359,Z4028,Z359,Z359⟩,⟨(R u22 Z1102 22),Z5071,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2044,Z6098,Z2044,Z2044⟩,⟨(R u90 Z2998 90),Z7236,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4343,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u108 Z2224 108),Z6410,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R (R Z7512 u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4664 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1499,Z5606,Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6749,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3420,Z7741,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4753,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,(R Z5660 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R Z6799 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u116 Z1000 116),Z4980,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1932,(R Z5872 u120 120),Z1932,Z1932⟩,⟨Z2806,Z7007,Z2806,Z2806⟩⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,⟨Z1190,Z5141,Z1190,Z1190⟩,⟨Z2119,Z6194,Z2119,Z2119⟩,⟨(R u127 Z3062 127),Z7292,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4460 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨Z2329,(R Z6510 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z7546 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3586,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,Z4827,Z811,Z811⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6844,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1065,(R Z5009 u120 120),Z1065,Z1065⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R Z2884 u52 52),Z7112,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z480 u26 26),Z4194,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1257 u26 26),(R Z5175 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2153,(R Z6294 u88 88),Z2153,Z2153⟩,⟨(R u116 Z3115 116),(R (R Z7400 u88 88) u94 94),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4520 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1426,Z5452,Z1426,Z1426⟩,⟨Z2357,Z6578,Z2357,Z2357⟩,⟨(R u63 Z3267 63),Z7643,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R Z4886 u120 120),Z922,Z922⟩,⟨(R u36 Z1771 36),(R (R Z5793 u102 102) u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2682 116),(R Z6906 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3984,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1086 22),Z5041,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2032,Z6054,Z2032,Z2032⟩,⟨(R u113 Z2958 113),Z7195,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4252,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),(R Z5243 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2178 108),(R Z6370 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3175,Z7459,Z3175,Z3175⟩⟩,⟨⟨Z708,(R (R Z4608 u102 102) u112 112),Z708,Z708⟩,⟨Z1452,(R Z5506 u120 120),Z1452,Z1452⟩,⟨(R (R Z2396 u102 102) u112 112),Z6670,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3335,Z7684,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z162,Z3724,Z162,Z162⟩,⟨Z967,Z4929,Z967,Z967⟩,⟨Z1881,(R (R Z5832 u112 112) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2743 113),(R Z6957 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z377,(R Z4038 u120 120),Z377,Z377⟩,⟨Z1141,(R Z5093 u102 102),Z1141,Z1141⟩,⟨(R u36 Z2048 36),(R Z6114 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z3006 90),(R Z7241 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z565,(R Z4356 u112 112),Z565,Z565⟩,⟨Z1362,Z5266,Z1362,Z1362⟩,⟨(R u108 Z2272 108),Z6426,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3217,(R (R Z7516 u88 88) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1508 22),(R (R Z5621 u102 102) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2511 49),Z6757,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,Z7752,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4767,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1624,(R Z5679 u102 102),Z1624,Z1624⟩,⟨Z2541,(R Z6818 u94 94),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u116 Z1011 116),(R Z4988 u120 120),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1936,(R Z5899 u88 88),Z1936,Z1936⟩,⟨(R u63 Z2815 63),Z7020,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1194 22),Z5147,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2130,Z6202,Z2130,Z2130⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7308 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R Z5310 u120 120),Z1404,Z1404⟩,⟨Z2344,(R Z6530 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7553 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4851,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6856,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R Z1072 u86 86),(R Z5022 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2004,(R Z5988 u94 94),Z2004,Z2004⟩,⟨(R u49 Z2917 49),Z7135,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4220 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1264 90),Z5186,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2163 108),Z6310,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3127 63),(R Z7409 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4530,Z688,Z688⟩,⟨Z1430,(R Z5460 u112 112),Z1430,Z1430⟩,⟨Z2361,Z6598,Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z7648,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z4908,Z935,Z935⟩,⟨(R Z1812 u100 100),(R Z5800 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6930,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1090 22),(R Z5054 u120 120),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u36 Z2036 36),Z6068,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2977,(R Z7205 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1330 90),Z5247,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2182,(R Z6380 u88 88),Z2182,Z2182⟩,⟨Z3196,(R (R Z7501 u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z718 u94 94),(R Z4634 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1471,Z5591,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6716,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3366,(R Z7703 u94 94),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z972,(R Z4934 u120 120),Z972,Z972⟩,⟨Z1913,(R Z5843 u112 112),Z1913,Z1913⟩,⟨Z2753,Z6972,Z2753,Z2753⟩⟩,⟨⟨Z383,Z4052,Z383,Z383⟩,⟨Z1168,Z5116,Z1168,Z1168⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6126 u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3012,Z7253,Z3012,Z3012⟩⟩,⟨⟨(R Z587 u44 44),Z4364,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1370,(R (R Z5281 u102 102) u112 112),Z1370,Z1370⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6455,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R Z3226 u94 94),(R Z7522 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1515 22),(R Z5628 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),Z6767,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7774,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7813,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4730,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5647 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6782 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3762,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z981,Z4955,Z981,Z981⟩,⟨Z1925,(R Z5850 u120 120),Z1925,Z1925⟩,⟨(R u22 Z2773 22),(R Z6984 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z397,Z4076,Z397,Z397⟩,⟨(R Z1180 u88 88),Z5127,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7270,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4428,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1388,(R Z5289 u120 120),Z1388,Z1388⟩,⟨Z2295,Z6468,Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z7529 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z35,Z35⟩,⟨(R u79 Z785 79),(R Z4781 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5702 u112 112) u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),Z6827,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1025 22),Z4995,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1941,Z5958,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R Z7085 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,(R (R Z5161 u102 102) u112 112),Z1199,Z1199⟩,⟨Z2136,Z6226,Z2136,Z2136⟩,⟨(R u116 Z3099 116),Z7333,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4498 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1415 u26 26),Z5436,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2350,Z6554,Z2350,Z2350⟩,⟨(R u127 Z3259 127),(R Z7566 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z876 22),(R Z4869 u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5747 u112 112) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6880,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3880,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1079 22),(R Z5027 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2024,Z6016,Z2024,Z2024⟩,⟨(R u113 Z2943 113),Z7181,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z496,Z4236,Z496,Z496⟩,⟨Z1273,Z5211,Z1273,Z1273⟩,⟨Z2169,(R Z6350 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3153 127),Z7424,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R Z4542 u120 120),Z694,Z694⟩,⟨(R u90 Z1435 90),(R (R Z5478 u102 102) u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2366,Z6622,Z2366,Z2366⟩,⟨(R u127 Z3294 127),Z7659,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,⟨Z950,(R Z4917 u112 112),Z950,Z950⟩,⟨(R u36 Z1822 36),(R (R Z5812 u102 102) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),Z6944,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z4018,Z349,Z349⟩,⟨(R u22 Z1095 22),Z5068,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2041 36),Z6086,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2991 u26 26),(R Z7216 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),Z4340,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1338 90),Z5257,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2214 u44 44),(R Z6400 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3202,(R Z7508 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z726 15),Z4648,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1495 u94 94),Z5601,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6729,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,(R Z7716 u94 94),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4742 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5654 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6796 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3771,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z995 u52 52),(R Z4963 u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1929,(R Z5865 u112 112),Z1929,Z1929⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6994,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4108 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u22 Z1185 22),Z5136,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2110,Z6182,Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z7282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4454 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨Z2319,Z6490,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7539 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4806,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1657 u88 88),(R Z5718 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6840,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z256,Z3860,Z256,Z256⟩,⟨(R u22 Z1032 22),Z5004,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1947,Z5970,Z1947,Z1947⟩,⟨(R Z2880 u52 52),(R Z7093 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1235,(R Z5169 u120 120),Z1235,Z1235⟩,⟨Z2144,(R Z6250 u94 94),Z2144,Z2144⟩,⟨(R u116 (R u108 Z3111 108) 116),Z7355,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4510,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1423 90),Z5442,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2354,Z6566,Z2354,Z2354⟩,⟨Z3264,(R Z7634 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z905 90),(R Z4879 u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1763 u102 102),(R Z5751 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6902,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3976,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1083 22),(R Z5038 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,Z6034,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z7191 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4244 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1317 90),Z5236,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2175 108),(R Z6364 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),(R Z7437 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,Z4552,Z702,Z702⟩,⟨Z1439,Z5493,Z1439,Z1439⟩,⟨Z2384,Z6652,Z2384,Z2384⟩,⟨Z3323,Z7674,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z964,Z4924,Z964,Z964⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5816 u102 102),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u113 Z2733 113),(R Z6951 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z365,Z4032,Z365,Z365⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨Z2045,Z6102,Z2045,Z2045⟩,⟨Z3002,(R Z7238 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4346,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R u108 Z2225 108),Z6412,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3211,(R (R Z7513 u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),(R Z4680 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1502 22),Z5607,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2477 u44 44),(R Z6750 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3432,Z7744,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4757,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1617,Z5661,Z1617,Z1617⟩,⟨(R u113 Z2537 113),(R Z6800 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1004,(R Z4982 u102 102),Z1004,Z1004⟩,⟨Z1933,Z5879,Z1933,Z1933⟩,⟨(R u63 Z2808 63),Z7009,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R Z5144 u112 112),Z1191,Z1191⟩,⟨Z2122,Z6196,Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z7296 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z612,Z4464,Z612,Z612⟩,⟨Z1401,(R (R Z5307 u112 112) u120 120),Z1401,Z1401⟩,⟨Z2330,(R Z6518 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z7548 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4836,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5724 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),Z6846,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3866,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1069,Z5010,Z1069,Z1069⟩,⟨Z1978,Z5984,Z1978,Z1978⟩,⟨(R Z2885 u52 52),Z7117,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R Z482 u26 26),Z4204,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1259 u26 26),Z5176,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z6298,Z2154,Z2154⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7401 u88 88),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨Z1427,Z5453,Z1427,Z1427⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z7644,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,(R (R Z4898 u112 112) u120 120),Z925,Z925⟩,⟨(R u36 Z1772 36),(R Z5797 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u116 Z2688 116),Z6910,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1087 22),Z5050,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2033,(R Z6058 u94 94),Z2033,Z2033⟩,⟨Z2961,Z7200,Z2961,Z2961⟩⟩,⟨⟨Z507,Z4318,Z507,Z507⟩,⟨(R u90 Z1324 90),(R Z5244 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2179,(R Z6374 u88 88),Z2179,Z2179⟩,⟨Z3177,Z7472,Z3177,Z3177⟩⟩,⟨⟨Z710,(R (R Z4612 u102 102) u120 120),Z710,Z710⟩,⟨Z1464,(R Z5507 u120 120),Z1464,Z1464⟩,⟨(R (R Z2398 u102 102) u112 112),Z6698,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3341,(R Z7689 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z172,Z3733,Z172,Z172⟩,⟨Z969,Z4930,Z969,Z969⟩,⟨Z1896,(R Z5834 u112 112),Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z6960 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z378,(R Z4040 u120 120),Z378,Z378⟩,⟨Z1151,Z5095,Z1151,Z1151⟩,⟨(R u36 Z2049 36),Z6118,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z3007 90),(R Z7246 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z576,(R Z4358 u120 120),Z576,Z576⟩,⟨Z1364,Z5267,Z1364,Z1364⟩,⟨(R u108 Z2278 108),Z6428,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3220,(R (R Z7518 u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),(R Z4700 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1509 22),(R (R Z5622 u102 102) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2512 49),Z6762,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3437,Z7764,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4769,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1627,Z5688,Z1627,Z1627⟩,⟨(R u49 Z2546 49),Z6819,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u116 Z1012 116),Z4989,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1937,Z5907,Z1937,Z1937⟩,⟨(R u63 Z2826 63),Z7032,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1195 22),(R Z5157 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2131,Z6208,Z2131,Z2131⟩,⟨(R Z3094 u44 44),(R (R Z7309 u88 88) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4472,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1411,(R Z5311 u120 120),Z1411,Z1411⟩,⟨Z2345,Z6536,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7555 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4852,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6861,Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),(R Z5023 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2006,Z5992,Z2006,Z2006⟩,⟨(R u49 Z2920 49),Z7150,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z4222,Z486,Z486⟩,⟨(R u90 Z1265 90),(R (R Z5187 u112 112) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2164 108),Z6326,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3128 63),(R Z7412 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4532,Z689,Z689⟩,⟨(R u90 Z1431 90),(R Z5461 u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2362,Z6600,Z2362,Z2362⟩,⟨(R u63 Z3272 63),Z7650,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z940,Z4909,Z940,Z940⟩,⟨(R Z1813 u100 100),(R Z5801 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6932 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4004,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1091 22),(R Z5055 u120 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u36 Z2037 36),Z6070,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2987 u26 26),(R Z7206 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1334 90),Z5251,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2187,(R Z6386 u88 88),Z2187,Z2187⟩,⟨Z3197,(R Z7502 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z720 u94 94),(R Z4636 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1490,Z5596,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6718,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7705 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z179,Z3758,Z179,Z179⟩,⟨Z973,Z4935,Z973,Z973⟩,⟨(R Z1918 u102 102),(R Z5844 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2757 22),Z6973,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,⟨Z1171,(R Z5118 u102 102),Z1171,Z1171⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6130,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3024 63),Z7255,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4366,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1375,(R (R Z5282 u102 102) u120 120),Z1375,Z1375⟩,⟨(R (R u108 Z2291 108) u112 112),Z6456,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R Z3227 u94 94),(R Z7523 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4720 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1516,(R Z5629 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6772,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26331 ok26331)
