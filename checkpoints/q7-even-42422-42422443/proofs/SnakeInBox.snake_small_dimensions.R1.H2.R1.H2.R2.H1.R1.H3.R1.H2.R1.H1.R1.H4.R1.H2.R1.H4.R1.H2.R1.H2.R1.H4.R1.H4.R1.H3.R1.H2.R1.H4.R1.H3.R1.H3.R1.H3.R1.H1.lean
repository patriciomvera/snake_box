import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408135) (lf 8117459179931387346952) (lf 90117)) (node (lf 1564833) (lf 13087719478) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 9298023790048298139676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 122607894986764) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205138888510980100) (lf 3277113) (lf 936849887495389204) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 1116999922186387510) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858284177) (lf 119860189937736) (lf 114912858284177) (lf 114912858284177)) (node (lf 8855513644349823500462) (lf 122609640030244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3162467) (lf 134148204101668) (lf 1204243)) (node (lf 65424633258023) (lf 918817896531165200) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040009) (lf 8265006138411358617658) (lf 2040009) (lf 2040009)) (node (lf 16712130803) (lf 114362028589112) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 837759150552727568) (lf 8560235107285029503032) (lf 31337759285257)) (node (lf 16980074677) (lf 918833290231054360) (lf 16980074677) (lf 16980074677)) (node (lf 1827023) (lf 8855446074954330406990) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 122610311331932) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1204359) (lf 3178773) (lf 4563697676) (lf 1204359)) (node (lf 6509830173) (lf 14362632278) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 98967723868206) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 105013292859412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033271307) (lf 3227973) (lf 801731996492808228) (lf 5033271307)) (node (lf 1974465) (lf 927851487487967304) (lf 1974465) (lf 1974465)) (node (lf 8855446076609906966672) (lf 119861129461846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986913395) (lf 860288695038050342) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013756563) (lf 3375473) (lf 108856349327402) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 117657408552976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 7896134310629814681664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 14966980676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393353) (lf 878287699444989976) (lf 13959528516) (lf 12416393353)) (node (lf 516155) (lf 918844285347495960) (lf 516155) (lf 516155)) (node (lf 843843) (lf 12818571300) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 1044909887320064008) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1044936275599491084) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 16912769148) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 121510062301387) (lf 123157382692916) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960523) (lf 114359142178836) (lf 7449960523) (lf 7449960523))) (node (node (lf 1206980094371930116) (lf 3408207) (lf 1044932977064558628) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 136353133650040) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 7600923345159537033262) (lf 1810643) (lf 1810643)) (node (lf 16309182643) (lf 122607492284458) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 3506553) (lf 828760195219259442) (lf 10182836931262867980292)) (node (lf 11511308769138242387992) (lf 7896134284241535614992) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725987057693) (lf 1117004871196672072) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018041) (lf 945864779774967878) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 1080953530968047640) (lf 1044950576230367314) (lf 14698111123)) (node (lf 1597507) (lf 9150548914451132366872) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004393985495842824) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 74774038741000) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79187223900077411688054791) (lf 3195179) (lf 1099005860212703244) (lf 79187223900077411688054791)) (node (lf 10847144912193109418018) (lf 112163273736244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405666967751) (lf 13691732026) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 14965620772) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3391835) (lf 127550328700964) (lf 11745222791)) (node (lf 64324987297813) (lf 1008926176385433690) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 8265042163909842763828) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 105015306387506) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 107214463729699) (lf 945857082321043512) (lf 3691192343)) (node (lf 1531963) (lf 98966247473176) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1080981572004216918) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813397) (lf 112163273539612) (lf 10805813397) (lf 10805813397)) (node (lf 47834057990151) (lf 113260167282716) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1044940126038065160) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 7305739390291907379208) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155655) (lf 3260681) (lf 1044949471886901256) (lf 155655)) (node (lf 1564827) (lf 12885450816) (lf 1564827) (lf 1564827)) (node (lf 14027399367) (lf 9150485866255372320796) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 122608834625548) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 3506491) (lf 891794094777991188) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 1008913531397734458) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085556937) (lf 138551887888456) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380161132323242088) (lf 127558314950692) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3178857) (lf 114360349917222) (lf 5570207763)) (node (lf 101717107957927) (lf 6641530507245635469328) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 918844288031850560) (lf 15101141145) (lf 15101141145)) (node (lf 16577880279) (lf 1044940129259290680) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 112163273441296) (lf 1044936275868319800) (lf 10330428896601853558792)) (node (lf 12953493661) (lf 9297969744653746339864) (lf 12953493661) (lf 12953493661)) (node (lf 12987084341976450695200) (lf 9298140915524447191126) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980549853) (lf 1099005865245966440) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335435) (lf 3326229) (lf 134148203511820) (lf 1335435)) (node (lf 4362346513) (lf 14631329882) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 109962840309806) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388489) (lf 1004393986301149204) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5033385995) (lf 3162439) (lf 101158828195876) (lf 5033385995)) (node (lf 1466419) (lf 1008916280780783688) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 123159932829786) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 1004411579695415334) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 3506545) (lf 127550328700970) (lf 1220629)) (node (lf 31339772813337) (lf 138548129792016) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 8265123235300205346880) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 120952655151172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 878300893584719896) (lf 127550597431364) (lf 3959660571)) (node (lf 1564859) (lf 9298059816646293913624) (lf 1564859) (lf 1564859)) (node (lf 942147) (lf 122609103093823) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 6567707497755597504520) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 13959200780) (lf 10000343173)) (node (lf 352291) (lf 878301994572759086) (lf 352291) (lf 352291)) (node (lf 120960239378634) (lf 102266795671606) (lf 120960239378634) (lf 120960239378634)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3539279) (lf 891813885987192868) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 1117005970372755534) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787605) (lf 7896134300734210031662) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867109) (lf 6375899178) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 3375485) (lf 1044932977064706098) (lf 10537312403)) (node (lf 106115288719513) (lf 85772107743256) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 8043744296414825070664) (lf 15101305051) (lf 15101305051)) (node (lf 8389615731) (lf 1044957722384859206) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 1134990677303123992) (lf 134154378182764) (lf 8043618171440365453450)) (node (lf 680003) (lf 9298140881439586730008) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1004400582565707784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 74771354435592) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 81368424153108) (lf 13355786375)) (node (lf 100617059360903) (lf 981891933230809140) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 109964048269376) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960495) (lf 122607894986788) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 3178845) (lf 990900775847247908) (lf 1187857)) (node (lf 101716973740181) (lf 1080987068958376032) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843415) (lf 1080976072835465268) (lf 1843415) (lf 1843415)) (node (lf 16980549861) (lf 122609506598962) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 123158389325859) (lf 1098979471933341752) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 109961363914776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832738461) (lf 1117012568046501978) (lf 14832738461) (lf 14832738461)) (node (lf 9298289549712696230074) (lf 122610312151132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 981891931620196380) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 131951865233436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 1099000913752653832) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 8560117987306438590472) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 8560280116893024223240) (lf 548883)) (node (lf 1826967) (lf 13422362691) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 1008918477186793500) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 122609640030220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 684626317392527492) (lf 3408193) (lf 1098959680724041748) (lf 684626317392527492)) (node (lf 131403384938639) (lf 112163071483968) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 16107798640) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657395039200706664) (lf 14966161444) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 3309929) (lf 101159633616938) (lf 5570256915)) (node (lf 135802102669479) (lf 95667175669776) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 9298059838636526469184) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 981874338628845584) (lf 945864778902454340) (lf 10268893321)) (node (lf 16980123805) (lf 7379562404179991855128) (lf 16980123805) (lf 16980123805)) (node (lf 17248821457) (lf 9298167939321234718810) (lf 17248821457) (lf 17248821457)) (node (lf 1056879) (lf 666607512983797768) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 101158828195852) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 15033983072) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 136351119769646) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 1004403881905946644) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 111061010333835) (lf 3342663) (lf 7248101412) (lf 111061010333835)) (node (lf 63225610002451) (lf 1117002671837872200) (lf 63225610002451) (lf 63225610002451)) (node (lf 12470404365078690807826) (lf 131956428636256) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577896691) (lf 1044940128051331110) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 3277173) (lf 108858899480618) (lf 15944596496389)) (node (lf 66524279136281) (lf 918839886764048400) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 9298167925027583557696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130745) (lf 12818677828) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127819) (lf 900827138058944536) (lf 114362497728582) (lf 6107127819)) (node (lf 1441187619047669792) (lf 1135019266484961304) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990885) (lf 127558314950719) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 9002677715489687502856) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 114362497417228) (lf 1543577607)) (node (lf 1315079680977813508) (lf 927848737299611694) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 61028197556295) (lf 113261912113206) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 1044957719029415956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723143) (lf 3293523) (lf 990893079265738788) (lf 5301723143)) (node (lf 31339638579221) (lf 981902379597906006) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 7379562419573154644020) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724918087124272316468) (lf 13960208426) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147957909) (lf 3539325) (lf 9002902918560800620594) (lf 12147957909)) (node (lf 136901614280857) (lf 918820096091324440) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 9298140907827865796680) (lf 14832853197) (lf 14832853197)) (node (lf 8255332443) (lf 1099000917913403462) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143888187405) (lf 10469531676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259681833026) (lf 9298239960631389061144) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047258181) (lf 122604673859592) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 1098953083654062088) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 81371108507668) (lf 13355901063)) (node (lf 1035923583015338118) (lf 1135006073083625524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125265038) (lf 119859653066816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 108864469516324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 3318163) (lf 120960238452772) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 1117024662070427760) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255881) (lf 8265105214304626065460) (lf 15101255881) (lf 15101255881)) (node (lf 8121147507) (lf 1044957721042681906) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 734172510832263184) (lf 891813888537444408) (lf 12282159239)) (node (lf 16845856923) (lf 119856968712216) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 1135030265090900064) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 990907373118521426) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 188431) (lf 1135014318951071772) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 918833290499489820) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 12818087948) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 909801896486141960) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 81366276538380) (lf 1204357)) (node (lf 1318945) (lf 1671235) (lf 1318945) (lf 1318945)) (node (lf 15638012041) (lf 8265069172313467502620) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487820872) (lf 127558314950668) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900803498022609030) (lf 3522881) (lf 9002902902068126203924) (lf 900803498022609030)) (node (lf 1974447) (lf 1116999922857476160) (lf 1974447) (lf 1974447)) (node (lf 132506252353681) (lf 123159127523406) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 105014500868134) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013707411) (lf 3260781) (lf 990893079265738794) (lf 12013707411)) (node (lf 135801968320663) (lf 105562780467216) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694859) (lf 1008918479602712640) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 111057050353732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876937) (lf 1080971122617221136) (lf 1044946171204288580) (lf 10268876937)) (node (lf 2072733) (lf 8043645190834743672856) (lf 2072733) (lf 2072733)) (node (lf 876645) (lf 122604673818632) (lf 876645) (lf 876645)) (node (lf 974959) (lf 74771354189832) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 101159633616908) (lf 2483101701)) (node (lf 12953329817) (lf 16107724912) (lf 12953329817) (lf 12953329817)) (node (lf 8043708269824413548682) (lf 109963242962996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621449416) (lf 891794096455729172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 891810587452260388) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 117661435977814) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134419) (lf 138554572243056) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 122606687453222) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 7305739413381651562546) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 8265042144118633463824) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 963882483865796680) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 134148203995204) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 963859940656201752) (lf 1044943972449714246) (lf 10537361547)) (node (lf 1581241) (lf 9298086838244058185752) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 1004384089891045384) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 891787497707962376) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 127557308317708) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 1135014320159031342) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 136351656640566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1639378441600868458) (lf 1099000914557960212) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11745239183) (lf 3473751) (lf 108856349327396) (lf 11745239183)) (node (lf 64324987412501) (lf 1080981571400237142) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672326) (lf 8855301945472603127860) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114419) (lf 127558314950698) (lf 16712114419) (lf 16712114419))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 1098976173398786098) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 8855139800492854706200) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 121510733389981) (lf 963883583645859918) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599027) (lf 990902975072010314) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164982626875818004) (lf 878300893853155356) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459221259480481796) (lf 100066027552796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693605) (lf 1004413776705437704) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 8117369107938839773192) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3359031) (lf 7305712375291212873748) (lf 13745036271623)) (node (lf 58827831894059) (lf 963877534855512118) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595533) (lf 138551351017536) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943791) (lf 122609103093796) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 3473761) (lf 1044956066809085988) (lf 10805715081)) (node (lf 1098979476296319124) (lf 5756068777307456864272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 9298023804341949300790) (lf 16711868569) (lf 16711868569)) (node (lf 7986896983) (lf 105015709040696) (lf 7986896983) (lf 7986896983))) (node (node (lf 1253401) (lf 878297594512916496) (lf 990906279579582520) (lf 1253401)) (node (lf 1581243) (lf 138548666662936) (lf 1581243) (lf 1581243)) (node (lf 778319) (lf 8043744299713359953998) (lf 778319) (lf 778319)) (node (lf 14020102025499227619436) (lf 122609640243282) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86441664369572614215221262) (lf 12080930868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 7379562406379015110684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 122606686879756) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 74774039003144) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 891787500258377736) (lf 155653)) (node (lf 1826977) (lf 12483584058) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 918844285615931420) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 12818350092) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 3359035) (lf 8560117993903508357140) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 1135014320695902262) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353743) (lf 123158724870216) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 120952655151140) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3195235) (lf 91264028852262) (lf 1543675923)) (node (lf 65424633159703) (lf 8043465042451602014224) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 8855301948771138011194) (lf 1646745) (lf 1646745)) (node (lf 16712130791) (lf 122609506648120) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 864780748316999696) (lf 8560280143281303289912) (lf 84626873552489231146975240)) (node (lf 1532061) (lf 7896017195049270280216) (lf 1532061) (lf 1532061)) (node (lf 1843297) (lf 9150593980134220103758) (lf 1843297) (lf 1843297)) (node (lf 16980599005) (lf 1099000919389798492) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335431) (lf 3195157) (lf 13958938636) (lf 1335431)) (node (lf 2214797329) (lf 14362001475) (lf 2214797329) (lf 2214797329)) (node (lf 58829979607051) (lf 100067235512366) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404873) (lf 122605478903828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3260741) (lf 828753594659684388) (lf 2885804043)) (node (lf 1974417) (lf 963880284506996808) (lf 1974417) (lf 1974417)) (node (lf 8855446076609906933904) (lf 123159664394326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852679251) (lf 1004403883113906214) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3441009) (lf 111055641018410) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 123154966773776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 8265069192104676802624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 115461539381316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 10939990040) (lf 134154378182724) (lf 6789122479188201341064)) (node (lf 516151) (lf 7600959361861928157208) (lf 516151) (lf 516151)) (node (lf 843811) (lf 122606687084582) (lf 843811) (lf 843811)) (node (lf 2105583) (lf 74774038544392) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 101162317971468) (lf 2483200005)) (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (node (lf 120960239378634) (lf 131953475846196) (lf 120960239378634) (lf 120960239378634)) (node (lf 7449960491) (lf 122609506353172) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3440975) (lf 97863783039012) (lf 1171471)) (node (lf 6863008549520194945170) (lf 138552156905596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007251) (lf 8265006131814288850990) (lf 2007251) (lf 2007251)) (node (lf 2007157) (lf 105015708942378) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 3539321) (lf 891810587452407858) (lf 10182836931263069331460)) (node (lf 106115288719541) (lf 8265105194513416765456) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567320846489067610) (lf 1135019269706186824) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16712016057) (lf 1004418178912763974) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627467) (lf 1080971123154092056) (lf 1044956073788506204) (lf 12550627467)) (node (lf 565315) (lf 9298122867041077215256) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 105012487602184) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 1098953083654012936) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 81366679322644) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 927848737702264884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858267791) (lf 123157785346106) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 105015306240036) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3440987) (lf 7248314404) (lf 13892706439)) (node (lf 11363716797751741530132) (lf 1117012567442522202) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650887) (lf 963882482523619380) (lf 16577650887) (lf 16577650887)) (node (lf 16712114405) (lf 122607492431922) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 107214597963811) (lf 990893079265837112) (lf 5838675991)) (node (lf 32439015923739) (lf 100065759117336) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890863261) (lf 1117010369023246422) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846315707) (lf 115462680338514) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084564) (lf 927831143905607708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883271) (lf 117658213859356) (lf 56630687883271) (lf 56630687883271)) (node (lf 16376463589) (lf 1044957718224109576) (lf 16376463589) (lf 16376463589)) (node (lf 17248952545) (lf 7453313342881852227592) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 114358336978952) (lf 155659)) (node (lf 1826971) (lf 13087801408) (lf 1826971) (lf 1826971)) (node (lf 128107132035271) (lf 9298059818845317169180) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 13960208396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432581) (lf 3522875) (lf 114359141957652) (lf 84122371432581)) (node (lf 11745419407) (lf 1080966176089964602) (lf 11745419407) (lf 11745419407)) (node (lf 132505178579145) (lf 13826097230) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171752) (lf 7248273444) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422740499) (lf 3211625) (lf 936857585284857894) (lf 3422740499)) (node (lf 101717107957911) (lf 7084252365015470014480) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950489) (lf 7896107289032050409536) (lf 16711950489) (lf 16711950489)) (node (lf 16577880247) (lf 1044957721445335096) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 927831143100301328) (lf 9003056044246666379320) (lf 10330428900450345598984)) (node (lf 16980123829) (lf 8043600154838469885976) (lf 16980123829) (lf 16980123829)) (node (lf 12987084341976450695200) (lf 8855446079352376918102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 1099005867393450088) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597579) (lf 3375385) (lf 801731996492808204) (lf 1597579)) (node (lf 6509830161) (lf 15033172003) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 13691633710) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835899593) (lf 105013292908564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033517067) (lf 3211591) (lf 111055640805412) (lf 5033517067)) (node (lf 32439284441139) (lf 1080973872671359048) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 131956025983066) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 1004413778718703654) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496403) (lf 3539313) (lf 7248314410) (lf 15944596496403)) (node (lf 66524279136309) (lf 7379508356586416799760) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 8855419045659984740416) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130805) (lf 122610311200836) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 878301993096364056) (lf 1099005860212703300) (lf 6107144219)) (node (lf 1564855) (lf 981896879154085912) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 14966980671) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 666607516205088776) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9933226117) (lf 3178789) (lf 115454224400396) (lf 9933226117)) (node (lf 417827) (lf 878304193596047406) (lf 417827) (lf 417827)) (node (lf 14765629642) (lf 105565330604086) (lf 14765629642) (lf 14765629642)) (node (lf 16846250187) (lf 1004423673115541524) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3162451) (lf 909828284765110308) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1135020366734786638) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007261) (lf 8265105211006091182126) (lf 2007261) (lf 2007261)) (node (lf 68727597867061) (lf 14965833770) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 3391869) (lf 1098976173398458418) (lf 99516339658901)) (node (lf 136902151184567) (lf 6641530511643681980440) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977997) (lf 8265105225299742343240) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615723) (lf 108864469827654) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 9003056058540317540434) (lf 1286173)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 860288693024784392) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 891787497708011528) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 891794094777729044) (lf 11208351879)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 13691781184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 12818350116) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3244381) (lf 1044943972181000228) (lf 9346855575561)) (node (lf 134702591025331) (lf 1117015865977405536) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761481) (lf 1135019268364009524) (lf 1761481) (lf 1761481)) (node (lf 16980549813) (lf 1004418177570586674) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282175639) (lf 131952334995523) (lf 936857586492817464) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 13691453464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353181) (lf 1135026966556016730) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 127558315802728) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 1008913529384468508) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 136349911810076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 105013292728332) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 828737105475076104) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 9003001974662858768392) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 13423370312) (lf 1564815) (lf 1564815)) (node (lf 15638077641) (lf 1117004868243882012) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 120952655151116) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 936857584076898324) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 927847087293972544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178579089) (lf 16644669560) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194345) (lf 134153237332004) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 3342697) (lf 909828284765110314) (lf 5570453523)) (node (lf 135802102669463) (lf 98965710602256) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278171) (lf 927853686309896256) (lf 51133398278171) (lf 51133398278171)) (node (lf 9150697582724241866934) (lf 108864469516356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 981891930814890000) (lf 990900775847247940) (lf 12416393367)) (node (lf 1482909) (lf 918839887300919320) (lf 1482909) (lf 1482909)) (node (lf 15101206689) (lf 9298240000213807661152) (lf 15101206689) (lf 15101206689)) (node (lf 1056863) (lf 74769206706184) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1089541) (lf 3490073) (lf 828760191729549324) (lf 1089541)) (node (lf 12953329821) (lf 16107044899) (lf 12953329821) (lf 12953329821)) (node (lf 129207314784459) (lf 138550143057966) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110461640) (lf 105013293121556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 15944059559947) (lf 3375433) (lf 134148203560996) (lf 15944059559947)) (node (lf 63225878437907) (lf 1135017070347386952) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512451469747699730) (lf 136354475212896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846332147) (lf 1044957720237375526) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 3309941) (lf 127557308317738) (lf 29139004497941)) (node (lf 35737953542169) (lf 8265006115321614434320) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 9298239982621621616704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 7248535620) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 112161126023192) (lf 1098992671576195142) (lf 6107389979)) (node (lf 1441222253865320504) (lf 7896134288639582126104) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876163) (lf 105012487356424) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 801715503818375176) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 990900775847247884) (lf 2617319431)) (node (lf 1315106070263537698) (lf 963877534318641198) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 43435743043599) (lf 117659958689846) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 105013293449236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3342675) (lf 1044936275599491108) (lf 5301985295)) (node (lf 64325255864371) (lf 1008923975214694486) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 918839889179967540) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 13959421994) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 3359103) (lf 114361155551282) (lf 10537312389)) (node (lf 136902151184537) (lf 7895909108658213191704) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353243) (lf 9150593976835685220424) (lf 16980353243) (lf 16980353243)) (node (lf 8255332411) (lf 122609506795594) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129505521685) (lf 13087506460) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459205866317692932) (lf 9298275989428408090648) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047258149) (lf 891817738707189768) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 6789203534629336137736) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 1098959680723779604) (lf 13356032135)) (node (lf 1035927981061849222) (lf 878307492667850806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 123158187999296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 122608834625572) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971768328) (lf 3375457) (lf 127557308317732) (lf 1224996691971768328)) (node (lf 12416622741) (lf 1135039058432458864) (lf 12416622741) (lf 12416622741)) (node (lf 16711950551) (lf 8265123228703135580212) (lf 16711950551) (lf 16711950551)) (node (lf 8121147495) (lf 105015306715186) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642887) (lf 878287698908119056) (lf 9002902921859335503928) (lf 14429642887)) (node (lf 138001260109979) (lf 123155503644696) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1117024662674407536) (lf 794719) (lf 794719)) (node (lf 70926889558109) (lf 1044957723190165586) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 516119) (lf 11678277678) (lf 516119) (lf 516119)) (node (lf 7896134315035445444742) (lf 7896017197248293535772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 6375637004) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 114358336651272) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 81368424022028) (lf 1335429)) (node (lf 2214830105) (lf 1671363) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249747592) (lf 8043744272225569259548) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860044900) (lf 7248535564) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900803498022609028) (lf 3547567) (lf 1044949472692207636) (lf 900803498022609028)) (node (lf 16174817455) (lf 1135012670153392192) (lf 16174817455) (lf 16174817455)) (node (lf 8855446076609906966728) (lf 131955220676686) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17248952529) (lf 122606686912550) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161191059) (lf 3309933) (lf 1044936275599491114) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 109960827043856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1080976073640771648) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 122609103093828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393365) (lf 1116999919636250640) (lf 115462680232004) (lf 12416393365)) (node (lf 1135012671697354908) (lf 8265006119719660945432) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 942181) (lf 12818571276) (lf 942181) (lf 942181)) (node (lf 974943) (lf 891787497707765768) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 891813885987192844) (lf 4630585349)) (node (lf 15100813465) (lf 16644333688) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 13691682868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1004411578487455764) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 3260747) (lf 114361155076132) (lf 1206973497100812292)) (node (lf 100617462112403) (lf 119860458971226) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 138555109113976) (lf 16309248211) (lf 16309248211)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 3424633) (lf 936849889508655154) (lf 10182728842672787832836)) (node (lf 11511056563710617616408) (lf 963882480107700240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725987057755) (lf 981896882375311432) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 134155384815684) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 963877532842246168) (lf 9003056051943247773766) (lf 12550643867)) (node (lf 17248559289) (lf 8043744270026546003992) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 105012487553032) (lf 1892547) (lf 1892547)) (node (lf 1827007) (lf 114358336389128) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 134154378182668) (lf 2617434119)) (node (lf 1368103) (lf 864790095440904244) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 138550679928886) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1639378441399517284) (lf 105014500835364) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13892722831) (lf 3490135) (lf 13959200804) (lf 13892722831)) (node (lf 31339638464533) (lf 1117010368419266646) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 9298023803242437673012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905641320629) (lf 134153237332010) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 3539327) (lf 891813885987291192) (lf 1237015)) (node (lf 1116994424628740248) (lf 9150287705672744402968) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305037) (lf 981897982155374670) (lf 15101305037) (lf 15101305037)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875817996) (lf 878301993364799516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 105563585773596) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 122609506254856) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 8560090965708674318344) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 936846588960456724) (lf 40133852209159)) (node (lf 10994736874783047434250) (lf 981891933365026870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858316945) (lf 13691846728) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 13960208420) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 3490145) (lf 1098999263142838308) (lf 14026940553)) (node (lf 1499191) (lf 83572547584016) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 1008918478931623990) (lf 1843401) (lf 1843401)) (node (lf 7986896951) (lf 101161445654584) (lf 7986896951) (lf 7986896951))) (node (node (lf 13745439023113) (lf 810737552788455440) (lf 1044949475108126776) (lf 13745439023113)) (node (lf 16980123835) (lf 7084333434206809341976) (lf 16980123835) (lf 16980123835)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227619420) (lf 1099000918718709842) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319067) (lf 12080144436) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 918839887569354780) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 105015306240012) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 1098953083654275080) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 9002902895471056437256) (lf 286725)) (node (lf 1269911) (lf 12885426211) (lf 1269911) (lf 1269911)) (node (lf 1477237857281687560) (lf 8043681221830785957916) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15503777959) (lf 6375899148) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277828) (lf 3391803) (lf 828743702544842772) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 864793393975787578) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573265) (lf 131954818023496) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 122610311200804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 3309923) (lf 828753595465138214) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 8264825971336519286800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2039961) (lf 8265069188806141919290) (lf 2039961) (lf 2039961)) (node (lf 16712130775) (lf 1004418177973239864) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 900799095143424016) (lf 990893080339775544) (lf 10330320810210796666888)) (node (lf 2072763) (lf 8043591147639215128600) (lf 2072763) (lf 2072763)) (node (lf 1585337444088922204) (lf 9298167932724164952142) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050869) (lf 127556167499880) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597575) (lf 3277077) (lf 120952453365772) (lf 1597575)) (node (lf 4362346521) (lf 14362894422) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 102266258800686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835915977) (lf 860278798225293332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033287691) (lf 3293509) (lf 114360349671460) (lf 5033287691)) (node (lf 16174817425) (lf 981894683016511560) (lf 16174817425) (lf 16174817425)) (node (lf 8855446076609772716176) (lf 131955757547606) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679219) (lf 105014501081126) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3457393) (lf 13959200810) (lf 14161436819)) (node (lf 1515577) (lf 131951059927056) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 8265105220901695832128) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 115455096930372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 13087473688) (lf 1044956066809086020) (lf 1269787)) (node (lf 516143) (lf 8265042148516679974936) (lf 516143) (lf 516143)) (node (lf 942187) (lf 12818571332) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 1098953083653816328) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 1098979471933243404) (lf 4630683653)) (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 120960239378634) (lf 136351522422836) (lf 120960239378634) (lf 120960239378634)) (node (lf 8255266891) (lf 945837291984273428) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973579) (lf 3457359) (lf 1098976173398310948) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 1008919579315667022) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728661) (lf 8265042160611307880494) (lf 1728661) (lf 1728661)) (node (lf 68727597867123) (lf 122607894986794) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657363) (lf 3187075) (lf 114361155223602) (lf 86321931657363)) (node (lf 101717107974297) (lf 9298122862643030704144) (lf 101717107974297) (lf 101717107974297)) (node (lf 1567305453124927516) (lf 8043708267617806041160) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854497302812360888) (lf 1004423676470984774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1116999920173121560) (lf 127557308350568) (lf 14698111115)) (node (lf 581699) (lf 8265123213309972791320) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 122604673646600) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 747672312182259720) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 801722100888141844) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 963877534721294388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967695) (lf 131953878499386) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 122607492284452) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3490139) (lf 134148203773988) (lf 13892968591)) (node (lf 11363716797751741415444) (lf 1135026965952036954) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430036119) (lf 981896881033134132) (lf 14430036119) (lf 14430036119)) (node (lf 136905641205941) (lf 891817741525762098) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659603) (lf 105564055560256) (lf 1044936275599589432) (lf 5838659603)) (node (lf 67623924949035) (lf 102264782405656) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1135024767532761174) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 122609641062482) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 927848736091652124) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 119857237147676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 105012488142856) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 936849886690082824) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 1098992667415445512) (lf 548875)) (node (lf 1237135) (lf 13422362659) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 963882480913006620) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 115461539381260) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 110510650499205) (lf 3350935) (lf 945837291111743508) (lf 110510650499205)) (node (lf 16040452263) (lf 1116999922454822970) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 14362968150) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657395039200723052) (lf 12818677796) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570224147) (lf 3228009) (lf 828760191729549354) (lf 5570224147)) (node (lf 135802102669491) (lf 918820095554453520) (lf 135802102669491) (lf 135802102669491)) (node (lf 1117015867253129368) (lf 8265042170506912530496) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16577781975) (lf 105015709368376) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 927848735286345744) (lf 1098979471933669432) (lf 10330428900450345582600)) (node (lf 1581213) (lf 8264961083723387158552) (lf 1581213) (lf 1581213)) (node (lf 1585337444088922144) (lf 9298167937122211463254) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 134153237332076) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335443) (lf 3408153) (lf 828753594659684364) (lf 1335443)) (node (lf 6510092321) (lf 15033720928) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 113261375242286) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 122605478952980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3260743) (lf 13958987812) (lf 13624270987)) (node (lf 63225610018867) (lf 1080973874818842696) (lf 63225610018867) (lf 63225610018867)) (node (lf 63227757748243) (lf 136354072559706) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332403) (lf 1004418176765280294) (lf 8255332403) (lf 8255332403))) (node (node (lf 29138736029715) (lf 3178869) (lf 114362497417258) (lf 29138736029715)) (node (lf 35737953558553) (lf 8043591143241168617488) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407790235) (lf 8855446067257749012544) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130793) (lf 127556167467076) (lf 16712130793) (lf 16712130793))) (node (node (lf 3959644179) (lf 878304192119652376) (lf 134148204101700) (lf 3959644179)) (node (lf 1564847) (lf 1008918476918358040) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 13960208479) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7305577260705321746440) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3195173) (lf 127550328700940) (lf 1105927)) (node (lf 1368227) (lf 900827139535339566) (lf 1368227) (lf 1368227)) (node (lf 14765654221) (lf 109963377180726) (lf 14765654221) (lf 14765654221)) (node (lf 137454927306954) (lf 1044940126843371540) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 5301723147) (lf 3227987) (lf 114361557778468) (lf 5301723147)) (node (lf 1482805) (lf 1135020368882270286) (lf 1482805) (lf 1482805)) (node (lf 1810581) (lf 9150593962542034059310) (lf 1810581) (lf 1810581)) (node (lf 68727329300533) (lf 108864469516330) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537345173) (lf 3416479) (lf 8117459203021131530290) (lf 10537345173)) (node (lf 136901614297241) (lf 7084252369413516525592) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 8265123239698251857992) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 108858899685446) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 10469269532) (lf 9003056064037875679324) (lf 15944730714125)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1004403881100640264) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 114358336438280) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 114359141695508) (lf 13355835527)) (node (lf 819750800901554310) (lf 1080962877555081268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8191291231262545068174) (lf 113262583201856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 6375899172) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3277149) (lf 108858899480612) (lf 18143082815497)) (node (lf 12148170901) (lf 1135030264486920288) (lf 12148170901) (lf 12148170901)) (node (lf 2040023) (lf 8265069185507607035956) (lf 2040023) (lf 2040023)) (node (lf 9298276040563618513076) (lf 990889780932476978) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 136352529055779) (lf 8117459206319666413624) (lf 12282159251)) (node (lf 12550824091) (lf 113259898847256) (lf 12550824091) (lf 12550824091)) (node (lf 139103053652125) (lf 1080987069562355808) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732084845) (lf 13959528543) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 1080953531236483100) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 138548935098396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 81370235961356) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1044909887589253128) (lf 1106053)) (node (lf 1826959) (lf 1671203) (lf 1826959) (lf 1826959)) (node (lf 14027399305) (lf 1135019266753396764) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 122610311200780) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900799099506311300) (lf 3473729) (lf 7748524305053594992660) (lf 900799099506311300)) (node (lf 1581231) (lf 981890282822516800) (lf 1581231) (lf 1581231)) (node (lf 132506252353737) (lf 16913105020) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 134148203995172) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 3178861) (lf 114361557778474) (lf 10134659219)) (node (lf 100617327796375) (lf 100065222246416) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 963882483328925760) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 122608834625604) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1008913528579162128) (lf 108858899480644) (lf 10805780629)) (node (lf 2072757) (lf 7600923333064909127704) (lf 2072757) (lf 2072757)) (node (lf 9445746397716005126304) (lf 9298276029010826690656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1007735) (lf 801715503818178568) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3522841) (lf 97861098684428) (lf 872488965)) (node (lf 15100813469) (lf 16107462768) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221707) (lf 100067638165556) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129425608) (lf 81370236354580) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944059559941) (lf 3424585) (lf 828760191729549348) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 113263389466702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 138553498501216) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662547) (lf 91266713378854) (lf 16443662547) (lf 16443662547))) (node (node (lf 29138736029701) (lf 3342709) (lf 1099005860212703274) (lf 29138736029701)) (node (lf 66524816023605) (lf 918844284810625040) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 9298276011418640646208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018101) (lf 14966161476) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590957988797898440714) (lf 112163273506840) (lf 8560280150977884684358) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 8043708241229526974488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 122604673400840) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 828737101985251336) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1044943972181000204) (lf 4764803079)) (node (lf 1315106069256880132) (lf 1008913530592428078) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028197556239) (lf 123157516910646) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314408036) (lf 81371108990996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3359063) (lf 101162317971492) (lf 9731956875)) (node (lf 29140480991253) (lf 1008923977362178134) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 8043645206227906461748) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250566708) (lf 120952655151146) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147990677) (lf 3383707) (lf 1098992670234017842) (lf 12147990677)) (node (lf 864792845495992472) (lf 8043483061248158040088) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832853149) (lf 9298167929425630068808) (lf 14832853149) (lf 14832853149)) (node (lf 8255266907) (lf 945866978798223434) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521677) (lf 878297595318222876) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 95667980976156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 801715505026449416) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 6789203541226405904404) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 900827140072210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858317001) (lf 131954281152576) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194287) (lf 111063492804644) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3408225) (lf 13959528484) (lf 9731956873)) (node (lf 16443187381) (lf 1135039060579942512) (lf 16443187381) (lf 16443187381)) (node (lf 15101255833) (lf 918836590779252790) (lf 15101255833) (lf 15101255833)) (node (lf 8121147479) (lf 122607492759602) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 10939924496) (lf 8560199078488010473528) (lf 14429905047)) (node (lf 1126004372998078618) (lf 131951596797976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778331) (lf 1135039061183922288) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 115461539594322) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 13087653934) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 7084369465202851627036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 14965571596) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 990866690986770440) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 97859890610188) (lf 1597573)) (node (lf 2214830097) (lf 13825761358) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 134153237331980) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1138699) (lf 3178821) (lf 1098992668220751892) (lf 1138699)) (node (lf 16174669969) (lf 112163609141320) (lf 16174669969) (lf 16174669969)) (node (lf 8265082710607389065360) (lf 136353267253326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153054011731804368) (lf 860285396503117862) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 3342701) (lf 101162317971498) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 13691387920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694811) (lf 1117004870659801152) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259515496) (lf 13959200831) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780617) (lf 1134996725959720976) (lf 120960238452804) (lf 10805780617)) (node (lf 1564735) (lf 8855301930079440338968) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 122605479125012) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 114358336192520) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 114361557778444) (lf 1409392645)) (node (lf 15100813457) (lf 16644595832) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 113261777895476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 909808494965243924) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094371930122) (lf 3293515) (lf 945853783786012708) (lf 1206980094371930122)) (node (lf 133602945179827) (lf 123158994116704) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605092909203) (lf 6715425586424339398702) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1099000915765919782) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931263069331474) (lf 3449251) (lf 8117396152626348228658) (lf 10182836931263069331474)) (node (lf 11511308769138242404404) (lf 1008918476381487120) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555816989) (lf 1008918480139583560) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 1004413780866187334) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 981891931351760920) (lf 1044949476316086346) (lf 14698127515)) (node (lf 1581217) (lf 8265105198911463276568) (lf 1581217) (lf 1581217)) (node (lf 1892515) (lf 122604673597448) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 990866690986508296) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 1044956066809085964) (lf 4764917767)) (node (lf 30239724199943) (lf 878307492533633076) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 105565599039546) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868452) (lf 122606686879780) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222795) (lf 3539287) (lf 115454224400420) (lf 11745222795)) (node (lf 64325255864357) (lf 1135024766928781398) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 918844287226544180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 134155384815658) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 107212852977692) (lf 909828284765208632) (lf 1677910035)) (node (lf 1116998273120780440) (lf 9297861658262689251352) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980386013) (lf 1008919579919646798) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 1044957722653294666) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 878304192388087836) (lf 10537361557) (lf 10537361557)) (node (lf 47834058006599) (lf 109961632350236) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1004418174752014344) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 9002812823478508863496) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 8560090972305744085012) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 1008913531129298998) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573321) (lf 113263120072776) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 14966980644) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 3514795) (lf 127550597431332) (lf 14027071633)) (node (lf 31339772796967) (lf 7084234350616960499728) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040033) (lf 8855446061760190873654) (lf 2040033) (lf 2040033)) (node (lf 7986798647) (lf 122607895085112) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 878300893047848976) (lf 114361558204472) (lf 18143619751945)) (node (lf 1532085) (lf 7084360455804573614104) (lf 1532085) (lf 1532085)) (node (lf 1827035) (lf 9298122896727891165262) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227553884) (lf 1044957723861254236) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319063) (lf 13087703092) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 8265006121918684200988) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 122607492284428) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 7453376393276635529224) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 8560199052099731406856) (lf 90119)) (node (lf 1269903) (lf 12886237248) (lf 1269903) (lf 1269903)) (node (lf 1477237857281671176) (lf 8265042150715703230492) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266164902) (lf 14965833740) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432583) (lf 3440955) (lf 9002839851673342902292) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 981891933633462330) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178595473) (lf 136352864600136) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084186217) (lf 127556167467044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422724115) (lf 3342691) (lf 936849888703348774) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 85771570872336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950537) (lf 8855446063959214129210) (lf 16711950537) (lf 16711950537)) (node (lf 16712130743) (lf 1004423675531460664) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 900827137522073616) (lf 9003002001051137835064) (lf 10330428900450345598996)) (node (lf 1581237) (lf 8264952076524132401176) (lf 1581237) (lf 1581237)) (node (lf 1585320401457348640) (lf 8265123247394833252438) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050845) (lf 127558314983528) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1204363) (lf 3293461) (lf 7248052236) (lf 1204363)) (node (lf 6509830169) (lf 14631067738) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 105564793733166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803301) (lf 747678908379611156) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885902347) (lf 3342661) (lf 97859890659364) (lf 2885902347)) (node (lf 131954281660560) (lf 1008916274136809507) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 122606687125542) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 120952453627946) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 136349106503696) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 8855401031261475225664) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 122609640030276) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946378259) (lf 878297595049787416) (lf 1098999263142838340) (lf 1946378259)) (node (lf 1581247) (lf 9150485864056349065240) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 122608834625599) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 666607514057605128) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 108856349327372) (lf 4630814725)) (node (lf 319523) (lf 878300895061114926) (lf 319523) (lf 319523)) (node (lf 13960323274) (lf 138550545711156) (lf 13960323274) (lf 13960323274)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973575) (lf 3490127) (lf 101159633616932) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 1080977171206242382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482323) (lf 1008918478394753070) (lf 16443482323) (lf 16443482323)) (node (lf 68727329415221) (lf 12818350122) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268876947) (lf 3219847) (lf 990889780730953778) (lf 10268876947)) (node (lf 136901614297269) (lf 9298167898639304491024) (lf 136901614297269) (lf 136901614297269)) (node (lf 1567320846489067548) (lf 8265069196502723313736) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056315) (lf 1044943978019749958) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1134990677302861848) (lf 1099005866386817128) (lf 14698373275)) (node (lf 614467) (lf 9150566928849641881624) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 860285394489851912) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 828737101985300488) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 828743699055018004) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 981883685752750132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 136351925076026) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 105015708942372) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 114362497417252) (lf 7600842263877932630150)) (node (lf 12416622771) (lf 1080987066810892384) (lf 12416622771) (lf 12416622771)) (node (lf 9076798001593970114710) (lf 1008918478797406260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 1004411580500721714) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659591) (lf 13691805731) (lf 101162318069816) (lf 5838659591)) (node (lf 11585104751532957909034) (lf 105563317338136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980353229) (lf 1008926176989413466) (lf 16980353229) (lf 16980353229)) (node (lf 16846119099) (lf 120960238477404) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 963877533110681628) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 123155772080156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 122604674187272) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 8117396129536604045320) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 8560235080896750436360) (lf 286739)) (node (lf 1564823) (lf 13423108168) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 981896879422521372) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755017) (lf 115455096930316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110511187435657) (lf 3375425) (lf 1044916484390289428) (lf 110511187435657)) (node (lf 16040452239) (lf 112163071459363) (lf 16040452239) (lf 16040452239)) (node (lf 132506252353741) (lf 15034056800) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657395039200723048) (lf 7248535588) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 3260777) (lf 114361155076138) (lf 3422773267)) (node (lf 101717107859607) (lf 8264843985735028801552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 9150485886046581620800) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 122607895412792) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 963877532305375248) (lf 114362497417284) (lf 10268893333)) (node (lf 2072769) (lf 9297978751853001097240) (lf 2072769) (lf 2072769)) (node (lf 15101305041) (lf 9298239994716249522262) (lf 15101305041) (lf 15101305041)) (node (lf 1056887) (lf 134155384815724) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3424537) (lf 945847186716147724) (lf 1597587)) (node (lf 10805813401) (lf 15033172035) (lf 10805813401) (lf 10805813401)) (node (lf 129206509478091) (lf 123156980039726) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063176) (lf 1004400583371014164) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3293511) (lf 120952453414948) (lf 13624369291)) (node (lf 63225878454323) (lf 1117002666804314147) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470512453668972421186) (lf 138553095848026) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 1004423674323501094) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 3195253) (lf 1044943972181000234) (lf 29139004465171)) (node (lf 66524816023607) (lf 7379535378184181071888) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 9150593972437638709312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 127558314950724) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959644171) (lf 878307490654584856) (lf 1044949476047650886) (lf 3959644171)) (node (lf 1581121) (lf 1117004867975446552) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 122609640030271) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 8559955857719852957704) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7248314380) (lf 1006706695)) (node (lf 1466531) (lf 112163273687086) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 13691699254) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1044916484390510612) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 3277139) (lf 945857082320945188) (lf 3154239495)) (node (lf 31339638579237) (lf 981902372551442499) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007189) (lf 6863008549512073887796) (lf 2007189) (lf 2007189)) (node (lf 13724936103172250681444) (lf 122608834625578) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876933) (lf 3506557) (lf 8560181060790966075442) (lf 10268876933)) (node (lf 136902151184565) (lf 7379400274593406222360) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709890977949) (lf 9150566955237920948296) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 122608834936902) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 10940022812) (lf 1099005860212736104) (lf 51129237069845)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 105012487815176) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 1044909887320309768) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 1044916484390027284) (lf 11208417415)) (node (lf 1035927981531652258) (lf 1080971125033140276) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092566125297806) (lf 117660629778496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 14965833764) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784716) (lf 3342685) (lf 1098987168514752548) (lf 1224996691971784716)) (node (lf 16443154611) (lf 1117024659922944112) (lf 16443154611) (lf 16443154611)) (node (lf 1761433) (lf 8043744285419708792884) (lf 1761433) (lf 1761433)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 878285499884830736) (lf 8560181064089500958776) (lf 14429642899)) (node (lf 16845856947) (lf 117657945423896) (lf 16845856947) (lf 16845856947)) (node (lf 9298167940976811278492) (lf 1117015866581385312) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727732019293) (lf 134155385569396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 516123) (lf 1116999920441557020) (lf 516123) (lf 516123)) (node (lf 127007486189767) (lf 7084360458003596869660) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798663) (lf 122605478772748) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 891787497708224520) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 9003056017858387312648) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1671331) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128107132035209) (lf 7896134290838605381660) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 127556167467020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900803497552822404) (lf 3506497) (lf 8560181044298291658772) (lf 900803497552822404)) (node (lf 1433745) (lf 1080969474624847936) (lf 1433745) (lf 1433745)) (node (lf 123709085524113) (lf 119860592590926) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952553) (lf 134155384815652) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 3244397) (lf 945857082320945194) (lf 10403094675)) (node (lf 135801968418983) (lf 102264245534736) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 981896881838440512) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440393833) (lf 111055641018431) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715094446217) (lf 1080953530431176720) (lf 1098987168514752580) (lf 101715094446217)) (node (lf 16980025501) (lf 7896071238244798824472) (lf 16980025501) (lf 16980025501)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 828737101985054728) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1098976173398310924) (lf 1409359877)) (node (lf 10805780625) (lf 16107044931) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478226456770) (lf 105565196386356) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621465800) (lf 122605479165972) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9887580933094851559428) (lf 3162443) (lf 97861098684452) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 117661435084835) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 136355548954736) (lf 14698602707) (lf 14698602707)) (node (lf 16443662515) (lf 105014501408806) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465157) (lf 3252619) (lf 828760192534904882) (lf 29139004465157)) (node (lf 66524279119897) (lf 7896107262643771342864) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 927853686846767176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 134153237332036) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 927848735823216664) (lf 9003002008747719229510) (lf 10537361555)) (node (lf 1441222253865320480) (lf 8265069170114444247064) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 666607518017028104) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 74771354386440) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 108858899480588) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 1116999921649516590) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322848423038629232654) (lf 131953610063926) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1639371844329750628) (lf 122605479493652) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731956871) (lf 3424599) (lf 1098979471933243428) (lf 9731956871)) (node (lf 64324987412517) (lf 1080981569252753494) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 8265006135112823734324) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 127556167467050) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925125) (lf 3441023) (lf 9003056040948131495986) (lf 12147925125)) (node (lf 1116998273120780468) (lf 8264843990133075312664) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103053766861) (lf 9298276015816687157320) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255135803) (lf 1004418179181199434) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 810737553593761820) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940559313576148996) (lf 98966515908636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 7305712368694143107080) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3424565) (lf 801722102096216084) (lf 1122313)) (node (lf 32438747488267) (lf 112163273752630) (lf 32438747488267) (lf 32438747488267)) (node (lf 123709085573325) (lf 136352327729216) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 111057050353700) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940559) (lf 3440993) (lf 134154378182692) (lf 14026940559)) (node (lf 16443154581) (lf 1135043458626453624) (lf 16443154581) (lf 16443154581)) (node (lf 16711868617) (lf 7379562420672666271798) (lf 16711868617) (lf 16711868617)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 13087408144) (lf 945870283305795640) (lf 7896026202252887867526)) (node (lf 12953542837) (lf 136349643374616) (lf 12953542837) (lf 12953542837)) (node (lf 778327) (lf 1135043459230433400) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 115455969452114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778255) (lf 12080021539) (lf 778255) (lf 778255)) (node (lf 8486466154191170060422) (lf 7084387479601361141788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 105014500835340) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1044909887320522760) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 101158828146700) (lf 1138823)) (node (lf 4362346525) (lf 13826023502) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 9298122869240100470812) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004680) (lf 134155384815628) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885787659) (lf 3195205) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 1581201) (lf 112163609403464) (lf 1581201) (lf 1581201)) (node (lf 8855378520966094717072) (lf 138552290541646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1990771) (lf 1004400584578973734) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 3285391) (lf 1098979471933243434) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 113259361976336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072629275) (lf 1135019269169315904) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955258445950943288) (lf 13959422020) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458905) (lf 1135014318145765392) (lf 127557308317764) (lf 12416458905)) (node (lf 532543) (lf 9298023787849274884120) (lf 532543) (lf 532543)) (node (lf 942183) (lf 14965792804) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 990866690986311688) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 990893079265738764) (lf 2483134469)) (node (lf 15101075617) (lf 16912449571) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 117659824472116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 1004413777510744084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094170578948) (lf 3359055) (lf 990889780730806308) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 131955087138928) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 918839888777314350) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 105015306240042) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836929063844724740) (lf 3473785) (lf 8560118010396182773810) (lf 10182836929063844724740)) (node (lf 11511308765289750364184) (lf 1117004867438575632) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718605853) (lf 1080976074177642568) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 122609506762822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1008913529116033048) (lf 9003056054142271029322) (lf 12550627475)) (node (lf 2105537) (lf 8855401009271242670104) (lf 2105537) (lf 2105537)) (node (lf 1990891) (lf 860278797419986952) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 1044909887320260616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 127550597431308) (lf 4765048839)) (node (lf 56628003266567) (lf 900827139937992756) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 109963645616186) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 12818137124) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3359067) (lf 120952453627940) (lf 13892706443)) (node (lf 64325255864341) (lf 1008926169741606979) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248573974) (lf 7896107282434980642868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028069) (lf 1004403883919212594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 1335363) (lf 114361557876792) (lf 1677910023)) (node (lf 1116998273120764056) (lf 95667712540696) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15101304989) (lf 1008923977966157910) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 111057922941002) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345243) (lf 900827138327379996) (lf 14832345243) (lf 14832345243)) (node (lf 56630687948871) (lf 13691486236) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 1004423672310235144) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 828737102790721544) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852274697) (lf 3227961) (lf 828743699860488212) (lf 40133852274697)) (node (lf 1433647) (lf 1080971125167358006) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 117661166649416) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 115461539381284) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233928) (lf 3539297) (lf 1099005860212703268) (lf 936836693155233928)) (node (lf 30239992635415) (lf 7379382255796850196496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843353) (lf 918839889582620730) (lf 1843353) (lf 1843353)) (node (lf 7986667575) (lf 1004411580903374904) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188949) (lf 878301992559493136) (lf 1098992670636671032) (lf 31338296188949)) (node (lf 12550840477) (lf 7379508360984463310872) (lf 12550840477) (lf 12550840477)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 14020102025498824900700) (lf 120953527591004) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1319055) (lf 12215148598) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 8855301932278463594524) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 105015708942348) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 936857583271591944) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487a917c5d9245d4876127921ca4a30e849285247878a491a25dc57d09750a4e1d6829288e71604239452f8afa14ba21fc3cd087d10e61e68438886f0f3421b446d8b0211b2235c58108d511c62c08470863b0eac18e432187560c82191c3ab06450dd61d4837484e70934139426f849a09ba13ac24d04e90b0e12782c2858f093c16344bf879e12fa136c24d04d90fde1e583f689cf15fc273431b87560c6a18fc3ab063d0b2e12782ca858b093c16242c9849e0b221fcc3cb07f10fd61e583f487e30f2c1f843f387960fca21dc3cd087510f61e6843c8a6f15f429b45338afa14ca298c57d0a6114d62be8534a3b70f348ed45958af61652070c3cb01c14b661a692d8a4470eac911465d849a197297bc0492552056293ac107056a49d40a052f5830e4bce47b882f927a20ba420c84103f14bc602283d6a5df4a041eb52ed82124ada975c5e10c624ba62dc86ec90df21bc4a2892d0da14b9e43e88db91fa236a43dc93d10f54b9697086d0a5c71b441eb92e1914a24ca96fc107256d4b7630185fb0e890a463de8291042d0386039860507f1037607080dd00610f5e1e183d6a5b716ec0128270a5b30eac383816b063d4b5e2b987d30b114b566348b69065a3132969c1a903b14b460e280d5042d4b3e11088ff03b220f644d883ca59b08b495a52cb846e068a2c6c5730b194b262fd8634a58f19c433785c8a58b0eac0b5831aa58723dc49dc93d12754b069608b67065e2d8a960c3390662312a95fc5fb0c614af6033804901214aee937889ca5731e843d4878aa56f0f0c022813f25020f5a957d2af16ed4ad62b987d30b12494c1db52b383f608140d152b18c7e027c2d5827b120e21964468864a55f31dc1968c58a55b080c10881a2a55700740128090a553008404852a780ce09ca952c6030bfe1ef215ac24b05694a8e11781a2a49b1f5c92652a18bd6015430f8083253f2444405c8f110154a760248199012d480e12685fb04dd219e347920310cd1ffe06482888be317c435483010b5609943ff8906a5371f04365877aa5334a3c94a52978ba2187a33cc67d0cf2172294ac249013e09f2949c4030ba20f5a948c43d087e117c226528fa3fe203a946c7c30ef54a2e02083d8a5130924055827c87b3175c1ec47ed8bae18fc1e18249013e01043f648a591e22292943c10900860b8490c9211027d209e4788826a50b1a5c34987bca5070f0c0eb921f24924a064538829911a20a293fc5b70b721da28f1c60523c549f633283a501920a1a93dc7c7076949e62b987cf0b1549de2ec863f0492027c917827b23fe212a93ad26f104149ce92d87d50f791cfe1e585810afe0fe2397c72f0e7e1ef2938c0ab04f549be4a2886ea4db08dc935c0db01fd46b693585dd0bb246b2935d0e30baa43928e4d26b2342176c8e4526b8baa175c8d15269824a12fa182c3a30609499e402889ea3a30e7c8e843d580760f52887c2490496443a932c88f24c7255443352618402084c07f525f91ea49764a68838a4b71d6c3ac85c8a4b319243404271849a09c28f1c24d23c5495e0d585228ec31994347446f8b02039423744bb8ec212ec29952558ae608b48e8858b24a7225c47dc8fd11f549463ab81b306d1493e1d48765249b19bc3de524b8afa0ea43b387bca46716ac919865aa4930b64083814084af174c12b52478be6017c1f55245a3ae02044a3c84d100b251c402524382f2020a920c89d07ad48fe3eb878aa47b217c427523b830e48e646a8955105548de3ba865aa46b22a444e43d187860f42919c915128a2402918c7750da5094e1228252a45f091401f8258a45b18f432b522b87860f62914c63f0cad489e1ea92258cb6245e450885f926e245a3fbc7f712621b4a3f6c27d10be1fb444e83d8a4471c440ba831e916f22dc4a2889ca443075c05f4255808209242ef8254a43f176c02283d8a43b1afc3b382c8a43704240a052198bba0b8412c5217844207e42c4883f12aa23ca90ac3c90d46042425a5213828248464288825923e2092399c0bf116e251440747298e521ccc3de520f82c61bd40c58725241b20cc47e8940a417106404c52098746058437b83070e4a21e44aa893881371d7429940998136005404c492f882618bc3fdc72d0e7a1ef232ec5fb061e01bc13946598cba166432c47f18c7a196a08bc5cf100a202c3f887fb125e2444368859f0c3d045608b8115042d11be33f846ea40f160433f8472a3bb093c17891dca40b05ac1a281a290bb160423747ff8ffe2172457c8f1115d47d68fa885ea40725544905201928a22da454c7ed115147fe4a2885ea3fb0ee41af51fb8c7e47ea002c005000218fc13d48cf8fee233a485c5eb07d122ae3f8890a90e71fdc43948718fe222aa42cc859128e21c28fdc9150cb547e645e8862a3ef22dc8fac945122947ce3e1868ea3e3251c42c48bd8ff622f28f7c859128e21828f6c7c90e41215e4a28856a3d723e440dc927103547a60b781730061479e0b8816d0061479606480f0a3c701cc13951e1910625544a443b7873e0eda8efd1df066a0c9c62c51df98ee0cac62551dd82321adc16351db837206f421e51d98b9e1c6c36751d7848a0952160c24d0b720b0413a51d586660cd44e243d387860f4a7c8d1d31f2200d401c90189f23474c7d3803f1f21474e01b803d00863e4a8e8c22d0769) (ReplayFast.packedGroup 6 0x205445353f584fa014c9f9c7f910c54fc630f93ef9156227a9f6c53b25f54fae034929ca7d301249508030a7cf4a8404853e5a60616229f1c82f11260ed29f0c23f0fce4d029b4c7d926d14f7e2b08594a74b238447a4563846a158c9d253dd876e076c41d8896a7b7032c07753d98ace11329ebc683054d4f569c583d68acb1f642b253d3883a11ba439c8d511e616323fac15f02ba0ad443987f4a7a306dc0dc8030a79f05840c553cd862a0b1a41cc81b1071230647088c0a7974e3c07853c98b1a4bcc0c6534da69a0ed29e3c65b278b205448e53c389fe02629e0c7090f794efe3368458a77b1aec3de53bb8cda0a1a9dcc61f276f22ac42653b5a3b611ca9d9c8bd107d4ec602080bea75f1fac4258258a75b06a40ed53ab8f620a4a9d4c7c50b114e9e0d4874f06d54e963f18594a7471f1c9d0c3b70efa4e7e4828890a73b231c480539b91ae137a9ccc07f01e14d560de9354a63f4c7c346534588ea4d129cbc22b00fe4e562c692f303154e4e0a981e2a7231f642b09350a71f20bc40c538d84b24e2e42a88a681e701fc0795389a4c6205a9c3c20d03454e161da931d03154e0e8f38320a7030c940d1537f81a6116a9b8c21f26e114de3b38536a6fb0f7437f816909bd1bf63a781a9074215043e282210ae623cc47a888324ba24141b5836903b2076c3be877b244e027c31f86a5020e195c48a91ff24de211413d82b50dfa19ac423537b82d60c7a999c66326654de6065845b08021a3a9bbc3b7267603ba9bac82f030d20f641e8950a6e71b743c553718a824ad29b7c1b30a454db60b58320a6d7019c13853698aba16529b3c5fb04e14d960d08098a6c7058c0c553618f8e0eda2b2c2350aca16529afc2350ac61652416c82d03094d763318458a6b718141fb5359840e03fa9abc1ab0a7e1d342915355885a14d29a9d22f247a196a9a8c23d092216529a7c3b7269b225c9a5c8fb0b194d260f8818aa68f10c40585345885a11ba9a1c9290d1d4d062ad85948d2310b40e387670a691a2e34887910d154cfe10f933d8fa20eda99dc81d112d4ce63e983b6a66f11d422653358dd21e2a999c0cb08b14cc63e7932f81964c8699080f0a65b206c078532b8bc218d2994c9070d1d4c9e33183dd08b54c9644c892a905b49744165323845e05340f140f381e64c8640d88f90b194c7e98b858ca63b20cc44b440587ba101298dd2a101294c662c4931791f624a2943c761250e03c298ac8bf102d4c4e14f8098a62303ec04c530f8cda0a22986c5fb254d4c2e07892870d1d4c2646788a2a60f1d3429053058b121df4981c90511e94c0693c92ffa3d603c2968c12903c54ac61da889711f61622957c86510854a860318065042d4a4e3fc883ea52307e44805287903e24aa941c67308e149ee00f8090a4e3176c97152578a060d7a92ac6730d3949363a6890aa493032c07852458f8a49062a08588a46f222c47f5231824a1b0416452278ef617543be52198bb64902148c3ad0521485e12492b0a4130f3494851e58ae6485a4adc3c3244d17c612385f092b310049504957807249124aac5d52461254e2ea9236929b0e7c92a494b866248224a2c57d25a124f601d92928eb71d6c92647ff874a1ffa49bd2c1255d24c61cf927a924f091494343d987860f621eac3c307a924960229282923f191c938490b8aea495a47ec3c5121523c6021921884af091412b48e5808a4922128c24504a10a1e1d2828684fb092413e427b849209ea44dc22923c90f961e283e487d70f141f5430787460c1a132c24704c90986123826084c7091c1314267848e099a144c3a5051110a61e3842886cf0e841b34259848a096215bc24b056d0ed61cf83b487670e7c1d943b1873e0ec2259c3c909650f9e1e283e687d30f141f443ed878a0fb2257c3c9095d12c61e484b08a4715d429144598af2116241bc89b106d226644d88989117226c445486d913621b241ac89b1069207e44d881e83f323f40fc483b91fa20ea463c8fd118d223647e88e4903b23f440e483391fa20ca009c88d002521564468854902b223440a480d911a20323fcc8f10ff1204e478881291a323c44684907924e2492462c927118921de49e887691af24f446b48b5927a22d2482c94d129523864a688e0910b2534442484792aa211a3fec9550ff9237e4aa88de91ab255446a48bf92aa22fa441c955110521e64aa88789207247c49848ed923e23b2440c91f110106d649b81b491d724dc4754811926e2042422c94510891fae4a287ea91972514465479d92b61e72480c9590f3921264ab879c908f254c3ce45ab920616aa422c9010b55210e48385aa907f24142d541f9908e07e241cc84503f120de42481f89003210c0fc47fd907e07e20dac83703690186400806080271ff400947f98ff2004a3fac7f500251fce3f980128fdf1fbc00947eb8fd6004a2c5c2210ae6162c47a894d107206a40ec894b0e9e1dec479895511060b641b452fd88ba11321b4c3a106d10dae1d0836a8a4315d429044d98aee136226ec57709b9136e2bb84da89bf15dc26f44578af2115a22dc57908b5109e1e3842688570f1c2154425878e109225ac3c9096916262b985888b0b15cc2c245878ae6161a97dc22d25ad026e2be809aa54f09349535279845649e297cc7d323a14a263239288a4d31b04934521f8786)) (q (ReplayFast.packedGroup 6 0x3b5aa72c44f07d1375e04f80ba9b433684a728dd729d3526c6e74dd79bae539ea4d8de49baf539c02394c92936375c6e988a907fa22741eb4871a9ce0f0ca74824b0b5621c46ebd4c907560eb4136826f2936013400f85b71ba6375c21d83fd089e23f2a73c047078653a4125863d29ce0ab442194eb90aa475aa74d4c907560eb42f285eb04ea019c6e954e7808e532412c8853114a0f5c1fe8cf5a936374a156c3a907560abc1568cf4a9cb3684a4d8dba856318fc1e1824b07520eac05583d7113a21143f582b3056233d26d0d4c91b423c4c73894db8806524a6d0d4db1cd63a3401d8da10bd6100402a83c504960e7472f863f29ca244441f861d0c3e1abc35686a90f921a1448088db07ae227445388a9101a0faca328082a9cb00ec20088a507ad538e20094e190a622941ea54db88020f141ce803929be369479894db1d8d537e01c94dd878a523c49e54db8bd60154125863f23ae212c429884d1152211440588ab11fa0fac35786ad0d52020c30e861f0cc651943e494d991b62402a00d4010c3d535e31f8844a9ab52944ac54d38c8e10a29a5d45d269621f2a68c1090d4612ca9dcc5d32772095aa67c57901a607e2a66c083100a21348eb54bb820e0b54a5d54cb8ff2214aa64c3ab075a18140398274a94b0eac1d69202a71b010c16d818129754d4e3b586d29d77176412c923d0fe13ade9c6922a87cb17ac1f24ea580d20fda74ec0ab0c8e10aa72dc8a5245537de0cd835c92b3396ca528e5b12b20b346fb804304b2214c4528df71cb6010c9158ea49d330ea41d58e25824a1b041654df79bee38944ac8eb72992396c17b8ebb0bba0bb474e82cd245e4d4c427877510be195c74c922f10a6204c42591ff007e49dc94a809f29820d8c33280bb043a1ffc0ec883b10d54d4ea648e5b12b20b349a954c98c7e3a62a63c251298b52f405d486d90da1e72a61c6b70589530604f80bea97f18fc94a54bd9022213a973d2e728cd52ee09f921104ad52e638a8358a96f10042f5805507d552d602194a3a94604faa59c3fd0bd64a5aa58c04728c552b62fc83f6a93b1abc08984b297132e1c5c2853b1711333e48186d0997b240c42849599cb652741d58959075a32f41d48ccf1cb652b46fb8eb71d3200fc917827904ee214c4278813295f217c1d483a70cb602fc3b581cb0735527ea4f8356a95b396ca52c5df1d49528e412885104b14f5e2ee86a51d631b44750c93510aa09626dfc0e927ad25661d583a71d420d540bc83251cb6529438a94a303361d0c0d084f91c4a3ac46df80430ba6256461f86ff02d2519ca55d2e709bd3a86a5183a71d4252a428294a4a9532d841968c36a94f14141aa54a5a9460eac1d38c4506ae3a84a50c32f186d527e3d383ab0f6a0e9ca508744a93b527474e83ab074e0b3c16b8ea1293e3aeaa51d49d1d3a0ea41d583a71cb60b3c16a82d71d42389475d835506ae0534370839aa943066c1aa549f8e760d5aa4ec3a907560b14a1086b71c4a3aec1708e5aa9370eac1d6949980ce09b2a4bc6650d194a0e2439282a92b0e843a78846a6ef1f441149376a927011ca48c3d1291f4e2c8eb44bd8b720fd425e84e6a77b1afc9de548d8e9e1df2a45d08122fe0b84866548980860942a43c7e3047a12642ca54858dea1c729dfc0d3277d50be29d874d283b1f14110941d2489231611580cb285e16323c8c0cb11b2235446288f308b61e44a3454838072177416e89478106251c12c548180a600ec041926707a551fe0b187cb28fb089ca3dc187105e23dc2c65479838e1d9c299541f8f8a507a0dbc1b9036e51de045808700614f7e11d87d927bd4cee99d83b4a8eb06a4a39c74f06d11f9e11f87e6a8e31c3c191546f8f8a14ec2c4546d8fa651a2a35c22b27b551a6115858ca8cf1bfc0b48306a8cb058c37a84dca8c7177c1eb477fa6061dfaa30c53b1ad1517e8f3803105760c7aa28c33128a1517619881610dee0c1aa2dc617196150fe0d4874f287d51660ba84e6a8af14ec5ae53058e9a4c12a2ac2270315514e37a8720a8a30584a25411f8246047c10b544f976215045a8544d882e18daa25c7cb272b089c9ca5449844a1f1c19983b4a79f01fc9e753cd97a614ec5e342c185824f32a13c5692726509c01854478cfe03942385445a5c21b3a9a3c0df268d504e0b49412a8870daca20c88511214fc69f883d6a67308b499c543f91060daa9b7c75726dd18e621684428c6f18dc2d68638a87b032c10e9245287747ac077414f82d21bfc0fc887d0609051e0a3814f00614c861159320a7970874099807f27960632a1cc05304c950de03f818aa86b04cc10d81d8a867088492254319ade1504609521d859248743608532a85f1164a16c8c511f150ae2b49426a8530c6c38582c8a84f06dc0a481e2a84b0aac928542385560da2a10c1190585507e2c4941da6061deaa0dc4bf09a14c163e29304a8330f3c1e68530a82f15a41029322a82b07c407854138dfe0c12a08c02102b150262169408a7374e6c461537582c64dd4461540f906e2322a06c1c1042d1f9e3f38594a8174c5407854098f3e1e8c29a820710b91a462a886908b1715042c55403a806148aa03c3a111061ff41b4815b280b0aa418f5403911a2222a00c8ab0b554ece22d84590bd64ecc21553ff835a0da29fec04127f70f5c9fcc0bb27ef) (q (ReplayFast.packedGroup 6 0x494444280609f4f3ea416b82d91f4d3ea67d482e11f655476909922e90eb234443a551b8f621a72a8cc4b300120faaa8bc75d0a5d54562e991d6aa2716e41395511a76e475aa87c58f0935543605080ba8327067c0c98216aa170284a8355098bd6100402a83e8aa0f18f42145505861209caa81c5ed287154062f584010c3d53fe46994fd905204faa2cc71128b153e600f843aa9ef00fc01c8f98a9eb177c02382589bd737c470182551bf637aca77c2d51daf177c75bc0471d6d396ea71872090b3396c429459b8bba1a9412c82b524de212a130ced7109609642cd8597056a21641304ed790ae49bc76b54eda6c21ff444753dd843e4f72a74c1130d5e12d2a73d4cf1201538e44c8942a9ab240c48c54c9844a0ed2a4fc7cd0e42250c44c83b4a41f1f341da4057848e028c02b8012a3bb144425a4e7f898a39fa789c4191dcb066404c4ed784c2167c15a425584aa37c275fc7eb104139c60c08e709d33215c1314e7188064ada433c3a90756219a12ac2a904aa177c2ee94ef05de3cda6cdc5b90b6218d267ad22b122e195a433c6b705de0b1212ac2ad1bd6219c7018255008e0b6c12c885310a2240c4138e9907560e9c70b8e0d021204fc0bc8cf51c3a1a8c96086d099eb05e41d583a70e6e24da433ce03055a095443349598e860d72433cdeb021e011c74c82471b3638346ff89591c3a0b8443388f092b30ea41d586b705d60b12433c6a302120f240878247073a212c42988511196209c48184b3096a486c09f86d10da61bd40b1874d0a7e06ac10d87c10e4a483c4a08053111a07e43f580a50a450ab61d483ab05da508212ac3a90756380c023825523ba527ca10869f059a0ba412b8851120638746ff82758e361b4212acdeb1c06011c12a825710a6229490f804704ae214c452882707863a641d483ab1c1a387408486b7127a0f5c09f82cb1b660fec0bc80190042024c07d8e0a84ab0ea41d582cd05c20b1435b8e1c821f256415688670ba633d401c8255021e09d4166825710a6229476b8e02821f09540878dfa84ab33d408782ad10ce174c4ac94c91ce23b947708ebf29c60952738c2ad19ea00e403b88670ba609144ac94c91d3209d416682571096214c45488a51dae3c4c73894fd29be3cc47918ec7078a17ac1f587f90c7e12b442247f190be1fc24a9c63f12a552be288842aa937075ca60425390aa094a7c2c2531ba748f432b4dcf880236fa3f8c42b017e14fc3f84dc3875a0e9c153410fa9aa0ab443385d3048a2564a64839d19ea01dc8eb884b10a62134454880b114a22ac76b8da51e26380c73894fd078a17ac6df94df07d6020430f822302c61fac075810f022620dc46e946499eb535415688670ba62564a648cf504b2539c166949b1f0a373c6e983d71b86229c450863f013e2054a574cf5a9aa0ab443385d312b2532442988a519ea53a44ac4cf599ea0f5aa73d4e712b153564ac949b055a00e401f8db29f0b526c6d9486792b2526ca6a88671f093d1e05084289daf0ab401c8f4707ad219ea6a8e171dae53541568de100721764a7691d7013e212c429884f23fe204c42f827b0176195c32d86650f86219c3ff42ad92b2526c1568dbb006a37c2a79c5eb0c39539605f93c50fe139c66e780551e250ab61d68959075609bc1368e5f055a0134a6a8e87299239c4a4d8dbb080237c404f94f31cc6092c1e285e51d1a173431f94ff29ca1a0c245865729f253d2a72c24b075a0e9c15394e5091a203ca7b94f4a9ff1ee43d383ad074e498434e82a6a9fb373c2008f12a9f7218c40994c0a9f32454a7bc7eb05662112a7ac3a918bd53961d683a7054e03a46eb8df09e8f53544ac94c908060ffc7a354e1821204fa156c959294a0ab2a6fc09f1d8d537601d83d724ce0202456c7f711594a2632392af2511536e01d88a7113e2034455808306624a5a6e9c3fd0806374a156c2ad1e5b3cb42e985d11cd53cb679685df1d0d0ab61568958a953044c3f5549f87520eac08c82caa7ab058ca29920da41a061a7a5c7a70f6a3b3637387449b8f52a461a4dbf80aa020a158c5bf0dd90ab615682b1059a09d46df8dc71d0e0b5c7774dc7859a09d436183ab074e371c73182d305b2399ca4f8e209b8f0b3413a94c907560eb416b8dc71dc936fe73582d71dc10ac6a6483ad074e0ac47898f2d1cd617aca4d8dcf00aa100401c825910a6213440588ab010236fc30e4871a76e186a158c2ad2992537435294e1056239c4a6d94c91e9621c431f8ecc856353841588e8d29be539a73ac8ab29650ac6a7083fd0bd61a9412583c307560eb49ea949b1b76015401d826d04de007c2db8e5f0c7e0ac441f8e75115e539421d54e1a9923d1c7438f85293637841ff8e1729c248baa6ed4dd29e63bbaa6ed4dd29e70ea41d583ad29ea09b29eac04707fa36869ea8258855b0ea41d583ad055a3684a6e94f329eb008416585b904dd53ce1d583ad04d953c602a818101055376a6483ab075a3b847728e631b8f09b4023806729ba371a13ac3a907560eb416282c30b72008413a54ef87520eac79b94c31dc133d61fe840319e936861d483ab1e5a3a1c7c48f851dde0f0c02386b7058a0b3412c8853114a4a2c70b42ada9920eac1d6824b1b423cb47a38e871f0a0f0ca4d8de107fe385c1ea889d114e215491782ad04de179442294ed8c7e) (ReplayFast.packedGroup 6 0x332479749c783ae271c7be4b4b8af615f43b5856f138f11047b5481180ea15ec4088539138e1dac26684c109962d447288f2f1ee63e2c08480450d46487c44e88a7119620a425a813f0e9a0b3416f82d91e162e5c48588e311ce237c7c38e1910f62264479877103a2504c4988589171a2e6c1a58b4a972f20445a884c11ee6132c7c586a3099a39440848f2f243e227446584b50356271c3a69201008a0f0c03a8db10afe15c42c08f6b1c323e1c0e880a10ee2542c5c48f4901c2102475983f3048e01343f54b8989ae1354229845125212d4626684c1099639447978f731f16011490f81091a41271e4e3857b175a20445d8856b16a208842be8bab03563e1c29c87891f1613342c38e511e5e23cc47a804517120f64441925d05b222740ed925123fe52fc76c49c79022132c4e34b5d819a03443f549c78af620442b38bcf0ad22d74110857d17922e5c7288f8700ea3e2c2ea8b990e2a13044e38f2f1ee604dc1ec84a928892e662bd8bcf102214e403a8bd30dea1f2c2c489c711ee0b7c49d8724972f13344084b899f16271e797857f0afa01142ed921f114e228c4148903027e1b4c08081090d3e12fc7b948119efa15ec2be881116a6080c10581e3099e3df47c589c713931dd47c349c7972e39447be857b0afa20445a98e1917322e247c581cb00ea16045e489c713922ee40a48e8905ae00fc7788b8f1ee612ac2888f5d173e0b242dc85bf087e027400f873f1db23d24a6083e12a512e7e7be88110af615f41c18b5297332e5c7288f7d0af615f4408815516a52e5e1018f7d0af615f44088b5304164b425c4c57b0afa2e225c7c57f0afa549a5c5c57f0afa16041f883f30b6e2b3e00f843e9023204456787ad0f4a1e2c5c2c38f0dc20d7a5c1c04716ab523c9154acf90221eb43d282f50f15204640887ad0f4a1e2c3d287b310221d147c58f7d0af615f45678b4b279a2de429d86cb17092d2e5e78b870d962f32567cf7d0af615f45a98203041605540f148119efa15ec2be8811159e2d2c3758b5396aa2d4c5e2854117912d4e29e853f179d2d2e4088acf1e163df410887b30afa0e5c1778389063e2d2c5c58b99065e1b9c5e34b4b8af615f45a58b9b171a0cbc3738bcc969714ec5cf8b8f065e1b9c9e64acf9efa15ec101820b0afa2e1c5c2853d1696133c0f148119d123c2c16d84cf1ca101d62bd857f0afa01d4785881117762ef45678f7d0a7a14ec5a98bc3172e1b843758b8317812e5e3d2857f0f661d145e0839717070e445c18335172d2b3e40880751e161e942bd857f0f663cbc26684c1099639447b98f8b0e8a04242ed82df0a1a0fec95b481180ea3c2c4088f2f159e053472880450982132c7b98f8b0d46042416f94ff09652b3e4088f2f0a7215ec2be8bf30ade1dac6648f5d0af615fc2c08f871abe356470c85d70c7a0f0c020928b114e228440a885f159e194a664c57d0b0210dc21c8e190c7616dc00f8f870e7e3d241e285d7244a4a2a5f9c8111e5e386402083c30af616047c3928b114e20547b584411eba02845f980bb01d2140c2514acf8142198c5674bf380821a0ca574be381a64eea408c57b0afe3df45f18e5110222fcc60e8c1b83ae38625f9c20b26452046105932300ea2f8c7288f7d10220e547858bf305b63a225f1cf7d0afe15f40a68cc917c614f46504bf38afe15f4677853d17e5204660d857f0afa2042664c14d1efa1eb43d2857b0afe15f46c38c1d0a7e3634267878a983f103ca904acfaa5a1f3c05c894d844254ac2c448119b1214f460f40759996332440880750d0625347c38d791efa3e1c341857f041615f470c93231836196448d88a51b1614f4567928b1e5d362e2bf8be2983715fc2be853b0a82306a6bcc4411eba3cbc70c8041295d3486940813a999715ec2bf8ca2999301d43db87a50d39204603a82a310212d0e08486a3252520464a685810af63dac281849c80eb01d44a6857b0b023dac281849a900f204440340758afe01d41928b430772349a5a1c57f0af6362c5a0c7d315a708b49a64075864a15fc2c083b900ea1f3c5698d21045a474444b889511f6241c5a18b41052e33243474b438afa16042bf8d7924f251bc29e8d7d0732305a569c3250cc61f3c347892b11324be41dc857f18dd01d61dc83250af615fc2c08d7b1a4a54c45a18297199616042bd857f1af6034c192953116861f443318ad315aa0854108820304163dac34780fb1252248449588c724c6226422d845905120ed41ed841d04b6087c03a80b1284e3072a98c7d10cc608a4a97d329076933262bf85810cca198c664552d8f9e49e4a95d3170d1d54a640887f2977f07942c64bb38fa20eca4a6c57f0af62ef42be8bbb064a2ecc5df82a1172e1f4c4a6853d0a762d4c1cc8bc2976715fc2bd8bbd0f9e16045d98663064a1a3c495889925f20ee45cb5329a652225208dc11b097d549e1e79268aa4b0a7c1af55239c1203846fc552180d20fcaa8fc6f502c61f3419c83b5112620bc46b893b0316137c2008724a7431f1c3a693a0a95f18f467ac5d719e9158e24785628d5b1ab43a782b6a8af4b0c2c4535b80e64d6a9acc47f08e12d565aa945716ad4a569f7861c9f5307ec9ac48859096475a12fc6d10e2a18d20b3c0a1295d0186422809f049247fc94a827b0792232c3f584b50966059c067825f07c6)))) (q (q (ReplayFast.packedGroup 6 0x2842bd857f0afa01dc02481990ee61c5438d850d082a11146b3944b17551dce36786d10ee60b340ac81cb017215145f9c0cb2641099e2d286ad1092003c02080750ba248ac44e88cb0a2212d408884af02ca040490080a1084e228c4768903114e20542b88267009206645f986cf0da21dcc1668159039602e42a280cb045616344798d9f0ff92fce0cc857b0afe1c5428684151cf9099e3568849001e01d428886470afa099c6e28403089634ea133c6ad1092003c02080750ba248ac44e88cb113e22ac2ce83fb0c3e01d438c87170b4a367c1338dbc801f131403a8f1b1e763c9c2e786a318362fcc28883c702ce22ec45e88cf107e003c25a4c1b8afe16042f685eb17133a9c0708f1484cf19042b886451202236c47d83fb0a2202842bd857d0b0212bc25a800902ca044426f82670b1a2e246bf426783aa03b413380b897e718f479a4bf18a2e14549484bbd8092065c5cfc067012d239e2bf85811d7a03847a8411b8afe15f408d48e382320b22424c6ad00ea3e0c4248f2b0b9e48ac44f88ab114e20543f888e30e2a14044738ddf1393100c30f48e79eb63cac050857b0b02239c22289c90d062abe07d84a293931fc430c83fd27d63d12473c57b0b023da424e80e90175238e35680751f06212479585cf2456227c455857b0afe272438d8f0703361434473857b0afe1ab403a8f8310923cac2e7922b113e22ac4e4871b1e0e066c28688e3155e10247b44aaf80ea1ab47c185cf0fe23cac915889f1156377c7a2841b00aa112c2bd858129ba1874250c0e90d0612824e4c0751e56238c3f885cf0c3d239e20a8f6891c715ec2bf83fb080614340cc8dde9093010479547f18afe16042f685eb1d5e03847a246ad899e392c71f8e57014201d42e6863d1c6e0104915889d114e228490088150fe10bc635b811905e20b2203acf2f1d12177c70c804100ea1ab49154075899601d2356c8491efa394445388150d5a3b62424c4cf00e9201e4538815017d1ab670c8f2f0082526a22ac71d07c724ec4244267900e0202052c05f0be60fa203acf2f00ea010470c40759f16176c91588a312061ab4351826700ea1b441708e8880eb01d47c586ad0bb648ac1338129094e0f8c453881509a2029409984549117089c3e585890a8f4b0c39244559db2530470c40a58a7215ec2bf807502f21c5435185db2456227446581090966143437a81631146240c4538829240236c42b8921b0da6086c3a687c1014a1c940c08de3082a3daa052c1ab128224e444681f9108e242c05284550c8210a2133cf8b0d5a1a8c2ed922b1146240c728826711161b4a133c8e31ca23e2c35686a307c6176c91588a311da2274465885711520f0c03a8db10f5a1e942bd857f0ae20cdc36584cd1efa144c76c82670a8e086c473878b1b19239e12481630dea12ac0c3882b11aa1ff426f80a300b21faa133c07528fe15ec2bf807502f21c5428683fb0f96089c6d885710b0212cc004810d030e20ac41987fd12821c9437986f707d63d240708eb30502099a471ce511f161ab435185db2456228c48186cf1117272455746ad87c63e2c2ed922b1146240c44e926f114e01d46d8857f0ae215f47b983cf24d23bc45cf80578d4a20a42ed83c305b2239408386d30da2086c0d586ad056e0ad429f852102c2238c473887b111620dca2e8057274d0f8e7c585db2456228c48188a71052227493783c300ea36c42bf857d07c63dcc1e792691de2092c35284c11efa131472882d911ca041c368821b039e0ad45dd85410da52eee2bd857f0ae215f42c08d871afe05a4a328b5d171b235c40043e39f16176c915889d11961a8c25a81091ca20f8c557c4cd1ef92a9e0b182270f8a4bd42c443e380ea3e2c2ed922b1146240c351889d119612bc25a810907c63e1a408c7150a190f8e29c85db0f5a1e942bd857d0eea1e2c6c886d30d9e0cdca3f40759d123cbc03a8f7d154e3dcc1f18f5d0a223e1c31e804707b22274900881108552a9e03a8f7d1f0e3cbc2bf857d079e49a477884c51ca2011408383d9114e20a460d813a80eb0f8c7ae80751023028470c407589962e3445388291e5e1334728804500ea0f8c7ae8f870c7a2274900842b177a3dcc255813b0a3610a429c83c7102236c42bd8f8b0a0614145dd8de317e23d2426b83dd00aa114c0098aa7155e1f2c8f24bf18afe160407083f31d6601341238012977b3cbc0228b8d114e20a42bf857d079e49a42638ef1177a3e2a5e9c0690e7d2e367c38f2f07b201145c64bc980a61faa399c73308552f0e3fb88a29783339c5f8853d19c92ef608382d9027d2eee40884c103423dcc785810905be04fa4e3c10902750f8e4e38f7307c62e7e2628e50973316fc25f43e39f0e3cbc70c803d0afe15f41e689c71ee649a477881070b020f0c1f1843f004e12fc35a8f8b25160b645cbd4fd114d0f8e2eb83c31db218fc70c803d013e15fc2be83cd138e3dcc9348ef1020e092403a85b70b7e12fc010928b0fda1cfc44e88a71e921fac41483e3027e0abc42249c7938e38625c6c4cd1ca1271e7448811138e39440a68ed9138e39447c38f2f079218fc2ec928b0fda229c450836110aa217c917865b059a1dac1cd83b91e160b741678f8b1de204645a8c6b70591271e7c389c71e5e2d2e01e81090792348494549c783ae3df40e58b4b138e) (ReplayFast.packedGroup 6 0x245c94542af801e3a420f3c6a30da1003e007807503ce174c157803f23ae214c45283d71e6911460138158855f0fec5c58f4f07fa3cd20f3c645001e01d422881e7055d12860298956855f391c1e481670c7e174c12284a1108a0abc3578e2e894300fc2e98884855f0f240b3863f013e00fc2e982450afa16048ff8845297e09ec34f86a306c209fc72c82ef0592040401380210fd610fc2db873f1c76017c1388e2883cf1144322800f00ea0f342bf857d24d238bc71b8167007e174c1e182af07ae079c1fe8e3a855f18fc122889d114e47fc4228855297e0abc91744518c8a00fc03a85d30d5a11448eb863f0af61604429884f1026217c6eb84a10cad114603a803f0ba6190442988a508a23c82356c645007e01d42e986ad29821d56409885323ad1ab600786450c7e00fc03a85d3048a15ec2be85810d5a11343aa86570cb61a0c320884b10a647fc40988a5297e375c1b080e909460fec1eb8f2b1836254c29f85411e762b7c17b82f1108a33cc1578ee28eab00fc2e994eb12391c661dc82a68d5b00fc2e984411e42523c228464580ea00fc2e98ecb10b2190601f95148b4f201c915451b88060f5226cd4d7109512ae2f6805304c5017620194da801f003c266805c88a30f5c222c40307fa3cfc3b98dda885317b42f583e99cba03847394267845a1f4c95840b9a7ee0f5a02ec00f1c7e02e471b804100ea17441fe83d7113a0f1c0b38e570c7a099c7178b8f1c8e010403a85d107fa0f5c44e92010142395c31e842b0a36059c45388152a160f1c6ce80bb00ba2ed41228e2280bb010403a85d107fa0f5c44e92012a16114c4538815115202842b883eb00aa017405f821d107203c2133c24b108a1abc3528e47098e39620b2c57b0afe1054068c1a10a1902e671b8e3f0172395c0078e3f02ca16042bf8e3b01c238a4123807502ce01042e8922b114a0f1c41f875101a2079e2bf858107f6100c1f980691b7103462c0857f1c760384714824702ce01042e8922b114a0f1c41f889d2402028421494af0b0215fc71d80e11c52059c6ce85710d0a1a1c44f88ab113a215c30f86f11202231c22d80d101a6098a0b2c0750b0215fc71d80e11c52059c6ce85710ee636e471b8165099639620b2c5cf00a600d4050840307ae227444f8857240222ac13282630856109c30f861d0dee034c33286450e324e7422d400f80ea1ab40078e3f1cb2392c71b85cf008248ac44e92010142080c10581e302ca02e4215416582ce173c020922b1146240c44e88a9078e36742bf85710afa144428a8e47079e49a4717824b0d4a059438b8719108a190420f890111b6079c26c84dd07fa01741f441e78af615fc2c08d7b0a7a305a0b3c57f0b0217b42f58e2901c238ea0b2c6a50d9e1dd472b4111982614f46b7410d981214f46a940b98c7a395a007c8490d5a01d4262800f07861744020810d01723d5c7b086a3245622740888845048a39e2088c57f0b0217b42f58eab01c23cf205cc04100ea17441e184c50afe15c42c080a102ce36bc7bd81e7080624f4088889d114e227c45488572402203440a88ab085610a405c851502ca3d0c0708ead0bda014ca8182632902187c30e86f70cca058438c8bf082cb17ac02a845102ca0faa0b3c04102ce22dc91541e7898a37740cc8f6503ab1054988410d898a04347ab863d1ef1059630f80830e2e1c64a6c9464822301042e8922b114e20540ea410d8b4a2124356800f008201d42e885712456227445388a9119620541338da91ec205946ec840303ce12d4005810d0222111433380b901da075607580ba81db503c22c40b98082075407680b8888b15f42c08d5b2a1211146a241e7880636a402085d12456227c455889d10ae22a42ce857f0ae216043aa851303ce542479e80e11d56014ca8182632902187ca6e861d0dee19940b0871901d603b494841e78eaa100c6d480410ba248ac44e88cb1152169c1e1857103ce307c2558b5d1605307e2bd857f183e357c6a584459e7a10242224b038cce36a42bd8571089634f42808d6f0e2e1c64677890083cf199c3aa80410ba248ac45189030b4a14ec36787170e32211c48088f319de079c2c641658d5a099c7b08da91092003c02080750ba248ac4518903113a232c45485a50af615fc03b819902ca1d543b98f3d07fa2c0c3338c1f09aa135c2258ccb0a7633243674cef918e1162665c57b0ae234f45d685011ade1c6c38c8189106a1e7260fc5a50b3a54625dac4ab07c21faa581c7731e7a02947558b0303321e942bd857f0f6614345de87448ee715fc2c08c1e82cb066403b80410ba248ac45188ed1206229c40a889d119615ec2be8581095e12d4005810102ca1dcc6ad8d7f176a11141138185082a20ac4178d4511aa23dc1fe858d0f1e137a3b9c199009201dc2bd857f0ee6332638a850d160710547a942678d5a18f41338f8e8c8f0cdc9ea42678b4a1ab4424800f008201d42e8922b113a232c28884b5022212bc0b281010012480405084270c8e227c45588a311da240c45388150b3a099c6648b031b8a27262e889c89607174491588a311da229c42a880d0e362c0c0bc819b1b9a100c0414b038e321c6c38a857b0afe14346658445091a2c0c2a186cb04ad2c0e1fd85710afa51fc58180cb0456163404188f31b321ff2665c57b0afa359ca3f8baa9993)) (q (ReplayFast.packedGroup 6 0x5946de80552a1236fc1f594dd0cc605ec0be84d528a6032c49c8943106e211c28e86ab096905960b28e7c8b4302141fe85d10986015c3048e11001e00f41eb88a710aa1914782873b1d021824007803d0b420962322c609001e00f404283fd0ba20f5c4538855007a3a042d1c2db04b1168616682d508523baa2cfc2f523f910a61dc842880af182402b800f1bf1015e02b8eb88a271b4c0e5876b0add015e02b8ead010a3a9c1fe85130ba20f5c44e859f1d5e132c75e86a3078a014456f8e9a8b3f021475383fd0a2617441eb88a7102a37e40eb94c11d35015e75385a107f602141e285d10a260f5c4518903114e20a444e926f0afe15f41e792691d3e092c253859f1b4615c426084c31d5e3af416c86a500ad16860428ea70ba2144c1fe8ea70afe15f41e792691d3e167c2bd84c31d7a0b6435292b725c605e4408459f8afe15f408481071d5a549c74f4513808e39721f4c2e107d23cea26dc3b906ad0fa616a82db059a3a9c77e8ee306121cec0d0835a82cf00dca784085810a045a02bc8e525c64adc36982b5039e074c02b85411775045e2bf858107d10216304808519dd028e2bf8581171102160b380a3199600e42e9857f0b02144c12c884b10a649bc46588a5271a528c08b817b01c2168404285a31a8a167c26d859b0986239a2cfc57f1446167a26dd2e709b5168e35782b50966519c37f94aa8b4316042bf80e10146332c5c78d450792167e49e8f1482cf042408381671a8a1b0404241179d520f2c0518ccb0072174c12c88511206214c452857b0afe4e34a518c1f02f2167c1fd850d0e2a1cec47381170da1167e1eb8ea68a27028c66582cd05c20b6c16a88e7183e021439d8b8f1a8a0f241dc84290a26214c452893d1d4d144e0518ccb088b00e4a8a442986120d5a183c5d32921028e3b98f3f082a1dcc79f80fb0ee63cfc7548067014616dc2bd857d0b02128c34180951e9e005c019843f1e2a52bc79e41678afe15f40808109097e351208bc57f0afa1a8c3528d4524d20212051cbd31ce6045c0428307183e2f4c754860902ce028c16e86451605059e5e98f15022e02142e98b8f1a8a0f245e9804704b2214c4528c1725163d3a08bcbd31d52019c10887b30552045c18f8272822f2f4c75492a726d639cc08b804305aa174c13f8ea9182e3b3c04f8259109647fc937827b0b4a367208bc60919dd014630485e50bda17ac08b805119962f4c0b38b030852111404282d70c89111630485e50bda17ac0288ccb17a6059c5818307183e1114322430797a635e20b3c5ed0bd6014466581170bca3aa421480a385aa0b6c0428d5b183d01462f585ed0c1233bc2f585ed00a20c1c47340858afe160442c40518bd617b460d8403007636442f485970b3e16842d1857f0ae2160426781670996130c1eb87f11a8a227408488cb096612d4289805102fa05ec26f88dd106e013c3f580a3100d01462f685eb0986351426587f10b3e133c0b381091836100c01d859707ae227446584b50a2612cc453880d105236442f4857102760214041821d00a2013c5c684de888b045c16e8428860f045c1708428822f306c6c580450bd617b408b83251b2217a42cb859f0b42168c2f2857f0ae216046c488e70e7611141eb889d114e232c414887d01c21cfc3b9804d19960c1c74f8b8f05d6351408484b509664adc0a087eb0356058c26f817d19da03345c6487d9b1601142cb81170bd617b46c488e70e7611141eb889d24de0c942f4859f0bca3aa46ce92a719960c1c77386b705d60b1c0108272860f01141eb889d119649bc08392b7056a05ec183887d0986236c6a284df0965367617d83091dce041c15a44458bd617b408b8403088a05946654d899b1601146c484289b2315fc2c08da701c2368a6c4c5971b11362e2f585ed0b2e18245818429099e011c4738d899b42165c2cf860f1d6135e67548d5b80ce5412411c80510453566021813e99e7122c34e48599dce038474f41178bda17ac60f8cf3171e216466581171a8a04246ac4d458afe160475680e11e85045e08b8cc98c122ed208bc5ed0bd6307c3d287b30c12239c3a2871b188a045c58181511991045e2f685eb183e239c38d87a50f6618243a28859199615ec2bf8129006e0604956850d1ab20fec0048117010521666a281671ab6165c60d88591ab6165c6bc4ced8af6160467684cb0a7a1fc26bcc2590851356e02184289a8b06646644cf38bda17ac60f8cf302ce351475482110f660c7c2f292a719e6059c2f585ed183e35147738107199635662cb8e71183535162f685970bca15fc2c080e107e21dcc74f8dc107f6041c0c092b7183533ce2f685eb0c1204a4677c00f182d332e2bf85811baa03846e04cc9899e182421485ed0bd6307c2cb859f0f4a15ec2bf87b311ce1d1438d850d07f6306c02392e2983f15fc2c08eff01c23a8a60bc57f0b02548a609c857100510a62bf858108512fc62bf85812a412ed62678b0291632034458494780a6251a581c00f1bdd2b7e12485cd29ad212619982afa7c6061a007c2af001e388a157c2af001e01d473084cd1d0a39bc31f809f0b9a0f0c02086411d2e1314740928b0fda227445388a106c2232c40a885f05e202fc32d8e650a7e53a241cd3ef252d201e76780e11d351b3e3ba86ce8d5b133c79d4645899e239a320c3c312a6) (q (ReplayFast.packedGroup 6 0x84073549b82ea0c8a3bfc7cb0d961dfa967cced19de10040c6477f8a821dfa255c4ab28f543069678588a0d7089c1118b229ff71f2c65b4ced99da41ac86090fe9a8b351487b906d05b242ea7a9c7cf1ea522c602a94b7116202020c6c18d1ff5524616582f8a0b7416438d905a9f3b3e7482c84032091430616c82e121810dee1bd838b05910f8e3a683e2a7374e6c22d4d899b1243caa47c23117a548e691c818aa8ff1504133546789124d7aa22c12909a144b689683fd224935e66bc91a29b13362486d541382c24e52a07c163281920160b08dae8fdf20143f7540d87ba4fde37a84dea7df089c9a553eb8f9e16329e7c7cf0b0941ae676906e99df33bc83553cd83e2116a9e4c403080243629ddcfbb21b6100c87952f5808e48aa805d2f520154e7637b83310e494e4e3e99394a70b048410b476d8eda211a9bcc4b70a194d862f983eca6b3042425953559066062a9a6c17506413a6674c884aa66b00840495311807200fc7d15305a0be3e8c2009056a37340548d483ff2371001648a891d23fe215400291d6a5eb46841ff91b0a5e3457c7f283ff22d53f36892912d07fe3f32909c12124254b9e10f893091c323844484fb18ad24c8a3aac03f0eaa375a000c03f0eaa00027d3c7430c6d060e0998182831b3e9c7d882d51fb906260c681e503114b8e0f581d8a5a30b8476b52b590f636ba958c7150c6d162e3e2858aa55b4014039867f1b394a9e5d08d090672350294fc50d0982139a94bc7cd21dd4a56037827298af2dd463a832d18ad4a2e8638fb50806434a944d11b1f8e100c8885283a3123fac2019166a1df08949c2506ba1de41ac16c90b8a4d32da40998bdca4cb1f2c06052258aae1e2a80bc1c706e9401603982709ff73e9c7e14f69844a1fce3f983b491673eec45990da8fe7538c39241b58f561e8c7b44135a00a405c1fe8ffa81531b2c3e080cb0af2088c3908941127220cc46381f9292a211c0c3818b08b20414054874d026604d403c81b50fe5486603884e507ed484e1b682c8a413089c37b81610f96163447b91ef905e21ec49d91ee895700dc25551ef9b5e061c16c8720a3bb1f043658720a3a3005c00f8096a38f1bdc0b09290a32b019c0328322a2af1f2c8aac2270b19454687b82d3217541e686390791f69428616c90a0a13f1d344235099a3de098a457c85b115e491a83ecfc307fe43ba459c3ff21cd10161ee840509be2354459507987fe43227f7cb5d12593df61128f7c9f1708b40604f8787ba137a7c2c119058d045608a81589f07100420191949efb1f4c9a64f73a53e02027b5c1a923c93da62ae878a8a8f13f428084a28183151c2c640bd8dee1c92000c0c1000202f220bc41701313d8693383d49ebb4b0c2c64f5b87c61c9275fc93b1245304e75f81408957014c2558c1301013d4e0b193949e934a541eb4f45820e1fc279ec9390e413cbe1e192189e1717647c24f07807e5472778c3c72511053e2bb814e9dd7089c9e440f3844603ca76cc6492411256e2eb895a84eb173c13a4ccb8452332a367c5d50d9d166e16b859a9d9714ec9824eb9808652ea160c06f05813ace11193ce9837048460d49bb844226ea511c22b1445168e02185a28d5717443554eaf808248aa755c3a5299d3a8e2b493929d3f159c99a4e9b84564ad2744c47b10e539c633993589ca3011ca7b4e4b843e4d8271fc55926a938661e1928a923f092448f48f1848a23c20fdc47703f5384606d928280af015c7594de38bd617b4885451b8ba2146a6efc09f0c7e09ea6ecc43101be11b26e2c069081e4a726e0c5e10e6e10649644db18bea17dc3de4daf8dee0c126d4c589285a116a3bfc77f2865369e0de85329b4716ec2d9862e9b4301c41f944bd840a07f40f1416f804205bc25e4d9f8c9210fa6cec5fd07e93646036821688af032c22b4ccb876249943ff40d78462035c10b4cc99b2233246658401233d33266648ff29b2336446648fee9b23332c8c74d8b868e09ba6c4c3fd21cd35e68d983fd238d356e2f682629a8b351416a82e122a9351684e82d720f533be67782d705aa4262677d07905c24542676cced22ae0b8483e4ced85ae0b5484f4ccb88060ffc8d74cc9a0120ff47ff4c1b8416082460bd3bd05912f4e2c080db042d2eee1128186937714f42c449b9937226ec2e44bb1843e08a41128af8971b23ac4664b898cc6032c44b8895103a231c483937901e119de33b85c883f7152c21694090b2a07ec0ff85350f562172511c0c9287649e249ec0cb0cc6116a46ec7a30f561e2a43ec237128a51dc2be940c90e708c493548598cc654b2408c22103b1201e3e594528fe31a9415a473f8af615f46a68c050a823542360c7cb044e21cca3246b585c20b6473246ab87fa4bc2322c53b1761168608491dc8a3b04240838eea89ab15fc2be86b5097d0fa635b86ec860f010c909825882fb05f4703817d010a0f1473785d319923b2c02184c31e4e475c429882710960424122809f0fd601546e883e90282075c2658f2a82fb18245da817d0b4202141fe85d100a2011408483d7114e227c41488551156168c30f830702760cdc0a04307899637d40eb8e8482fb05f4023808507fa0c1a0becdf51cd202141fe80510ba21824007803d07ae227c455861f0c3a1f2438a88a7101a227446588a90b42042436185711b3e) (ReplayFast.packedGroup 6 0x14448e5556d8f9255b2af6c66d277e57b4144486d8af20e94336886d0511248e33187c90c2e1a3c491892911ae5802b02c16b0345484623b846ea127424c84d4139808609649088138ac0708a4ac25601918e137aaffc6170e4957f63319324abf730e463f8c87163655e46344ebf9d7e1a3a034c069012957e63258436abef1b843a2559b8f92566aafac35f244557ce3e68ad2abe3189c310925aabdf05ac1af55ed918e21aa0a1c17d00e904f60a180030279532e122805304a3532c128494d8f9e2532849d08b07fa424aaf5c7cf0f8a34caaf4ccb50a7e2f9a160c11d058156f62ef95bcaad31f2cab44b0b84462c2aaaec7c92ab920161988804a6ff19b49bf416f8e1205baaf3c03904ad512e385944aa69b1c449a650058c0a4012076c57901d91fd60b087f4ab47568c9f552ad8bfe4ab2af2d38b245d578e3e58588922f245c1e854c7847a1652979c22725e535a601f94c6822304446b455e18032008404b55df8036008c04b4d9d80d23672aeec18b263a0ec2aedc0672b71576647588a0abaf1f249ea55d5847a121493555d38bfe09ba98cc7cf26321a32ae8cc69190e0cbc62655cf98d2321c19c8b6882af055c02555cd808249c2889c63d0c7e444aae5d2cd1905572663482671905571e5b58c6b065a313aae2cc9318d60cbc6275325a64a4cf2ae1cf97080640e2acccc7318aa0cbc6594fa1845a08845ed4f9b9f360ff47d051bb88060ffc8dd551f844a547a393c6170f921c9a992d3252b31534e05594d2a527017c94952b78212176c95b55c196d6324c19c8c6aab7f53d49c594b0ab7b175c2e890fcab77174c2ec85df235156e62ff8270ab6f17b49dc55b5807649c2ad9c6a50da556c635186d2ab5f457c7f2840322f5119e2339258ab5b011493854c7813e531a936c47b24d956ae2eb92b6ab53176412c55a78bbe1d529e3c63f013e4f1c05d558d8bae46b2885c05500a6442aaabd58d2aad569619c8bacab471f3ca9553298fa24ca499f55a1a85a4efaacfc151256554e61989538ab3b089419c9566aaaf5564aab55858f9a56141da559ba7d6185ca95556d8c2e1a3a54cc22d044a2e92539ca73153120460d5853d1021524e2ef949294e755b419c8a728b37041c2cd55998fa21a3298bd3170d1541561ff9054a63f1f3c98f5597845a4d3e3e9934eab2b494c99c5593885a11b2ac8d3252679563e0fe820d01fd5636aac8225043e2d5a25cc4b90a1948de3a681ab0a7e14827aec225043e2d6a6d7d433246e4e9a54cca991389201e3e58f5d100d07ae6d781eb06d1562e2a9878aa64706f499153038d965614a24529ba6064a6aac4c48f2b0f15842265585a9c61c8aac1d4e323b902a619b86f502c602a2ac0d23128b155fe02f8264aafb01fc0c452418f824902202c07f0c2e1bd40b18404aaf715dc37a9290aa9355249d355698f9a55a2abcc6cb0f8208a419a893129c6514a585c22504362c2a9f0c47727c155de116858c81831f2c37a80c0aadf55bc5c8454d8a9a1e2aabacfed07fe45a28d9c8b305ba40368d191b307fe40320a5c14b254552461be9490aae71bdc19787f2a6c3017c9b055718f8a36a27c5c7cd1f1555be19b8cd0a6e71eac3d19372aadb29cc19789aaaad70ff467755698f8234c21f0c03f07c12a6654c832d15014f962a093e4aacf1f441da55658a7a345aab1d47f17a155862fe83f8aabf036c236555d8f961f3469647f38f9a1fca7b4c7cd1ed1556e19b94f6aab308b411082271699554e2fe83f094bb16b4aa949af935e47546228339135126be52e8a99066e26baaabcb9b04362ff2157c163055d555619c833516fd554e2d78680aaa31ba446e554f8bae53728dac61720222efe8da83ff2349230e1ee845b118622fc46b88f3177e3e1a9e6c12106da0b0a26fc6f507ba4f3426f44dd894e13729e7d317279d55361278a95202e2a12a43c55f290d552e2ae9486aa934784a46483d8e9a20f225dc1c7097520f629f81ab1079339629d8ce4a3cb14f40d591e4aa8f3afc391534b91b6225a25dc551097512ae11394ab11ee24ec3e58161269612aca2851ef82c21bdc8f74a73935e0cc45395545a9c64be2aa1c53909a154fe1ee953f0b1955062fa8632aa7f50b49bf553d843e0ed2a25c345289554ee2dc85bf0d014b8e099821b076a224c44b882f10764b8a41ec1d9107a4a6aa9cc1610dee4832a9bc333188954d6a4a888eaa670c7c18e817104e1548e3e281330a82548a95ad2b51001396e19c94490d96396aa7bc7c1044253daa94c24d049e0c72a91c21b0b1223dc47a882f24ba4b8e9718186a9ef150436594f70b1154762fa86308cef19ec33b451f8a3e1162979d2f303094d462ad935082d305a47c347278e4e503a157c225055d546630b9514855f04cc15744ab895602f2a8ac32f0179512e15e937aa1d743ac1ff90e08e4f1bd446a89390e490f862ec91d68103089ca5588f711ae20bc37a816309be512c0c383e1006e0202391c7270f1e1c8aa82c6f50e4953fe0de81e2a9ef23dc47a893b120a1c843ca929aa737034c0b4939aa9e3058c87754eb883a4efaa74c56908994f969f2948ca9b70ce47be539b87ba1bfc9cd54d990f60c12a5dd4bb0a19535e8bd94cfa2d60ff48af54bb896e516229ac1bd0ab214d205fd529017d48369068720a9571f2c2c654a3804e))))) (q (q (q (ReplayFast.packedGroup 6 0x54ae37285e2856316bc15846dfab7656f487185cd21c11b5e36b86df0b914fe670c804127f153ee2db843ea9bf1a9415b54d38082532e2e885ed1e9152de58c832f162947e6639832f18a9247ea6991f9123d48e60b1923927ed52ae3399560890f036c339848710b94c9e0659327293750b4b0d5443845652aa94ac16b25294a4e35282d325254bbe977813ca8171c44a4d4839880620e428d4281850243929f1d4fb297d4f762409654a78308e4b0244ad80aa0f2445487eb095a52da9d2c01f002e02529c2c49d0546126a9bbc45d0c093cde29395f89e631a6431b4f238e0e587277cc6f52bfd24d6ac0922284a7094c49a4ee1914e48aa763c57f278139ae9de82ca85170a2c1384e3386da0b2a712c7c91126225449d89072c261c92701c3a302c220da3bbc6c90ca21dda6d2c7c7035614fc9ee4cf981964dda5fac229175f032ca05893c8a4716249d2852294cb4cfc0d49442936b1e541b449b380a6174420194dc91034e2407847718cca1f3ca95961a8d5f16dc2df82c92a65195661d8337192516a6174835e86cb26d44d9803086c70d8ca9b8bae86c70cd419c8b80867b08949f1433b94be3114531940f14c90c0608986ae85ef1ec4aed8320850341dc8a582d5212109762ef85d322c905fe2eb85d10bb6473a085c5b70b5e18c205bc5bd0b6a18c2030c3ab02da4e1402dc707063d004615d831a80130e9c1d5839d021e36941238e6b2cde0b341c983951d8e380c79894df007e18fc91792771096214c14191ff24de09f402d8f370022002477c82f31c66041c3f8830104ba1fe44e88a09148607441d887712a69002631f922f109647fc13e884f10be21444408853102649bc93b82810506176401f80088023016c79b8e6b1c0659bc1668f31245e212c2ec8ec70c7e00fca6f810f048e0ea41d58ee11c4a59b479183c90d46532c03040098c7e0d8c1b286a505fa0ad40088009021617c419e80b7043e086c19d40b7816e08a45fa405b9d8e3cc431f8e0329be39acb3782cd245e212c8ff827d109e217c428888124de043c93b82810506176401f8395048e36941ce83ab074e0bbc17b82f51dc238cc77c836306ca041c17e82b50b521aa43f5805b067a07440bf8138867b07e444b8901067a33e499e8654867b1f1c3e0833cacdf39ac1d483a71c063b1c79885d907c2214c427881310be59bc1cd876b2cc959be7638e6b007e072ca60566d82020ea41d58e2505860bb479181091c6559ae2ec8dd307c159a639b932a960b08941148b04accf19b49cd56658c7e196a970c3d125c209d2949c5ed05fa187c484885724de099400482b49f034f14a604f2b8492027c3f54e85848e4a4a70ace851e56385401f85df23ae214c4528e191f01598e9fc83d4a1331a642514ea19d5e4b84ad84e998bba3a84ad844b58d4612d22ccc09f1d3216642cb909904f53a668eb8e99109616748ff827aa76f174c22293b72a013a6674c91d690f32dd45f48133188507ae19582ab0dee1d3c0f5893923b907ae43c888303d5507680280e50c09494e2a0941c9f4b586c92995668dc71b8c36c85c89f2b3e547d282d71f2507162fc83f0838307140e05661896e14c29cfc77b273e483ab2fcc07174a04cc670495192a222641db565d8bf23a920e0c1c1006111b6235846d0f62596e10684e68a6f071c29b56598ce62172b2bc5db1d5d595606d84708e1317dc38485c8aca70a5c802565189823dfab27c09f04f5593616f8274ac971f7434e4f2f87ca22a47974d498aea15dc2b98d48abcf0b84af34d499a9213ec6c35649898a3952213c5790aea109ab23ce0f098a37b2b22c6a30aea15dc2574b8d8aea15dc3518543171a12ba2a1c5750ae6150ab21c8d310aa23c2b20c5750aee1a8cb2083d88a871dd42a15641a61212ba212c5790aea18f421243e58af215dc1f244278142109ab1fc1d72c762e342a2563d83ae1512b1dc5750aee04242585639884e48044745637915252dab1ac7e324a906b68ff80a704fa06b43f546af8d5e0ad2215c63d085501762f68053113a0174af6c85728714ad606995ec820704140818107256958c61d587070f7918160398604a793189c31085c8a2431c143a250eb8fc619cc2ca81ff08e141deb1882e105ae41da7e4d121225210047e44fb99f724f2487552cf8342066c9675633962601fc5b046058c0a0fd27dccfbf1f6e0ff47dc5631a0d20b6485b562f8b6e16bc31a562da77a0b1235ec5dd1d611ae635e86b90f794d9620c9364a3c317ec1394b018436087458046b38f821d3c9d391e10ef51ac635986b10f7921d635281130fe221d42594cf38c5a33cab15c14902a60372987c0d3261d58a630b9627aada1e643924ad38fa22b4ab12c7030e021722b11c3b503e2224cb10c82f286d3ace114832d27c63acab0fc3db288d1a36331868ca67708a499d530b8452032c3e88663261558761a6936ca6774cec07853f782c64fdaa1bc223286d4c7698e9566ac371f3ca3456198eba585e3ea878aac2b1f24a3488f711f224ec483871d2c271e64347561187e2554cb07c6010f7918be6d8862eaaeb55d48b9560d8c2e310ab05c24d0525551e30b95472ad94eae9d58322abf757ec644560989220a9ab03c229076d580630b8760a97b0f84a5e94c09d7f185c3328ebf2909472e11487d117120eda8dfd1bf239a) (ReplayFast.packedGroup 6 0x7e48e3890114fa1bd48d741f381960324b7441ef879a286c2ad844a83630f341e789ac809f291402781058a821f14110858911fe22641c38e4b1415013e02783931341013e4f483cf009e27bc0aa84d10ad22b02027c04f00f720bc47b9156809f29144f482cd07960f3c0279459020a01ec0aa84d10a7215a42aa81b10dea2ae20d8c3cb079e51644b387c5044e162447b893b0e421b24362872511ae0f040d881ef28aa061c0f99465157107ce01b85e70212486c41088a91196211425986672a124fda0f7c163157106c63e282270b1223dc49d87250e4223cc46f88d711f615cc0f784230362062c0f9816304c5108e11387c50b1223cc2b98187154e07cc131d09f15a107bea328ad10e9a4c1c0f78900836300dc36288f711ae23ec1e083cd0212486c41088251152232c45184b50966146c3a693f712020154a848f1708421faa03dc2270f8a160c1e083cf12ba5a5c4f3816328aa061c094803709a2143429c83fb0b1223dc47988d7127622fc9fb946500f61c8439285eb00aa0424364921b104222a446588450fd623f425a842316ba199c22c41058672282c1c489d2809f013c1988a00809f089c3e283cf0362134429c858911ee24ec0279581020a276a0d8c12902aa061c0b089da809f089c3e28573059a0f041e7887b009e01ec0d881610dee20149ce945d030e1c8412581070b9e17b40298129006e486c26888210a72215c93788450b12356c14288f30cd252520d8c3cf13b6055426881058ad229da03dc6a70d8a1c82027c87b11ae089c16683cb079e5194027818702c2276c53c815509d6423484a83ff14e9013e11387c50ae60f041e78129006e134429c858911e623fc0278105028220849378263150e06cc0d8828512c629e43f584eb00f629d2142c6f7100a537c390426387820f341e785370aaa27744ae89db035e2f24a2e404f91be14e401b83cd079e4c1c54385370aaa2774b4b89db292a1c944028e0328ba0a142f38107009e098c0a0882710b52a1e1e583cf15a229ec275939d154a1004201919095070f2c1e7816302c22a0a4f4ca450d861f141c984cb13d25a6454394d913425a5c19c8721128223ecabb54d9879a0f3ca3f854129b20ce43a3874d0a5e26f2543c3cd079e27bc2a094d90e8e1d342978ae293d30e4c26586c30b060f341e796ff0a5e27a45438a0b2ab24bec47a88ff120a2264b8196e115c55c0e49896e1067226f2524c3cb079e2924a2c8a52950f1b0c54356ff8d86160c3a396ff283227a4a6c570187960f3c512945914015a5e1e583cf0dea1bdcb4b56ff8f561d1c3d487c50ae60f2c1e683cf034a081410384e708e65bfc2a089a113de27544f389e5044e0e940b186f529cd5bfe3a386c329b1539e33694e6950f0f341e794d90e8e1d3c3a6852f06ee2a1aa6cd253283e089c4d04887a9b2221ab7ec53904ce282ab7dc29f14155be61e583cd09361294b7bc0db08e55bd63e3933aade71d3c3a68a86ade30e7c1d2969914a95bbe1ee937eaddb1f4434756eb8cc61994b74cac52d162952b5dc0cb01925aeab73c55f13c95b962af89ee921723ec446890aadc7087c0d581d8adc31d343e3877aadbf0de450556dd873e0e94b4c8a46adb75104a3a56d9853a0252b6bc20b0f7921be2ed86a510de0c02b6ac70706395b4e42b957eada3480444e8eaea75f091401f80a1275d5b3e2ef8b82ad9b0b1c17d8264ad8f032cb638a632d16291ab65c2a114155b2627e86ecad8f0324069897d2d5e298a2ccc03f0b315b16b4c8a4cad8728941ee8a1ead830a8c55656bf8bbe475ab5ec6650cc65aee527968b15695ae6b458a569ec33d84041557f8be655fa541ca8328b22b72b5bc69d0cea293ab4ec5390a8214ecb4e56b5934e514452456b387460e94524456d8ada1132b58c56708855abe1e583cd0902557aa8bc5532a2d242e485878d1375596eb2d8472ad5b0324b55c22b01dd5a161e583cd2d0950ee115943b0b115aa623d955ead4f0f2c1e68673090611aa572c4852abd27a64f48ae513e15a9619b8a3cad071554b4156a3862209ca98cc22b263126b64de853713595a861e583cf02c2058cb4fca7d235f516456a498d9332261c30b898d004a00741e584a3235e33241ee809309de263ab4ec9732d06264ab4dcaf5159a2bdc4e58add080a2acab4cc29514152b965728aecad2f276ca2c89e695cb14f457250bfa1f642fc16990d0aa2f0f341e79516a6bb198c98f49e993d214fc2a08ae093d327ac29d89e891834d74460890aad2b05542685693891e5a461e684428a9f153cb41500f8a22403ab47c22b01e25a3640d88f92c355a2e33f968a8f230f743c8937cad170f2c1e680e508e55a26245841aad0f0f2c1e6867308e55a16339846aad0706f4a0c51938802464a9c4d46b27122f8a903c0e5240d3a862ed8ea0a5bb1c1c18e92dd2a6559ceb398c8ea9ff08bca7f5403a8ea06a43a79402ad033b5c8af567f941259f65028c5d18f259ee37e8bdaacf30cd45a056779d4a0c82b3ad47f17b959ce5ef947f19293a9630087111d4959c60e180b0acdf2f742c58c5eacdb0884b0ec53d218141de613907718d957de3ea95f6ac2702bc21f55ff8a521342adecc2726fe31b283bd42d26fd36763398d9c850341dc14055bb86660ca4625558182c20cc4a2a5561a8fe2c1aa9ac337186d)) (q (ReplayFast.packedGroup 6 0x7b60f68ac087c7013c49f81b109fe140c51887c50b8a16cc37688f31272098c082c7c5079e1614a198539020a27ba131c6cb23ba1c7419a8a0b054228e430b8a1283e729d430b8a7e836307941d2893f0b8a16cc2e085bb0a5e07cc4e284df0f82477449c8263137e13a44dc857707c6211ca4a81b087c7199433689c32d4e26da131c4df23ba250447d87c129ee2684b4189bd0a7616120f9c04f127e14bc2e285b30dda1a9c0f98a0b12ba098c113838d0f8200bc00e83cf02b25a5c26891dd0a72515a131c6a7009e17142d986ed005e00741e7826302b227ac2a784d084c724fc0f286a703e6282c4ae86cb0f82013c29783a50b8a16cc376968312d219944b3896303d2088c4bc826315c20f8c8ee497985425a0c1e683cf09f60a7c6d189871326185c8df49698542009400e83cb15d213ec14f8da3155a024c4cc807f0269258e0f98a0b127e0794353895d0d961f04027852f0b8a16cc376866512c6259e2af85691579258e1e784d102524f544b182632d4248324b1c4fb09d2551c551495d871a27ba0f9c6a7009e24fc29785c50b661bb4a248893105e25740f989ee92bb5124449893b0f8e1b2ca2989688d4f013c49f852f0b8a16cc376895d14161f1c353495d8b8a16cc02786ed079e007401781cb02b2134449f852f2a4604cc4ae86cb0772421a4aec0250b6616ec00e83cb15d613ec2c78ab10c6a236604b8cc88a5f28f419b89a483631d340d841e5927e25740f291d52d32269c19b8a5683cb257449f85c50b66013c37681e5138a295cb4c87c711b107ceb41852f15c62bac29d826683cb257449f85c50b66013c37687c10d96258c4b3968b12f21bd4abc94531cb625bc4a08943136e236c44c953d12624be44d081e5137e3e1c27d855f03e62e824bcc5c50b6617042dd8969137213a45a089be92d31b2c3e083cb079a0f3c72d82250dde1e549cf853909a204a4424815b09ce112c55c49678f82269c72d86f50dee29224b1c6cb0f820f3cb4c89a712c613ec2758a5514a6089caad93d513aa04a4527856909a1258eb4c89a70d961f041e583cd149a258c52a84e914a6058ca29894111b620cca07943714a22b944bc4963ad32269c2c1850d09a64824524495d927e17142d9804f0dda0f3c27784ff0a0625744b187c10d96259cb4c8a5314aa514ca7b894113aa23ec0a695430b09259e36587c112ce5a2c5298a552a8a514a4b3cb4104c62b545548ac523ba25044a188db113250340f2893092c7295c5758b412d31257651e83352d3227d249fc04f13f92366a248893112e20bc47d86a713de14bcb418aeb27da2b8a353c02f003a0f3c0e592e302b2550a297c3cf2dca1344274812915b6058c5dd44df8b8a16cc2e085bb07960f3c37a86f7137251644d54455ad4a27f2082c14d09a1013e02784ff02090e26332959a820b041452241698cda54fa082ca31009e13bc0a88025003a1f14082822f2d0628f4514874d0a76140c5098169012a25dc9029469140223e44838389065e57ca0b4ca13144a1bd4117845502d223cc2c241699426289437a8573004a007445f88d502d228040b583450a5e287cb6184df26fe198c4fa96d9147114be1e583cd2d16121c0f6955f05ee5be20b4c8d507960f341d1816888ab15cc1e583cd240a28042c283a311ee23cc46b8169908e05a432f96f7143d04164e9810514610e26b4c8a0b13ea0a84b008a3883b70a94505404f809e076c518426387960f3c37a86f72d3d076e0ed82630a5e24fc274838908aa153e2ad89e088ab07cc4f0438989f623641e7854f02aa157c268838903e60dfc36196f312ba2a7c3538ac115725af430b86f508a925760f98abe927f13ec0ed852f004a00741e58da3012613a449f83931342277c4b989e7084633244f2847713c124fe0ed839313dd23663e187c115e11b264cd8ac901925ae21c4c39f07111a9e2bb857515a10e261c48a0a8cd30e7c1d296c48aab17142d985c10b760f2c1e789b915b6263c56c8ad100fe185c80791b48a5f14bc2aa89730ac626222aac7e3290e4d444f0452f89f600bc012802b003a14bc4d0856306c914be07496a7004a0074049852f2dce5a4c55a452f8a5e277c2b18a9e8a5f0f2c03f852f07ba108c7ff848f158114be27489e70ac62ae2211c07f0196088c0b1940d265a2362131c1db079e272c57b89f102aa157c26886c309f613a45598add04c62bd42b18ac284c71bd43e486170e3a250449f88db120e503c566968b0ec229620edc04f03b62bb44e5821b15862bdc4e5855b03e6267cb498263091211dc274969a84c7156c0f9969315ea267c54187e714160ce4ab384fb1126588455941f389225a420edc04f03de26fc5758abd03e626540ed8a5503da2b14069866d04c507b61e583cd2d51076e0f989950f82086cb50896907820f2c1e683cf2d165a645628339084615e44498897111e20bc41d888d177604ac098829d15d25bac13181ed16ba203c0ed8ae10a6e15442978a8928321ea4a4a820509ce1bd456a41db8a7e4934a8681da83e75a841e581f304c61e64b758ae908b22b143368a552d320ce47b492970c1201dc03f96891551116623c968488470ce497342638f82086cb5096f107960f341e7826315c21544a0c852f034a08143d4874709ce55ec56a42638f82086cb5096f107960f3c2ba874d0356) (q (ReplayFast.packedGroup 6 0x559a03dcff520020ff4808404f82662042015ca3d00f600ac2778a24805706c4518807b009e1dac1e583cd079e06cca2c802b03ca269427581f3020603a4243849303da29dc8ab88f7127621ec3e583cb079e0cc437b9209273a201439086150802100c35286d3232224b4465949c8207455c47b893b10f623fc11387d707960f3ca2c87cb0ae61dac19d816106624fbc904947d048e014c094803702061bdc390849d0d86159c2684103900a4e7419883cb079e51642bf83c12d165a1c33984552d66030c10987bd0dde380c39081030d4a173c369892d24de1fac0d78284867729d403f897e83e7013c0d88a3107960f3c0d99459005607944d284eb22ae23e440d945103e625fc19d968b2d6a226cb65433b879a041424e41f3a8a2124c53b41e5836613ac2d985bb0c6a06c41e581b3079a0f3c236804f03ca5164518807b004a00740f9809319922a7a0f9c025003a0f2c07488d903db26c4211915680570f2c1e781b328b206c4518807b009e545c1e6833b1b4607b423683e301d21f2ca8b802f004a00ac00e81f322ae16144de853d134215b41b241f38f9615cca8b83cb079a0f3c47b88f3105e108c664807703e626f44d584df138626dc1d186170cc647048de8519108d07cea8b83cd079e560453d81f3238246f42888a770ace470a211c8f3117e23dc49d87cb136229d4550816106624e74a28947d006e12ac458937e87c71f2c2b98025003a0f2c0498423131a3324479822b13622ab4552866914ea2a8445f81610dee198c06587fd0a3e211a0f6c04f07c607b222ac3cb079a0f3c3d487ab2cb5108e8ab944312dd0f8e1f1833b07960f3c0d99459036228c41d78a7307960f3ca2c87cb2aee23dc49d84230d86134409484551356270ca8c89b088ab08b41e583cf28b21f2ca3d815b02c2139c0f986ef1f15108e39087230dee07ca1f1c33b07960f3c0d99459036228c402785390ace129414f8a0b14e6099a19dc4eb036701ec0278423157106c603d804f0aba13a40d89693157106c62e085bb00f6013c27f85b30b8a13a44dc84fb15462b6430b81b1004a00740d980928363013c27f84fb0aba13a45518da32a2e06c40d9d391157106c61e6898f0aaa01fc803407b80f606c427f81b3079a112c55e41b3809e13fc2b38abc8363013c1e68105036226240d983fb0f9606c4027807b09fe1dac2d985bb045651a447f889908aa0cec26584cd07c61f5c31a83fb004a007422c968703fe08341508a0b012a4e0497c445987f61274b5b816915690f8e1fd83cb079e368c2528cc91af2424c0d094d720b61c6c16f919f1d42470219dc4550f9651a447f88990456013c03d83e314c20cec19a81ec88ab013c211c3cd02090f8e1e786eb02a2134219dc7cb071e0ed450541ed871e282a0d9ca130a0601ea0d8c1b100f613fc51841b1809e0e54b7d967913f901ee02781b100f60e544d441058ace112a03dc04f00f6545c514408186724a5a03dc1ed0676013c03d882f1126020422a96fb0f9a5322040c10508461f3419c83b480f701ec02781ed02c6108c37583cf06722eec09484d10aba28c203dc04f03da1bac0b181b10dea134c3b583cf0b061f2c11381b301d214341fd807b08aa062c0c3812909a214e4af188f711ae24eca3293f70e421c9425480550b9e0f8c36989331016020222ac33908470e2c50541b383da0cec02782270f96058c2bb84230252455c0d981ab2c39108e11386eb02c615dc1e784d10a72578c21181b391e625cc22a81b30ffa032c06489e52d1627520d9c1b30702277222ac39f074a5a644ea44238f96058c21191e5073e0e841d2969914160ddc52544238dd60f3c26885672d7625da1f1c5cf115a23f20f6c163067606c4269804f2a2e00bc00e96dd02b227640f68a6912fa0f8c535850d0f965b1c8f241ed83620cec00e802f02b2276437a816304360f8c269850d14d61b043e589612dba013c3b583c12d5e298c22a81ed0a5e201c06081310256154c35185cf14d21b4c7f791e487c7013c1e7855d09a213ec3618a5f07c625f49c88a6087c7108c531968b2d4e291c1318a6e867706c4027845913520f8c0b1804f08b215ac269852f14d6159427d8a5f067650dc4be954b090a29bc3938a628677297c415883110662354483894106765a9c53787c92c5114be0b183cf0f96089c403947b0d86511222cc56b079e1bacb4a43e3872226ba0d8c9a502c60cdc37a804f0362282c3e682af044a1f3419b83cf076a21244498897025224ec47d87210d86134429c856b0aba4bec4f542638f923afa0f6c3cf0f96089c90681870d8620bc26888f70a72578a0f2c3cd2d6106c61c7804e820b086c1118972809f291449f81e504fe06c427784ff1462013c377810515b61bfc540853715c614ec13192cd1415041637784ef0dea1bdc53c810511fe22640f68a0b04c70d2496d936c83db0cd497c404f927e06c427f850314621f140278263128223ec082c7c52aee1614a218a0b053e5a72027c1e5036213bc27f850314621f1456d8ab1009e19b406988c2809f013c0f281b109fe140c5188ab10b8a16cc376810511f2241c40d896d07c61f142b983c1159207b44cd86c9045614bc5788459158114de1e683cf0a6e5a0c546858b13dd14be93183a50cca49f43b09497108e525407794bf0c7e184c3068749255d) (ReplayFast.packedGroup 6 0x1ec43d1874484a3091412848af915e55fa4e2c5fd2c1d1b5e19a95831261007600e86d68dc700743714709803a1c220e0c01d0381270e00e962a937f00749e849bd803a57c24dcc01d2c4926de00e9382936b00749e44677803a19da43ec01d10f926c600e9476836f00740db49af803a517a0a3c01d028d26b600e94268cf3007433c49ab803a4fa24d4c01d258d269e00e9272934b007492d49a1803a479a4cfc01d23d100c600e80308b9300742e4487b8c2e5212182c893111e21ec44183049337058c9c949998eea19624cac6a312a653543674993849e093417090a0931f0e1c153498d92f60e1c4c149898dfa50ca4c3c16312ed25fe04d839a92fb1504a96497989de1c4a4b7c0d904fe093c12685bd12dd25de11295dc92e70ee41aa496f863654cc10287a906e925b6a05835c92d30824b6b48078442201a4b3c2290769242e29e890a92c71994b7649618f923be24aec75d2b1524fe1168fa4855f1f3415742bf837e0afa46cc0472d7d23563e9957691870484719434986924f02458c5d30b4522b61168b04802305b4008485d890643aa419c7d32bd5037600e827f01b20372418c2212181201e3e293e4900b0cac8f747f584961fd2157c339055d1fbe3e38e5a8fc30ccc97140058bb200121d1c2491de1053e1d1814e8ecb1f34a8a4761866e48223a5c0db10b900b6127824d02c2058c4ff940b1441006e016801b09fe056239ac23b0b291c9e16b93d68dff14fca1a46c98e8e1d343a7954c8607223c9318897074a032411487ff060607e21b5c7c72c0e392c4b8427986d209e41b546c1864627fa334c48f2c1117c602094c084f309e42f840d981b228b44f9829712ea08ac334934f140d1a9e4d192c513fd19a614a89f28c871f7467946138fae1a72306c229005d15b6065933a81b327cc50b856d01b2582c3d193508adb27cc14a856c8b7708a4ab3456d942e18344f985bb049e0934309940b09fe13f44f98a170b761834244856d0c2b28d450e8975141e268c51d84051441184e24484ff146a25d45038a0f134627fc3e88eb28c1b285c2e2c55b089917062a5843e8b77093433a87e3091e0a4c0ff93408b67171c2da96c88b0b08a4afe456d81ca19fcb0545658c86193c34445558a7e5b82182c9b50609154e127854f82a20be20f7c1c703dd14de3e6933a8a5f0884920451f803a57c49424519843651d42a0888911f64ea226fc3dd117e235422d87991f0d0a16142946c857f0afc1ba40bd8f9602f2255c4e126b5126639587350f79124e6aa8c070a7e3532243d35b1d4a4db2236c67505ed108e022842288b31c0c3034455808a0424211cd2107ad0f8e00e87630eca4f221e7c63f079700ec4ad429d8442087c10e8b3283df093c3b38374818705d4388929e81272ec41d8402f8fa254ba015c225263a2eea012c5db07ad00760f78093005e030c1fd802b004a00742828096805f00bc01583cb00ee33243a1845507fe457a049c02b09fa00ac04985011551024e14e83cf012600bc01587cf0a02141455189b102c65bf49ca829f08d90f3e276802a879b1f3ca3e429d83de5a440158501153d07be01584fd146200ac2808a1301261a0c1fd829d09465a2c0f789770126586c11588f9103603c406489f483df0fec015850503dd0d4e200915a853b0f3cb7d41f3850255ac67641dba0820ff481d40c3805e00ac1e58cc90e863f92049c3cd004a024c00e8a391402076c4bb83e3012a284c01580c3134a07cc51883cf14160d4c22c40c3805e0584a1b82231062206c078924901865a1c50f41db80560a744fa8501079600ac012801d1426121c04b81db093233243a1842283b7284c24389a502c200bc518939303b5121e1e58e11143e19b401584f9273628921e6c02b0a0a0f321e7c02f16810f36015850103de5b040158093079628e4708829d143e28044fa966709da28920f7c46d1349024e01583cd068e0d2c04983cb079e51641f1873b0e8607bc51c801d004a025c4fe82a31416089401783cb090e224c417846d031606240b18aa31f720b8409a446d88da284a243ca0b044a00bc1d8446d80fe25da1e6ca3901260a8c015846d03da4b6cb4583cb079e51641e64459805e0f2c7ef84591fc111b61e583cf28b20834b4383cd87c60f3222cc3fd1fca1a647f443cda55600bc1e589a512ee284cb6183cc88ab00bc1e5916a884700bc7f243cd80fe3f821e0cfe107fa3fa2152c3ff080645ba0f9c50b005500be01781ef934a024e282802a805f07bc0f983250056171401785bb01260b241e0870708465a64a994093854a024c1e696fa854b0f8c0498325054a282c211c225269e28c2152c5b30b760ebc152863300561c1c2dd969914161f843a282ef2a65024e015850101250f8e280802a879b0cb450043c193fa0ca4500409387820f8c50585b30b760a843198025003a05e404983cb079a25dc50989f51472088c03f8cc9019203c440d88f92c3628c42c7844b14350f8e1e092db064a00ac1d7832d054e5c044bb8a1313ea2804269807f03da0834b438a1f2d864dfc98a889a87835a2cb4c832d143e5c044bb8a1307ba01fc5fa829914710d96aca946c8677100c8974285a3d6226a109c39f035653b20f9c37d2dbe0ccc4fe41ed8e0e0c820f2c03b1ec106ce3a587490b5506c63e58584835f1fbc0414103844a)))) (q (q (ReplayFast.packedGroup 6 0x14fc60846c98d92305429d8c0e8d9314f42a08d6a8d8f15ec2be80ab815633aa360c57b0afa2f0235acf7b05c23a02353c68f1cb2388c16b8e2e8d1f1ad477b82d51d2d19b60298055010918560838ee28bdf32d43658cb28b8f173c2e98e968b6b1a8c3528f270b672e3c77145638ace1b8495c456186420c8c1a282c88a43149caff4517866e4c0a28ac7c5272d051e37286db0b91037e06f80e3028d03662ed877517860f62055cce519cd008e42595a88037008c4fc801b07260e541c389cf1482281c7258897111a285c0558475088e10742169357144d02ae4ba802313f20e4c4e7839514820e1c5038e4b112e285c40e88fb0036036413f9433113628b405584770a162764b1a82a6860757bc19140ab92ea283c03f89a28047008c05583250542281c1938333060502ae011801b01560a84503839912ea29041148931112e23ec50b84790ac628b42b493ed089210b45134421a03e411416b90328157008c34180ab0036113c1508a0712ea273c11483b1112e223c448888d110624142108a0303de0e145138a411b4a15549ab853f27421b34a8591f72459108611480d90192273c16683a5049e09341b081a907361f5c21089ff281628842bb81f902b60c8c95c8567142d12b61709074884306a4155942506d21d1c3c5856712ba2aea20fc75d24490e8e446935686d7203ca604303849e0934353424382c6212209bc1ab0dfd03be3ef94668157008c150801b004619cc16685c70b6a03bc3768789142e11e430980ab13b103be00d802312ea281c33985bd0fba03bc3e98a2d0906141cb34869c81df0b3450382292c0e225c44888fb120a03bc3708a4081df281c361876b01de280c2d9874f145a1deca378539144e285c2168479089103be0f78383144e15544e740238046290400d80d904fe285c15393e1071a0de451680ef139d04be3e7868e81574cdc00d40a98192276a011c0d904fe04da00dc01b025e02aca4d95970036008c0558303025e08ac06c8665266624f4054931f01b20dac20f8421078e032412183a324f2276c511885911e600d402a85cd0bd6237c32d9233122a1d440d684ad0a410e8e06c836b045614f428a8517074651ac40d88f927d50e8e1e3822b01b203243e785730cca0e943b893eb265e1734479803500aa498c441884727c609e4144436b884208ac06487cf0cca49f49c4886b24c623ec40e8921137603c4a4b868f006a1734a7240a98156006c0118303266604bc06c87cf0cca0dac435892924fa525c34785cd01510c0e565838f152502ae011899d01560e3c4c140ab804626744c5812f01b2006c33292cd267208b49928897111e22544639263120e4efc5f189630b9a0e644b8853d01533a7490091fa804704bc011959713060e344b880a9131a162c4c04023803604bc06c866504560c0c98f80ab00460e8c549402381b20324055854113b61994a1988f324c60a24029888304561f3c47d81cb0ca215cc1d28da9078a0e8c3648901004606a413c43a386f20e1c4fc80ef8b16280a055c0d90cca03243e783a30ac24d0c06c80c90cca08ac2b0886b051249f432786510f9e15cc05588c9103e03c4077805312be17ba055c0d9019219942b0886b051249f432786510f9e15cc1d28243266624f41e380ab00be185420085ef28d6288c40b853b0ede211c9d986fb0df222ba30ac22b266117be44480d9074a090c01a93e329821d3c4078901035a09e22b0c64f045623ec40e88c728de03c407780352666028439943a393c60e34549436b91f6586a181d597025d04de1c782a6825f006c3418a2d09fe13ec27e84e90c29008e115857301b203241d2896515262a1433681ef070a0df454a8a9b004606ac29e94330f8a1b247659571285e23cc291966d0c7a211c36686c71326108409b812f0bde3a12054c1ef132214f40d58379070a0df44c1899d12f61f4c133942f05be59b200dc0a90542006c5169597140d02a600d80a913da0c0c1c68a968607565c57340a980362b9c0548af3071e565c54b40a98a824b3454b838706f229b42c58a8a8037006c56383030152036413f898e8153265c5368af301b219b44b583a5048613f427f84e915de27040548ad68607006c56389e713da0e141ca838f151629b454b81a909fe265c4f6821d01b219b44e083330126332c44b881d118e3aac44d937f02c6058403f88ae8037279c00d838501b225d406483a5139e2874501821d0cda06a450b848f0ac24f7c22489a3083a00b4076401b92ea279c1d1801b06fa03641d2824f049a281c5208a03139e287411487c706d606a43a785790cda225c4478eab108e056c37783030d810e8e1c3801b803627e2011c0d90cda15e44eb821d14e20e941cd8a5b06c207bc3e38e4b14ce225c44788910e9a14fc9d0888d118e498c42389050ef617549ab937f17c617bc35083a28037171c2da96c9049e008c2de801b1a8a123c24a83f5050233bc34c8ced07fa2a724f3c39907260e3450b80d909fe158c4e0899715e629b454b80c90f8e0ccc99d807f09f62aaa4f2c559037a277a315c0711b21189631586250b91183619a860c93c326ac0f149df8462078a4eec25b254a17ec0a145578afa155c39492b90f79148e0d582210a45276e115930084a7177416e825304e927662de85b50c6927561b8839a93a724d4302934c9397) (ReplayFast.packedGroup 6 0x14e4068810d0ba2053c6f4817d0252046c2688b8f1b9105f6026805f00ea096c04280d1021a053c0078db4829f017c03a85d107a2227c4558051009a03342bd857f029e2c0c0cd850d0e2a27220a7c0750ba20f4445388550a7204a42688b8f029e3bdcaf38e64829f01d4026825b010a17441e8889d007601541e2824b020e1fac08d8edd013e387a08dc3d11146240c453882905b21a9447286d303961dac39f410d80be01d4026825b010a03440668f3b1ba201547378075021a0b840078e06821b00e4028857b0afe095c9dc88530e2a202c921850c81a310041fe8dd080bf013406681110a7215fc2be85810e863e9c35a8d9b2c5e134425f802700bd033612d87bb0f5a1e944ee9669028501362bd857f02360854026873b01a101360268dbd1cba085408d857b0afe133c261873b0a1a388c7378e8102f2011408480cd119201d2066ce6f078639746de8053048e044429c857d0b020dec73983ff07a622743f5962f0c6e027402fc43f0d32110a026c21502360c94122804d00ea0dec0be810d08aa133c261840b1c6e3a9c78a8dd11e4e05e4021810900be0f146df8803101222a442b87eb104a491c052957f019a04ec6ac81cf03a60b540a74455809a185403a410d809a01d430a804d00ea08540868179081504364c9817d0236013403a8739042a0c942ef86c3099e130c0868ead1c5211540eb8df8821b177c1e888a7105222744548047078609142bd85710afa491c05294811b3236e46ee87b70212135c0e581cf03a62d74400893b0e4604324c9c17d042a013403a837b1d5218542058dd502f252021bdc57f0b0207120bec11b009a01d41bd84c30bf25b3c7938f150a2205f23dbcdb9138e37721bdc11b0f6e264c10a8b8b0236130c1bd8f429327130c7ab47b7809a01d430a85f90236133c1e4824506f63aa471d8f151baa3b3c02980430212177c97a889d0fd6027c704437b809a01d410a861502361ce47988f2107fe376a0bec57f0afa160464b83dd1941013602689930ba6046c0be82150af615fc261873b0a1a05e40d0837b2902377422a81d71b690dee2bd82150afe046c39d850d034205e4261804d1326010c0be8f271ba2042402980831012209409d82eb83ae381a026c9930ba6046c10a857b0afe15f42c084c30e7614340bc81a11d72013479387b71ba2042417586b7080252d478a83f107e62e2c2d680211e361bb41bd8511195231c4b3c8cac809b174c0be80510afe16041fe92f51d6e100c44e82cd1baa372442b83f30d6e013401096cc932718245da811a821b04346a7498f8a762f9210ac21512bd1ede7378eb91dc50856088848b091a1edc10a83b90e65257e1fd8f21292639f2468c5030fef1ce42cf473f8af615f4249873f0a7a14ec60546cf8e8637da35ac19b0815185620c81a1081516862be857f0d4e549c35a8e46881715ec2bf87430a19046e30a85a1023617e47a8411b8b42185408d85f91e29046e2d0861502361dd42fc8f4e8237046c2ee92f51146240c2d086150a721bec20586cf09a117e62bf8581081a0712205c1110a7215fc2c08b8f1dce17e41f8840b08991bee2ee82d72b65168608d85a10c2a14e41e286fb0fee17743678e371c52134497a85f3094e2e3c46886a51c5d1b3e3a181110a7215ec2bf86ce91a31774122889d1146211448186d305ae263c31f8ec08fef18542d0811b1cb23cec2bd857f0e86066c28683fb29251bee30a85a10a7204442bd857f0fee1bec72c47f78c2a168408885390af615fc3ba8e570df71d0c367c19b0a1a104c22643c79e761dd479a411b8b4218541928e971cba3a4471185d50236091c4c887f71cf223441e3883f108a229449686cf0e2a39bc2bd857f07a20fec37d850c8fef3a5c7488775023617543fb89931ce51fde4c8824712bd168630a87f71d2e397474885d5048e1dd44c889810b4239e44c98e7312bf0f144af4993881a2e2a2d0ce971302091c748841d11a216824c0c6a30d4a260474048d1822214e42bf85810bca17cc73983f10816110a2d0c3c713223a5c2ea883f108a234449685a112aa3a045c7868e932318fc73047f78fee17642ee8f8e8fef010c09487f6931f15fc2be8ef52a4e3de23fbc53909a22e3c3538eb704b23cec79a8ee310a21dd435287f6931b4e2ca7a411b8d3e1a8c08d8e808c2b01d42e385391306262c79d8e07001e075c09482e109a20c1c5c786149317260c03a85c71705260e29c8e971cde37d40078129124a13444c0cb8f1cc925ee280850306b925d630b8bea92e3529c1ab496b8ba2011491549659b92146c771495f8be648ca494d21f008a2e5a464c40329011cce14982a680bb01d40a1805d0a351bfea938f048d9b176c97292f48487089412146c7845a1bd436b46c1833619163a1835e8223257c2be86c1071a0e6437f8b4111921b041cc86c70afa257c1c686ff02220ccc28286448d83044429c87ad0f4a24a4366411192be15ec2be87330d9a0e3c424811112be2324b3c86c08e67257c464857d071a0e6437f86c72cf21cca4afc57b191d24a6370878a91930e541c986cc8df71bec7114849aaca2fea1b1c3631a3a2e4c19b8cd28edf38c43a18b028ea3014c0424733a8c235da37fcd170a76347a37dc19b1cd11b96a0292508db7058ca3e46458c8a2eaa366c57b0afa1b263648d711ace)) (q (ReplayFast.packedGroup 6 0x25ac44f88ab022214341fd94931cd1044638a8501009a3bf406c807500a227246e694b3078d0176026811100ba036403a81550ba6010c5aa8efc82ab044402680d9001e3802088c0d902222ed402687b304220364088814304b60c8403a805d0ba6168c16d94b510a6040441384d50a3a1adc35a411181b201d402e85d30a7204440aa812905b63ae42688eb70b650556088805d01b22c0c007815505ba387a0aac0d900ea017408887b3009a1e943a285d30af615f475b8f3b0e3631140a8815516b62f1c29e8bcc8223013470080d900ea01742e9804d1dfa4bd44538829001e01342bf857d03ae00f409d842302121bfc76f405d9cde0174022811080bb036403a85d100ba48ac4518903041636f45f88e7307fa110c0a184cf02cd110e0268e6901b201d43d2857b0f6615f43a28e970e3626046a78d530a764762211c04d020e04fc16882d91e210f1e5f88efe842b0b6496f420b87f60364088812902ce050c4c14167809a39a402e8dbd01b201d42e8922b113e22ac4538829113a215c028861f0e361dcc74b8e73098655fc195859a822303640078df480bb0444737803b00b9044606c820b02ce0fec0888b030072017410a805329061ab210ac0a302860154a418f3a80bb036403a820b02ce0fec028805d0a3620e4a4088a70e360852105c16707f6036403a804d04163bf20b3c0d900ea01340b38efd0806082e28d803b2902229c1058c1e82cf03640888b030af6046c2bf850d02a2133c03a805102ce0f1c38d82dd107239ba1e3c0d902222c0c26780751e76100c28d803b2902229c10ac8e7041720346df416781b201d4622871b1e763a5c20195be8237036402687a50f66133c3a2411181b201343d287b30252044410581670236130c3a24167825204441058b8f01b201d402683fb02ce3bf476f85d1020e108c0eb8e0082cf0fec094811104162e3c01b807701b201d40b38809101a20944538965020e0b4409f4167806e020c0b38750823704a408d420b809a0364aa18f0500ba3c9a088c203042201dc02681290346036429c857b04161ecc2be8215023657dc088421581b204a402684a72a86050c1fd821529023bf210ac0d900ea04a4253954302124e3402e8e6e8237080c1088077009a068c2bd857f0a1904460f18b5281b3046c06c84cf02223cec0268efd042a0b7473742158222374406c84cf1e76131479382151cde00e474c42158222036426783c6822303640888214856b05e4391850c84bf49bc1804215ad9e08546de85db2d9e110c2bd858100aa0ffca6e80e91cfa104c84c4215ad9e03642678e9682370364088c1110a72066490580fb089903660268539042a13445c7873f01b2046c347825f1e223b7c4928e0084bf046c0228211009a1ecc5c7831f261a106412f8ef71d7a0bf415a83d91f1d0ad6083857f0afa2274453926f10520ad409f869f02f2578425f425f971e10642bf857d0bb6487c45189030f5a040425f85b90d3e16c412f47ad8f5a487c4538829008a05040eb8dfc8f5b487c44e926f020e1eb208dc211009a1ecc5c7831f261a10647188e591c5e38a42ed82d305fa046c97a8e2282371a942bf857d113a228c93789030fe21b4408087151b3612fa06cc73f0422013429c821509a22e3c22182030346115408d8e311cb238bc35282d301b2395a08dcb8f009a1edc6e68f111dbe0ffc2ed811b08263c0a3dbcb8f0f6e0b7c1688ef68f6f2e3c2bd857f0afa1edc0808107097e372477b869f07fe06042ed921f25de228c0e5890326a62d4a3dbc7b70f7649bc3d68de91f1e0ffc0c095aa8f77208444e813f243e06046f447b79b923bdc0c089288f5b1a947a285db243e24a44518331199d1cfe108804d0f6614e410a84d1171e0c7c77e8e371e763b8c16f81070d4a1eb43db8dd1030204fc41389330e7d1ede3528107009a3bf416f930d1d4e0bf43f8926f125a1cfe4aa8f34842b085439f87ad9c6e010c737473f808201146f7445588aa011401d8db888ab38dc01b8dd0842b115473784551c6e130c7938109009a3bf439b84430af615fc16d82150a1a05e4329cd59104a2144a44421585b60fec20c8dd10302085222ac6531dae115235acd590202147417782c688ab1cdc261857b0afe3a0471181090d6a14340bc813f104a228c22a46b5809a39a41fd841907a636f4453818129f9194e39b85e1009a0b3435a8e691c460b4473283e90ed63a442eb899107b2228442f86530d0618dc391c4131cf91ad616687370bc201342ef92f51142217c35a82db05aa3b7c1f4876b1e1e599476246b5859a1cdc2f0804d1c620b3c71783e90ed6395cb328e2c8b373a04a708e2288ab48ac1ec85df1d21110e2fc8e730bf23c540268eff0bbe011c91588a710aa168c75b8e3b05ba133c7a8437b85fa0c0210acd591046059a0e9c2cf2b7d073e07d841682fb0a8c04c41598bbe0b6c75b414f96d20ccc634410d80920562042c5fb0c65017e281859e809b021402f804d04b623440a14085822214e4226808500be14e42688b8f094e140c2808413160616841dc835d13060bec76b80431e76166c77140d1973210fa066c30906b50216267812900be0214209800f1316381a042c95f00bf013408885390afe15f42c080cd00be06845de91d12bc2134425f85bf087e112a02fc04d04b6017c03a8085019a) (q (ReplayFast.packedGroup 6 0x13040bc8142827f028c2bd857f0a1a06640078e15099613040bc80a3027e0844581413f82ce0134101813f1d2d0146282805d0e2a059c026800f1c2a1e943d980510e8a133426081cf1c8e396435195cd1bdd073e0b380a3009a0ad4ad686a3039e3d9215ac0a3039e3dba028c3250e2a059c0518077001e38542bd857f0e86133403a8b0300a2174402283d7113e22ac30c82b5069e0d1c1758ba51a1a2a643e883b5112e352c0b1935485d7028c03b800f04ce1f3c5c8941319ed0ad60518077009a15ec2bf8cdf19c23d4c5bf42118d325132101c2eb02cd0606033936682cf39bc7908e070146105402e8f3b009a003c70a857b0b0217740b3849d094611043418f1b1e6a48bc91e922c82cf3c8407d80a2823748bc01f94c4822316e42d886328147028c6da80a31ba2046c0b3805d1bd21774088804d078e379a08dc0a302ce011c6e84111801e3854265800f1c2a13340518dd102ce37a41fd811b064a01340078e15042215ec2bf82030346143426087151bba1a8c36640a382ce046c192804d001e385410887a50af615fc10187b30072017405183fb099a13040d1850d0e2a1d142fc81110bba3ac42da86a307fe3d0a051c05d0236059c026800f1c2a1334adf8e371e76060408d8167009a56fc2ee9483042a015405141679b7a046c15a816703021c540268e6f084601d42fc87371ce63a5c1ff89812b590ad60078e15056a133471142b59b7a046c192804d001e3854108857b0afe080c0948181034601742868e9709820fec737813fa56e3a0208dc13f1cde04fc6de811b009a0ad438a87430e7601d474b8403130256d215ac13f1b7a37d421480750bf239cc1ff80d91c4601340078e150af615fc26584c11d2e3a042ed82b525d910a606c8e23078600d40078e150cda100c2e884c107ae3a0444e81091e56398209fc11b085204fc22180d905d6003c70a857b0afe0fec20183ff0a1a01d426584c102f217e40888f43124e38ea221c039009a1c543a1807500a2100c9dc413f827e036471b413f8852110c7038f35009a48bc4298813104e176401c800f1c2a130479383c90212115478d93af2a1a01e409f4455801e38542208f20888701340078e150af615f426584c11c0e3cd479d91ad1e4e48bc2da810910a23c1c4818512885337446da804d131a38646f34423809a003c70a8e6f0ba2100c9768e81098e2e3c74b820b1cc9102e026800f1c2a4bb47b284c7171e3dbc1058ee887a3213445594f2878f57941eb430787720d720b2c5b10c61046e10882031b9a046c09481a3060e0fec0078e1509960592183ce691dfa0bae02695be842b00e44a3420b8bb608520b2cf11009a003c70a87a50af615fc3d984c1099a14347828e310e2a1d143518efd0bf256b41ff8efe828701347218f6f1eca4adc7904117843648e2070c6a315bd03369b38299257d015e37e852e809b003c70a84cd00ba050c02b804d1c46033438a874300ea171c2808e7d1cde01440078e150af6160402286ab07fa229c44f88151156186434184a32a1e03a42208df52a1a39e2066c04d028605940268dbd019a388c0a182cd0772045c070817906bd045e01b880d114e3a441ec8e6e81c3015c0268e231b7a00dc02a83fb0105033602e85a1009a388c0848e9700ae0f240a1857b0afe14340d084551cde36f42ed805507fe0f5c44e8e611e5637d2026c05700ba1a9c0a1804d059a03841708b030ede185418382eb07fe033408b840a819b0174070814305c22c0c17585dd0c2a115402b830707fe0f5c44e8857009a1dbc35382cd0a06033471485f328720bec26d411782f2082c2148e2881c3017402b83db02860bac07086150222524a070c2eb00ea015c1fe949280af050c166857f0b02045c1e380e10bf21dcc02b8075060e0144175851b0806082c44e889f02f2215c455950313920ee417d94b8822f01742d083c91d2e260473981170bf21dcc03a8dbd0b8e0f4444e851b1cdd0f460288247108a264474843c780ba38ec1708f50860f01746f482e11b710bae02e8f3b05c238da105c03928c6499c1054275aa22187a105c03900a6020a0b3c0d91c45050e026805d1e2239a4170811b81b238c200ac015282104466f48f3b07fe3d42026c00f1c2a0174266804c81b3003c2668e1480bb003c2658e14809b013474b82df1c45013616d82dd1cb1003e08884cf0222046c06c805d02f201d42bd857f0b8e131428683fb02ce003c0268e6f1d023a5c35192e0809b003c0b3805d02f215ec088811b0afe14341fd84c501b201d42e380511d6e3cec793871b0d46050c30f400f82220364094800f009a38020b3c0d9022204a4007804d1c0201740bc857b0222046c2bf850d07f6036403a85c700a20cdc30f8911114a0f4473782dd1e75050e06c80750b8e244448788a512060f4413a8f3a8223050caa18b8f094e03643d9804d0f4a1d1408880750b420be42e38c450e363a5c75b8f3a8287017406c8b030222060403a84c302860ca419881670ee6082c7378f270ba6042417583068417036403a85d112d63adc44f8e751ce5059e06c80751ba236f42e88eb68287044406c807502860174581818102ce25ac44e88a710ae2154abf88b11ce61dcc6de41679cde37442e985a30ee6212cb698f1482ab140449b411180ba05e42bd857f01b22c0c03a804d1dfa) (ReplayFast.packedGroup 6 0x8f66448c830a822f7207fc23d01fd070e04b81c30d7902c610280b1134128868178301205521b62678dea84630eac4d0803100a2048419140d781a621b206ac23124c2563c7d480ff01ae0352438c87104ad287e0b08976943b2dcc639832d18a925567d4926124d625520bbc1ab02ed286e0d08744904b0ae44124a138a7a34f2505c047203d280e0229018940332546358c9316d632343e094f0810334e46a08ba11a12058c04049338cea576a15dd67318d5049e15d8126840710a41018119126527fe370961693fb2fac5ec832f17b527d63d387b90d3927ce3d0951a8187030c28649f1840a0c3c1ae823712590fa617783e893df42cc8318f45214d27b68d891a107fa47124f5c35d12ca239a4f4d2bb06012496492802493cf0eac2e487bb040654ca4f1cce704ce334a05ed2f929c602f24f0cc6913bb565c64149db987231a41938c4c93b330fc61a8c212cce30f24ebccb52b2e31e24e4cc8f2b2e31aa272c00f09ca01424e3c6d522420baa4e2c35f0ea127065a48bdb1efa2f9a4ddccd32b2e339a4dcc60507e23684a3849b596c22d9c19a8b769363316c63c832f197526b669e92cd1a1126ae5b58c8f1926536c63549a79a821b2c6a147138bee1c4a369cd09168234f2353c6d30d4e0b7484e499d840626d24ccc7bb26f5139e93f937909cd1fc6593807f190d19361e387f0841f19342e442018402083c0d1499798c61d3c65a499384060be24c8c7cb0f82364a4c6c5db0bbe563488044238bc21e0421142818bc20f1c376418d99de0a041ff818c81ab03544d647638752017405187628e13193438449658f5225924c5c2f306b1260e8b38feb07fe45c24c0d15f0e36468a4b5d08122ee45fc8af921f261253420c5cd2d2aae062c41788f7248a2ffa4b2c64d0f75257e3b39016837f06fc028811d06e9255600783f8907b04cc41e49479a2233443658d0e926727943b4492f801e0fda496c05904d91e1e3c1878692531eec02e49118f520dbc18f42d9a1ae42d416c9066900320047cd840320a9243e00783f291cf0c8419188e585ce0d7a464cc69191259d464148b198d22d0464148418faa0a42411c82315f520961a2937a90470cb458a4821865a316a405c14104e52026110821d16452006823904d08023e623b1c7630b911c36763870d0b911fee1138afc8fe3102c26847eb803a272a3c3c78700b90fd626383f48f7b1ef48478faf07fe425a3dec7bd08060ff47d647bd9f56100484447bb8e1e1c2c2e447b78c9601723d9d2f322a91eb60e380508f4b431c86983fd21911df6828904907fa41623b9c281031a100c676476f89f61fa2398c7310e8201723adcf9720720ffc81d4751a69a143239fd12d22651ce68dc8f831ff20ff4801433b9f921ce419d8fca8e730ff41ff8fce8e5f1f740a389b90e891ca60c7819500a11c8eae190408dff1c6c2e792928dfb180cb5146d58f521e7c3a246d38d4e41b20bbc17700a11b464dc811689cb13941f946cd8ba23d2235ec191033a014235cd2991bad1ad611886b18376078a356c66326511a9e16d82df21ed1a7e1b681c88d1f375c795880e8cdb080c163411b813e046a317c52d0c57192c21f46198e720bd426d461585420d5a2fcc5050131171e61f8c3d186a30e46208791162516d63ae81c88b671dd44cc94d50da90f8e1d483e300b9168e0e08435016116862d082db059e41ea2d0d08105aa44ea2cdd0f103ae408a2c0d01f21a2075c833457f8a0a18da2bec5410a7630120e1c1c3037e00c22bdd5a12865049e0b68126895707fc9c343c5875605ac028414b868a052a1bdc4b70aa251e215bc5df25e9082e20484aa820f0b4c1bd405980de01ac02840258bb6010435283c5020e487c10582d9004a2274451821b24e2073493789031e8a0adc36981610e9e1f043be9549120a3cac02c88408ae30b647a2402591ca4a04012411580920452299c74f24a5147e21d84390c9614ca28ec1211361144e8ef8c3529423112007c00f0c55135600793e6898f003c4e244b5801e2782259c00f0a3d1266007849888ab003cb164115801e0452229c00f0ff5064e00781928887003c7354061801e0182214c00f182d108e007862e8817003c35c43c7801e1ac2175c00f2c210ad6007931a8523003cb1840d7801e035a10bc00f1b61084600792848407003c9de411f801e047a0e7c00f135506ae00792a082cf003c1484143801e1d6a0a0c00f254904fe007872e822f003c4d340d9801e1ca2051c00f249d01d6007892e80bb003c3de4051801e085a001c00b000602ea026c03f007a419a007c05d02ce01441fd80750b0215fc051952107fa174406c8b03008a01dc026800f1c2a132c260896b1ea23d0c44e88a711461a8c08488cb1052240cb26892926b2486c08b86d080bb03642bf805107f6059c026800f1c2a15ec09f8e4300ba01147b784c11eca1a8c0a0850d0e2a1af473e4141827e0364721800f1c2a13047b2805d1ede05e44938e7c827f01441fd80a30af6160434c8aae80a3059c02880a3083201d42e88773082a3cfc6d58077009a003c70a8571099a390c022840b099613041eb8f6f1eca227445388a30d46042445488cb1052240c25984b502825934ad884d70356086c0c5882b11be1ff49ab805908a623f2028c0a3001e38542bd857f00a204fc28681990996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc249b585e5221e15c48cd91a1224a422c8d190db07921a8c26c88f084630a6406e418b9ade55a453640dd883213ec1ca8501081e037400682a7288e0c9403b8393152d037600682a70a020d7406e83950a021fa4207800d054e511c13f835d05f60b3454a83fb05ce0df42268a89088e135426087b700660c442b8919b228a442486d811304c1037654f8a950036012495e82e9134203749d5400d801a266a08fcaf721bd02ae05589e2805b0c2c56c8050801b1dbc046808901f203d4192850106ba00340ba8ae1005a014408f8a24801b14041928395001a009603b8a00801b13ec22685390832178c36f8393072a0df414b850106ba0bec17982e7059a023404480f901ea0a8c074840f07f60c9403b802d0fd2154426086fd134608c4018810113d600943dd863b0019009636f8aaf04ca56fc5789129013e4132006c18b004a010cadf8aef15e2213c003800d10be195c827868f22550096012891721ba436487290b709ae21d2132c6df0c162abcadf8aef15e2212c003885724de09948818d69144127ae55789eb008656fc55649eb955e010c6f193b893471b7c04e8af1155d062e0c58ab117951dbe3b7899b8a020d7a016c077140e268c01689768edf14041ae82e701ea023404480f905460a5c1be83950832111c57a85e3142e01444cd81c10ede1bf24cdc35d133627aa581c5dd239d2bde8d382d7228d2bd650b80b08a471d342914af386160db40284aaf8dbe42b4811809f2046436c55793fa95e3010c57795bf1096214c93788130176412c180903495df010c12c4aeda4fe131a473c9f311cd2bae3c0821692cb1ec44b24ae98b5a4ba2573cc45186a0cc45b04ae5859254ec21446fd8dfa4dacaed927f00b9048608e812095c728ec4d18339140d2b8620794588c0f19c43034abf957e2d9a56ec65516d5116622c8b72864f2d8c1938b668f6b1ed43d3874495b704cc4184ad986da077c1cd445988b22d2256bcc39066e2da256ad08321a60b5489f445996c22d942c58b7884d709ac22c42758ba609d2568c7b7086d2b3640a8ee0959730dc5a08c40959333845a08cd0958f3114b068c38958b31ec648861719252b0e1948c589583369c1cd4abf96822dca526c7d50e89029605294b08fb71f6c52647b78c921eda0c4c13303111ae631f86b8957b468ca4990f6957343343539680936b26d455c8abb867254da55cd53518ed202e148880a95470a441aa4043808e010a494caa318e91aae1d589288ae356fc87b95bf217643cc873906d0d564aec2b84821904231e255acdaf18b919d633a90d295671c3c9b544d5953e2a5420a94e9150e09040e484d4954b2dd45528c748c6716dc2d7863295632d64ab18b9c955f3b5c501c0411405010e01f804320352ab687091490e4e46aa012d0e31d1643b48618e8f2202409c0129070814b48d405245c18b8211320b2c5b902c92aae611832d16bd2aa65b68c51065a31b24bac97517d12a9e33b8470954b0ce465b4aa38c2e31da550d27f0281139e3f484e6831725dc0c58d32953f0064954499b8f620c8a048d2bd012116a66698ce319ce266c5c04091952a012404889b70b5246521f1c7dd07c5148e29e85228ac305ac2b045658f861592109c21f04252a762ec966490f71f2443d49918f9226420a5c16b02952a6e208965c8283096c0a04a998c060172124c03b2cc5084e2ba8212835b09240d647778f921dda4d7d529135d2a5e54b95691aee1f146b74a97aaae29b42978d13265e2cc254ac01724f517062e08446841f0a8c00d820e95273c2c8634a8d868a4db2545c01905691a9e353948a9513111c21f8a878aa21132542c8c305f10abe5b58c6b192632345ef82af18752a0e190874311cd2a066398a7f98820ccc5b94a7d98de0f746364a499a6234bc3e08a4894f7347c2a08bfa94f30c7ca9489a09493555c5cd8d25198634bc6808d2317fa34c437a8163074a292253bcc3b18d60cd46494a75972204cc5fc451996ce31745ed851918f129ce19c8bda94e3570415d4a6f98e632cc19c8b728a5f099c297944e94db357c68c94f1175914be97c90ef112e058c47d8d651ac614bc606414f829e30e2535c7cb1a6920f6aab8b9b1a622ff4694883d1a5d12e628684b928b126dea9489b68fdb40fc88c91850fda458a534c333174d299e8b1916d07fe3f9a2c3cb410b0e23dc479882f117e51545bd93bf1729294e5298a2c94c7323c530cb4118d50486090805094bf34743658d1e83d731dc6258c5d18f207ac61b46759dae4592273c50d0cea1ea4273432f98ba31241978c66904320845bc4a5b843e55cc3f986f518a5296662a8cb5188232cc0f58c6282df0b0c0b782c494931d3c524420f9352083a52bc227172529566378c6d1896599c6134a5393463df4503480596ce51fc5a4470d900a224a33ac70d00b904fe4de813e870319d4ae942cb85f20e041654439815e10e2528c05904e1293e1b782e7085129363ae805c94971c1c7664a498352539a523c7cd07651c263d48708948b19c437141c38752070a48bc5d7122e195a51ed1671dae435251cd0052ced051e3378671028e272a518d551146128d612d826f0283043c0a04a31a6e626a2514cda1145124be263892e94534014a3883f0944f1a7492a8d9e944b02bc018457d8f3e1eac34e4493892615f4605853d1aa1) (ReplayFast.packedGroup 6 0x55d21f1c7dd0ac61d1217cc07f04564bfc8aa420f8e06083a142c6e7017908364118b1882af01fc5b340b1817a189c31087dd0546006c349872d07c60a6414283ab03da279c0b686af0f6e08340ab80b0850b0a8434c82f9064e3c0405e82a1054618b414c8821050a31ea410c0bd0d260a8c00d872d07c60a8417c86270c42045c34c94e907350be615080bd0d260a8c00d872d07c61a641ca82f91e02208415082cd1e0200241e1810f048e28741c995570ec614e422695c68ec71a0c966876327510be605e8693072a0a8434c839305f2571c15d496784564ea217cc2a300361f743968737089a111c26687b7133a0be241ec63f13e11936276864d28351b36366955514d23112402cb1916822c8a3b0cb191646558459447519f2e40e4818803b0a311b36ab78d0e8b0f1b348204353a2ca0d4c7ef457b808233d228cc63f19e902f628c82a1017a1d4449b40bd817a0a64150851905461874286934d1162161c3918393072a275c1518587059a22c43418285147a11e44e0883d089610742bd8761168220143e28c4b00fe504a2bdcb11164615ec58f483d899a11047c8911319ea59ac863476199662dcc64c8c730f9a1c3603f856c817b0a64150851905461a6428684d3017a1c3414240bd8a3214349a68609054202f2386c44d09961334260896a817b31a46418c87017a31321fac57d199249541fa461d8d0656bc41e4587936a161c5918cb316e631cc6208c550f9a259c835870c8b0f26d45a08c7716ce30dc3b08c4a8a330a8428c89b50b0e0fec510868322f643342e9861d1ca2475a28cc58705420fec51089f3072a0e4c1be8a71089a14e4547893714de0c7496682a90a312a3e341883c9443122c4d549c3841a02c2366cf97207200ec366902c8c3b2134455861d0bda441a4c9c1ff1386078a366c5ed20821b3481c488b996a2d0463c483da2f6457c88394d320791eb668c95a51add161e34c858729d213ac15087ad073230ec6358c8d192a324c3638c8e8f5b0e4c2c34763acf631722c3c58709d60a84157858705420e54538458785420a6431486230d2e1a4c34c82a30036161c4da893714de0eac2268395088e14e420e8993259a28822c3c587054218a431186970d261a6430482a3003611349ec8a870a720e6c3b186ef0f5a2fac6598cbb28fe31da3d6d5570f5a222c3f9883d18811eb65b08b7916ee1b5c5b3458787f60b343418a3d0f5a18fc2c3911094db08ac1108af89327113421784cd0996264c2e4498f8a82263a528c2992009292636e86e90b91289e55495bd26fe2aaa512d6ab28d603246164a2197b631e4613857b18d9281e6418c6917ba320429e826694035b5419349f18bb2374c12c49eba16e0b4c87249a393460b741698fb293473f741678fc2930f44dc86382d722d1245e61d8c6117be32542c58c8e89ab135457348e798d230e419a8c86850b323c6358b1d18562dac03f828491cb1b9c193c3271b8d21d66598c73066a31022c3d4930b0e245a3d6ca3d122e2a4a02cc02100b11dbe58d8c6918fa1614642474b828229422b8c6050ae10e8e1d1913a8e4f3154659832b18811c062019492841f1ea4380820e8dfb18fcb35469fa96e2c9a347c05d042e1a02300c727227516a623880e381c64d9a2c3c63f215115c69a683f11b421804190452f8cfe14ba2a4c331189d14be072829280b3007c0e480588a4f1eec18e44e7aa66480a26cc5d10bae462226bc5ed1071135626a8b7706562d8a26ac33715850fde8c690d505c20b5c8428f8522810c9eadd8326874745fc16b90cc861719dc240874a84c301649b342318cca4c7a0e7cad7190d05de7f387751fd5045609082c8801b003408a80fb01d200341d58355059a382c73d8d691da104563dc87a7075a02641538419082a1a72006c1d500190206a3c8ac0805b113422385270c550036016859f001900968d28ed721f10036006802d06be05dc192835d072a0204a05850d0b8a0092040c00d01320a8c016863706be178c1ca839306fa0b3414b80f901ea57848e895df00ee2e7c80289f12bb64dac01980512caa16dc0e48a8908762b1408a81cf09d2152404091c31af236243ba8ed71d7646620e7c5b709cd05de01688e4822b46a476b90fc81bb516c65940ab9a7a099c684402d8e7600b2048caed07ed00b6006809901f203d4af091d12bbe0244016811503ba073a016c00d013213f4048835501f203d4af091d1064a01dc3a084ed005a25741cc817727b235142d4402d89da003404c809106aa03e407a95e123a20c9406e802d073613f4118844d12be3514055423189da14e427e80771a8a062c6788cd7130e2e1a0c5c267186d00b618581770f5a00b206ec355001a026407c80f5064a0e0c0168d4501b900b6918802d09a105de185869f00a1037603b8b61186e261c61f4091801a0d1c192874109fa13b404c80f901ea57840bb91d107260df40e4895d06fa57848e881c9150e0aea006c00d0e76167a006c99b09d6106406e8501001a103c11884fb072a1a0c166832500ee02441be839303162a5c92a87bf0a5e2a3c68e8bfb152233fc02b8d1e81230e541ae89f301222a541fd832500ee11342238a8729d214e4260841d144e3524aab87bf04c20df4473815b041a39c42c3955714920ed4132c977112e2f3c5e283a316ad098636f82fb059a)) (q (ReplayFast.packedGroup 6 0x13eca7495570a020c945438447089a107429c83750a9129162808503054213ec1ca89c714e115262a482672cfe16223fdc22b0ff519b6522866c955b1ec4a05832302e252aa553cbb1169916862d0906d05a242ea54cd16905ae44da52ccfbd20260b5c7ec4a4f8ae615dc2bc8d7a83d707ac289826714b1287ea188d76938f0e341c9835e8cfb09bcae9927f15310fbe1f78aa6815b02b4553426b8cfa09aa410c79f143d1f6e2c188208c4f1a643134795874e1f6a317c0af0c5d080e3d7820284f31e5413c45578faa155a384c7b10e111ed63da89c688471e142114a1f8f56293a50dc7d5143511461968a1e84f7027ca60928f04f5054e00b84508293054c0a4803095574334adf915e94db089c5364aa18b721c2ca994a9796be30c419c8c26930326048cf4a95a0a6417481293b71f3d2a4e09082c28cf741ac536446b87de19ec2354a9186860d7248ed1e3240e2472545d3cd15160b0a547c36d073529a63ef935e94cf006499a4a4b8cb205fe0bf90e50b9e4382522c3a9058527d61cd83a913e9243e5e9890e947b1f64a6343bb87761fa2514c05904e128961fe8fd694433ff480383fd1fe127d602889d500b9279ea058a28938313a4a0d499d991259bc6414999997632cc2a08bea92d748c426849679f7656fc7f9491da00a09b4ae9806b08e5208e3328900904326443e287cf1b2d1a06340805c8bbb39442ee8259197a1bea3a8c3ad0ea10c0e18183568fd719943318c2c8ea30e9c3a8476382c648ec9fb468182821a023afc09f04911d4693082a68d5f0f0c1e4919a86e701441b981148ce32684191465982fe17742e991aa8ca72a84138462da6964fda313c4131f4d14c60de85308c3b0fec2e0c1a10b6b4c4c00645b3869e0d4400645878082408a22bd44723c614ba1a1c345068600321f1c14d2545051613781410ebe05120b6c5ad0b6e16e44718998828b096c087826f04da24b40a0801f004216d209acc372b2e3102080c6fd0675028e09a91bb232e10048d5405780ae141405140578146040411782a10726015c28983ab258a4db4b0287a10f6205141c1842880af028c080814d0202028c1cc85630a7208bcb02838307260a8402b81eb04ce170452c4101814613fc02b816d07c60a8422b83fb0ed60a8c3418101093a161c1ca8a768b0f113c39180bd2506117432c891512364804452950b1fc645d428d915c8203015c0b683e301460a8422b83fb02f211e42c38395070a144c962936d0ae21aec16488e30f7a3ee408082db0ca5161e3b586830e464a0c32c891d10aa0f84945445787f61f5cad78cc924aa0e542b8851287c705b422b82a107c60e544734457854205b402b80a308ae31ac63d8b410a12323a22bd589151e122c45842bb964e2c541958b1282db028c150816d0576115c11d95c50c3a29da22bc16d05420fd66358c8f192a4dc45ef42bb82da028c15084ff057505b602b829905421a0c31383fb02da161c2d9845708f20fd42b8873906761bf47dc43f593ae144c8ef959913fa0df4acb83f52865115e02b816d01460a8c4f9844d088e33249b68539083a0f6cacc869f13fa26c44b3845711e623fc21688df11324d5c7258c708b67015c0b683fb100218b415184790ae216ca316c0571f39161e02b86270d064a0c2c3928b2cd618fc944462781620a84313862d00ae028c15089f326da140cae84457ab321a7c4fe89b112ce23cc47f88bf1132115c321ce4b18d918b602b82a1151e189e24582008c3b4b1417696048b83163c30e45878e46161a2d9c9b113fa1a7cacc8a2523d650ca02bc69900ad158e11792b303c5135e3e5871c89572bacb3443f594121a0cb3e420198d208f4ae54057814613fc02b40df81be12aa02bc05704020a843418a7707e9015e1668201072a0e4c1be8683142a318464a8a191926323c02b8bde8403113429c82a1099a132c10084d710ea4b343538c3689af080422684cd09960a8426b43f5a2fa445431f83f48403113426680a3040215a454393d909de111c20e853907c6366cb1782a105460b341be876904221c4cb0282190a924b345048a050ec631e22a4cc7318c632a46598b230f9a581c470936e89af1a9c56543f5a19a45f4b35875087c7140c05143c1823210a21a9c54916d50ca615095c0854b0fc41f9820d8b6e53e20b6c3fb0fc6123c223925513e627d41fa87b7003e170205ec353054a0f02051c0bd09fa028a0a3c6eb247d02f605180bd054213ec2748c9318d62dac63d951f191902f605180b1891e1712051c14702da083405880bd0fba0a8c00d80a2850b00840738120841f3154620832916e50836150832682db051c05880bd0fba0a8c00d820d01475b540f6870702da1d145a880a306de2914148420d816202f414282a1041e1c541068a6307c61e0424c4285816202f41518683050a0a8430e848b157e2014458928300fe1c8c7e386fd1f690a166278b6b163a323c64a81610a2a140463d420d841a0022107c2a3003619bc33887ea828f02c405e87dd149602c405e8f4b028d08360878dcb09ae3c220a3c0bd0162083c15082850fba4484151801b028e1a7450e9597189631bc63582a3041a190c23c92d50f222aa2107c2a1016202f43ee82850e8a1b7c2f1820f14c60a8c00d81470fba1a7416687150d06190c23c84411162271c53392830b66) (q (ReplayFast.packedGroup 6 0x5374003824895af01947894ac380ca4d920b7d23128b205ba181c7a10fca0c0a560c4a522f52afe9a6900512692ad662e8b4118c51c7e3e6871e95670a8c9648ab18132015a557c41505692ab60cc81d4953b01fc58e4a9b867620f47dc4a6d94da481a497c4e3125d2a462c4922a951357649154a858ae25162002c005153929c6a6093c52cc90b060e3895f05820142070c3c901c10276151809c94af0454164802700c516ee4ec85ba8a2b1f1452b851494bb23e40f8932c94af07c49904a4189064952516c163286d280e11286f514030ce4a4f49f9844601fc3e683392c464cea26fc0cb2492137c40b49ef844601fc943441188221f3c7fd441199621f246594065854601942088a9b09da18da347c7b70d1d1e8e1d383ab126d0196151841900ca18dc14f84fd1391197e6358b6b066630ea032c2a3083218cc01291d100ca03ec54445c38772003221fc5c3005210fa13ec63f04f916d650089b48173010405c93b080cb106403245898086280a132c29f0019019601285b501f603d423882a32a82044431b955f083a1ee4a2381812b2603e4304807700ca5b540f6815b0cbe04543d183830b120ebc2268539004a4b3427e955714fe09941d84833866625da3d1c7ab0f463a7a2c4c4fd0b120a7c6394589889a14e4ac9829f004a0a8caab88330b1223d492e8c71186e2d9c0278bda8cbf5b54154844d0a72107432f802505460e5415c829f072627bc27e955713f220cc2c488f3110628b49288c70945b340c4a68bf693f334045fe8d29280634c24f7d2cd09fa0bde65a8c6317ce06aeb6d8e4a80cb019402480fb01ea11c415195410bc2044401295e1292203ec07a8471054655042f0863700ca0124226853909fa27ba032c025012e00942da80fb01ea11c43dc80f90356113403282a30c6e13f429c95410bc20444a2382f7099a2a144f7c29f0d4e0094193818b831631024f3d59112c508b61168d19044a2eb2116c22d14ad273e0048dff1cce569c761498da1a25b3c8b1402390ae008a492c9251905115602e830d08a925d601c94cc893b163ca8782a3093925c634c821292df068400649698032008404a406380c6039a487d6cf1fe921f627e84ff06b921ce5ed8ab518f11feea8f8ca48d9340144f3462b899a112a07fc49101fd17f633295468adf1e6493244678bfa119a2b5d0f9080243a22a9c5670a9f041420f862b0f1514b67b9861e8a3b4b34669449b93b622c206ec0dd1161117e18d8ab326f505fe2ec817e8247117c057812312d110ae050842a81bb0374494443592ea2f7211bd1b30745084e2098636841326348d641b794ba55020d1cd552b2e34420a5c0af0875048e296843c811f301cacb8bf8804b048c01280fb011e06dc0ef8a70811f048c11b80f50322023c0284123846e00940a684ef0546140c27f8505034605acb028349064a048c4398fa9121e3ec424d412389fe1414012814d03460d241cc82372c0a052c27780f7078a048c0f5c32514c5048e2b48e890246112c261852a83470a7c0128393004a053411b8209034613fc25e856b0a7214141c181ea84130a7c01281c3872625c208dd4fb07e1022e2a884350895009604580f50116009435e808f801203ecb678e7a811713fc52289ef0116054401284ef0a061414266844d053e08dc3fd80f70789022e93682a301d24b2c27785030a0a368414f86370dbe2784043cfb910021d5419d404d9a1a351c6628c071a9a084c6aa402589fe0a7c0438205009a1414166811b011e082410382a3072a009450b887c804b18dc364856f158a0092043c9ef009a046c07d844d088e132c05785530a3a153a026c11b011e0a8c2bf8505023603ec047808b010e081c4f7929d03861dac36f93d9054603a453b8ac52082462488d804d278d070e1cd81c312de29045168a3b13f2273c28994f682370a7c2828503054618dc4e489ef2566141428184ef02a21fec281926d0ae24acc26780e913c23ee419d88010e722a1c08d47fb85461fea543c0bd1f720b740514a71889a285a509c9ad1806284c69d45dd85ae1772536d35b052614bcaa9496792ce22c2487cfa924c2243a24dc63709363324458499d933a30e235cc33b10021ae439c452b8c5e0ac404096128247134422580d1824602bc29580d094ab13bca90497fa8f225fa522c29f13911fee28987fa8427034c10949f1a29a43a416b91b693df141427f850309de0c94151829f0ff722c43fd8cb318e632c452389d98c2e38924b3c92516822952492cc2f19463154b338c988ff73e845a08c6f18ee24a406047bb93b230e206ecb4101b91db612c95a9160519ee342876c8c4722b43fd4323915a0c8c1118b328afb14fc2a08ca88a9319ec8358b7286eb30dc9668c40813b1404281809d05420d7a191c8ad0ff62e6a128cb0114da304204ec3230c52188c20684130a061404150835d07560bec548829909f613ac166868307f6006c5228a8729d211346a48241099a13041be804b1f2228a4173837504a202744d08a830f7618ec2a489f121b51526895809f209d09467c890db2336422c4b3910b0d5e04241284375ab7e0f4c44e88a124de217c1ba958d245227ba1bad101204e43b486190711d162492191c2e70a061404150835d07562a441668683148a0e54245841b13e615f45288aad00ba0c8c3df82050a06) (ReplayFast.packedGroup 6 0x43c20185ed00a600ec1e1824707560e9c3808e8d1cbe553c04f851b1072079405c88a70e2a05e4009812b06b20bcc7104197ad9e3a1a07cc077021e00241d583a70806065c96080f885073d2c193424b821e096c1d683a71291065e029803b0ba217b4201852c82b3065c00641078012092c2ef804702b20a0c17f91d710a62294425926f057a3864156810f10da38746fd8dff020e131470643018bbe011c8eb8853114a386217fc3ab05e625cc0128dc2857b00240ac824b0bbe011c8eb884b24de0ab40878ef31e1a0bf41678301098a3dd2141c2bd02b1092e1258ad702b1092e0ac80091be2092c0748e7b0d32370a125c0411cbe092c6eb85db1599092e020810f075236ec72f8e9300a6027c6eb82f1101e398c1258e7e82b300241d58589050618643fb8a731b861a0c17f83070a3238ac0ac8ec2860f002472981591e190bfe1838008850700242c4828300ca370c34182ff060f397c28c8e8c85ff00246f582ff0dfa38ac9688eda85ff3e349688e52850719a43b280e91b861a646d683250c12043c1d4839d07560eb41d38743060e0d5c1c98395050631dc6188cbb18b2319c5f58229019224c40d581a9112e0bfc0fc4283821e0ea41ce83ab075a0e9c3a88c4b18f22f6c6138c5d0dee1d3c3e087251eb624e4141943e8ea308a4ab98c5b17b251fc52d84f518a919a6087825b00ae19a43a847658c120eac1d3832511ca009458c8b150e862c9c52394e30ec923961d583a712b119a61d383ad0d320a9c01280e90c120eac4e78c57064e571c1c9847b0cd21fac50e95572b451fde1d383ad0d320a9c01280e907561fdc4e788e50f4529ce032926084c3529413044e78bf6139a536c7d12a7926fe176921293670f240848c12844f027c11349af854600945ba4013816601e400949a58d4a49d2187c30f125926463e781a915b525d6332828883db0d1c0f6494980ae0a9a4a2c6950949168eb219214805300a42d1424b8792092a490c5d724591ebe0728a6c837f0ea40df43738f5e0dca21bc7d9086d188e3d88ae6893b110424e428b80d60a2a191c3230b06188a410c7af10411eae03280988b7b019490542038f56080a1fbc2cd07ed12ae3c284aa8b47007c2d145578eba155a1b9c6bf06e505b62de816c8a9b407ca499038886f1d742a640ad887a02b421b490183f6320246dc7c90f86355a464c21b043a087c57e4869829e23223bcc77921e6174486d47798ba6177c8cf47578eae1f443e38d748eaf346c3e18d1e8ea74334b67915e8d9f00f41eb88a7105202e409dc00b02751276204845d09391a26029803b0bae146c20185ed113a532ca6e81e51072215c34382232a72540a340d0732d9e424203ac9a500e9092620185d1049116ae27e86368a4f100429345a7804a5492293c055007225d48eb8957276e0f44111884b0f924f54b1b451d8d32513420bc0650a0a105a254c441240d129e16782b68943081c0ff81e287df40f40eb90808497092ca5443dfa57e042c293439794e62faa1b4c025054d0af6087825b07560e9c56b86cf00ad0aceab482a1132109961328cdb07322fba132c39507260e1c600425d8ea60acc9ff42278082169a0e0c51d19cd06960d28fb521a6431c4d990a2834b0974a498fdf0942441207cc10f1cce372c79684a081eb00941af40d7804a0a8c1138b66811b3fb416b8fd2802300941328010811300fc6eb4011802203ec81e80fb002201941fd80e9011a02248af408d813e4452044c4d927f9004614f8025011a022407a80f90a020f7c57189b505462a9449b87a3064a035c5b3801116de1c449118175135e0aa40288945034a26fc5b88b490eae4cfca20836880230a5c012850101ae2ddc37a857705462a943e48b6701ea004412d8ae3136a24dc19280fb057a2a5c9b585ad07de2db4575930f072e498c5a4888f267d035e012808d011203d4280801107be0e8412d8ae3136a0a8c55289370f460c9407d84a918ee1f2414b82bd152e4dac2d685b70c060fbc63680d3261e21a446b84eb18de1bd40b1946501ae129c3a3874f0eae1a0463c8c71072e1f640e0809b17b629bc29c8f6a8953089419c82a3004a140455287d101ea004412d8ae3136a24dc19280fb052e0af454b936b0b5a0fbc64e930f24c6223c1db43df804a0f7c6338c5d06722d921efc02506fa26d2008c0250a0226d41be8aa1002232ec633829718ee0a8c0128aa50f862ddc11283b7111e0c9449b934d194e15dc4da8a970cca5254377831d055206ac1c98bea8023023419280250a0224dc4da801101122b8c0188aa1269a0a8c55280fb01ea1f245768b6718de31e42bb86f5052e0df454b8c5d074a19943a7890111b651949fb868907b62824502893705f6194432795c11bb231b406b83df2afe47c42d185ab095231c2344c74f0f92525449089490d121c6c3bc4aed854600942808aa50f920c9449b8aa1269a0ce45b785770dea2bae0128b79136a0a8c552829706fa2a5c5b28665292a223c99f839316912a860128501072a26d2113cc7518e631b4113935c857b0af45504ae78f420c34336435b86ba0e2c1ad49c3938625941904ae1a1565b3c8914ad98c6e4b2402b42b7a18a2b6442988a5056e452a56cd0c5206e0f848ac43d18ba6111420083d0949b174c200805512e9025e3838a4c812b025401280968493)))) (q (q (ReplayFast.packedGroup 6 0x1d940f18bad167a08cc48683b7112e20741ac8d3d09ee35bc3d6949e8ab3176c2ac85750ae615e46bf81bd149e12742d181ab0d861e6c0f4844129fe078c5db82331a4613b45008d828ab315d42b985791afe06f452785db0ab259822edc5730af235722eac5750aee15cc5278d5f085a361a2d1c5a3093a39022d1c1ab0b46130c7b145a38356132cb1d88cd11d60f642ba85732c7a3d9a2a1c5750ae63d6471e963f1ea9138672a8f5f09c23dfa264cf33084e3ca41ec81ab0aea15cc26488ed0a8a075c2678e3489930f6442884c88a4b085c31a44c987c239b224ec4cf03550f660d583d9099e37b21ecc1ab07b22274465963b0986383a1ecce05008a0f6470d4427899606ae0d58e051246109c0d58e1b1c262e3424e80452c8d127649185db0356386c7098a890a85109e0d584cd1bda06ac49185750982383c2d18df2884b109445b83d8835706ac4918f6d084e3d9c2a188ed1232254c76944278356248c7b6892f1e3e0104b2041ab92461e4c2bb8573127217540d580412c8248ac213889d114622a4476854309923d547b884410b1e12746af8f4128b213b4277893112b233ec6b7894b175913260d58923127217542138865117614942648e3c917701042ea922b114623b42a188a710aa22748ff84271eb222ec91782cd05ae3bb49188361297e3b52432c923127206ac02085d52456229c42a88f1114623b42a188651177149474148658082175491588a710aa23c42138e76835722ec78c8939124639b401f85d513163c94b228b8d11a623347948865102a215442f8441245e0b5c16e8efb077224347649665297e06aca60498b8a4a3ca42a188ed1232254c76448bb924624e42bc950b1176233c47696450a863c942608f2892b315e42bb936089c302842bc857509c124e64ac8f3289c358e449c400f89c211741f98a4f01a2164c00749598082248c2ed89591eee591446788a324552566b2889230aea15ccb2b88a311da15140eb96488a4b15d42b985250b1e11046b344b7896e293a49cc5750ae658f2213d6d1084d24c61fe8f2e87cb48d41f2492f89823d8a490d50b23ee2482491c9231d2924b602085d707ad248eb678f3887cf15e42bb805507fe0f9a1b9c7a906e60c7a189c3190626015a489c07f06b24e3c0c2490d8aee34542b984e91a312396193805b136923661c682a69193027c0508ae090db1784318c7370c611bee3ba86fa90cf41f4872483995ae2b620ddc80b07e20bac0dd927e9047404c87d8a4d236d202e00783f28fef11dc9af47b9881a091c20c80568f6f01743ae86ce8f4f18d43b6c781042d12b62c984e484af095c3b642d985b212b434082d5056d12b616b84ac8f47111485441fd83fa2a0a3c3c16319450c3e63b8b41196507262a881c88013002418747658012523a03ac00900e91d46004892e8e97002452b468f80121a3a160c0090581115600484548e630024579472980122a4a33ec0090cf91c960048a288e03002454543c180120f02326c0090c9912ae00484aa8dff00243a540918012024208ac0090229016600480588243002409046fd80122b92368c0090f6d1b3e0048ad08d7b0024405413f801204fa272c00909c91a76004878688470024211428180120a02334c0090e51186600486bc8b530024398456f801224b22abc0090da114ee0048556801f002400744c78012131a25ac009096912ce00484b28933002424c44538012114a0c9c0090325110e004844288530024214440b8012102a1e3c009078d0bae00482ea856b002415a42178012085a108c0090421045e004811681b3002406c405d80120172028c00900a114b60d085c2821b043497b80112bc101260248b9f00224af2291c42d240d146e20e852282870024151801b247e050c52443ad86f2317a11ec23d071a0eb211ec3ad190e32146448c830fb615cc21a823d286623cc47a890506f2317c1d0874f291a1dec38b867a875b320c63483ad004a573c5a043ad98d2321c6448c8316364dc4a6d843516d23a6c1d5c14d0a7214eca7f8c8084431504110943324be4eb21d4cc45188630f44918c3e873b073c1ce43a785ba1a02142c00915ca009c142439d98722f746438b1b190a31fc5b49269043a575a1acc22327310d5e0ce8372867b570454695c4865f24a46344307ab36185c2b742ffaace4be46b642bd843a087c5c9802516610ab653d8d18854b016c8f0428388ba0a9212ac009004a0674557424b83ae1b3a123c673288e16a210ac03f0bb229c20f2c223263a50da0cbc3a51045043e38d8680820f0cf45dd401391922c2c5534009820e004c0878de11d0e00241d381971c9a0ab40ac8eef1e120b3c76b41978012043c0838e8725a23e2443394ef1ddd043e1d3810f12de065c00980091b760c046f24197821e004c1d38deb02b236ca087c10f1cce5b3c004410f832e009400485d1020e1ee43d38dc30d061a740878913121a215442f88d91d1a48a472f410f8d06043c2f680090ba20ea41d583a70c361c5438d832f0a260e4c1ca89fd136214ccae2848f23f1065e08383ab074e0a0c3d140f98ba24fc2009c0090076041c08783ab074e3cb4009825510da37c46f58e171c3a37ec20182d70dfe0854adb8dff02f21c544c5401383ca00940748009020e3cb40cb801301f1079600481071e5a065c03b824b0027) (ReplayFast.packedGroup 6 0x17ec037827306324d9c146851f0bc20b3439b92bf0d2e08443c082808a3f01bc2fd8273062a1974b678a9889ef07740f0805089bb4a9c5d08d3f1a82342469c8a6d02c61bd450188930d86235c26e84d089c331ec54e8b6a89bf291425244c98faa2572263cc4502662e9a04bc9b5012e0c9a25cc731022912de6498b6b13f231aa259c05d06de10a2258c7e3148112be3ed858c894f0b7425344ab89de259a254c05904e51276103899288d32db45b48b5f16de599c5b144658ade06f433e4455888e2f7a221cf81245110be83f96cf20cd001e2ec8006884b0714574441b808200ec0238f9287f31f4c3e28a6a87db0a8c3148ab0874f058c111807f09bd0e764de8452867b1824a67830b81f602f2178c4a50952128a097d3cf025d06de07488c9017501960db847b00ca575452241b785460a5c0db42ad913207d2071c473240e038a147c29904d909563a286d50e0e28d2127c4f92a41085e34a805c83ff0ee4173896c82cf0b6c1d3411da1da438c1ff8fc081cf11e422640758996370420c8ac30e6e178436196691b362acc27f80750dda0b342fb82a30c121a641508393089a0cf408e8a1f055a039cb01821f161904768688ed722c5039e50f9585055901d620c8019acd21f5c3b640118d6e0bbc3c487850f02093c2218019004a01d4a6380110dd2039c38881c50cee10bc26185a71509039e4ff850c80231e1400c82a30f0200442f082170c61004600c801107f61e143c48075004a03a422186b705de1e04127838505920084217841b098e113437484eb12aa0fe41de830b0cee0d8c2128455034901d600c82ef01360e7200cc6b705de0e141648021004e0e3c90987850f02006403a80e7032501d61778b8500331adc177838505920e3c1cc811d0242059c120801909f6299a00cc6b705de0e14164811d02420e641c781670482095400c80750cbe13ec36184ab2b5e1b842748ba11a8234245018d3882cf047435b82ef070a0b24010838f0886484c30c87850f02059c0a0831704e20a340e24167a6da015c3d88732823b1adc1778385059200641788443242607fc08e96050a060ad208ec78503fe1adc17783850592047422192130f020a3c3d8816706410a3e1c7878904aa1adc17783850592006403a80272462110c909824f038a0c5c37489c30a3e11a4a238a9f1291095635b82ef070a0b2400c8075071e0e6422187850f0209541878121051e0a440e28711055d0a3e34a8465051e0a1212ac6b705de0e1416480192426095435b82ef070a0b2400c807508861e143c084ff0a06251425281c508aa0c5c02b430f8b26090204dc0fd01ee048203ac6e90f12113422582ef0f0a1e0435b824f061e110c1f68075052219e44d484a30b260e1414240758d6e1e2422582ef2426130c04d80751db2009c1cec38516a101d635b82ef0f12112c12787810f0a110c1f68425061e11341cc86c3038a0c34388870f0ae20e14164849d00ea128c1c784ff14ce26d405e839c893b0b2401085710162015c25c819d2db21d2a221c2ef070a530a187c789089a122c244844b083a1adc177921307321b0c21784c30a06026c1c282c9004e3b640e286ef071e004c4da830f08221c84a4f894118e62f6c4858c70885f1e243c089fe87df0fbc8bc44278e0e12ca212c7850f02093c0a083170da229221f6c677085e1aaa073c455051e0a9c33980e6832f0c5c30182730042110a001c003032d0f9e001867a87cb000c94843d98006380a1e9c00329290f1e001940683f3000c0fc423380061ff20fbc003106d07d6001879c83d3000c42341c58f0a1e0402e416782ce1bfa0d5d18721a20b5c89e400f8bc20f1c2e440078072475a001c5a30006163c1ec84c9008215d42b98233000e06ac0eb854511d223b446588a32c7638641e983fb03d2168c7a6800f1eed06ae00185a303d2127426481ab0d8638e422e840926ee0f947138e551b6e1a2472784e90389001e1ec84c9093a06ac0fa80071c9e395470c81f71139001e1ec84c90af215d42bb857303ae151447488ef11da22a440a88a31d5e165c1f6800727610f962d18415000607a422e84e92a4108ce24e8e4909920f640d584c31ee258ec46788a31c323dfa0fbc8a907ce25646db8dc11c4d07d626485d107b201041fe83e507ad07a6213849d07b206ac0f484c30a8507a6213849d07b21324020842509c1000e2ba85731952109c1198573000612bc0fa81e9182107d61518573167907a600184af0bb6168c23f85731a7a15dc2b983d91abe07a40fa81f709de2eb425881d7122512be0018683046612742d184c907b215e42ba85770ae611e460c84f7096e38642bd889d0b4a232c2578e4503ae3dc225bc0030b4611e425b4003800615cc64744b1893a132472481331dae3a0a001c55901d208cc2d183d9099201042bc857308f630646c084f70bae000c9e3829f1a4612dc2bc8573046630643cb947914ca3412001c5790ae608cc60c8a4f093a0f64264804103561b0c2ba8577096e3864a3c889d114e341427688cb102a360c0018dd70d6612c40eb8e448ab3168c2ac84a50aee15cc2758d5e8ab3168c225842d0baa13ac25144f7893a0f6472a81d71efd08ce11985690ab208cc2ba8573089610b465442338ab212740d586c30f3615d40f481f70f2615dc2b98427097a359c6af81bd29fe)) (q (ReplayFast.packedGroup 6 0x59e41c78c74874f32442da8b2509fe13f427d8b75001a32142748ca52a3e0e9c63a93e1193516d631a83af0c7213f427d85b48cbb13b4afa464389fa18e6acb8cb08c6b0a7c63a45b5801a321427485b48c5b0894316920e83b32fa410f81d9072a310c43c84ff1962099c19a861d8a0a0032271c21f0a7a4b5a152c04905490b6e33187cf118904f62718cc907f602640cc909305b6362430e8047199227b4ad48853104e0fec27180990332424c0bc8635001a18e44c0813d2092075c265919c8c733b5c6c4463599920fec27185f885b71874a6b82db1b11187630e8cc889c703a46c487790e7e1d543be44dda00a091a211c2d129310e8e27b801486170e8c95c86eb099e0a7c15184230dd2004401287a90f420c2c2749391147a0e6424280fb05d602f426e8bde8617009428684e306160a8c56480dd15a90c2e18594d687470e54012829f13690cb687a9023215a43c487b8ddf23ea254a16cc28d0d3907961d1832d22a1077616c81dd05ba0792318d49904a60b42310c3370019181e4fc8b728c0313ec5ee45f589f632222dac2a3135e1fec63a45a189fa00322cdc4eb1945162672588e126ad157e2a886388ab7327c3218be0850f1ffc9fa82868a971cdcb348ae90bee17d40e2454589fe31ca29fc90f1f79047e4f8811f07fe296224fc40908c6127a264c6cb001912f6a2992c32bc5105e20b863688d350a49b6432188d20c8222fc8232399114622e844a883746cc97843e9928e1b2c5a08d52832f1e840cb4009840a0022014c7a90835005e00b80288087162402143df8dc21322008c01107d10af610d82bc84071e7c10140b7816e0f7a223cab30c6d0f9e34383e68843129c54c441b8f421d4218dc3250b69048e368812285a305ac22f42b9864a168215bc2b90635094e33683170965079616982df20c9077634082b705a20b620c2c2a30bf1035621084a7083640a2006c00d030a30c406a8606830b0a5400640d5888e32cc27d800d0ab6321c06481dd16ee035465d800d088e32cc34187c3030a27ba0eec44709fe32ca06ac38f001b111c65984fb190e094c65b8c77088e32cc00683990aba13fc5f58f5d267e324c06a844c801b321c63b8253196e1f442238cb309fe2ddc11283b7001a324c06acc7704a632dc3e884471966124423b8b2717123272006cc7704a632dc3e884471966003427f8b77044a0edc44788830abe08d465d8c87147607945938c9301aa11448e895e103ba12d2228c447196608d42af85950f4213fc5bb8a3b01aa27942a280770d6a12f4656845118ce1b9462c425398ee324c12984478a7e152c65d8beb0b36319c30084468c0f0a7c59346018b160e1c622459b8a7e160c2a5899906f24b3463b455b854232da2a5d597071e31da29fc38d088f565c63b425399660a8c27d855b09fe13a45bb8099194e058c15187f1190e2c9c1d38977193a0c9442e80d3a6b6015a006ccbb18ee2fac65b80d304a6321c29f802516ee003410f89e7088d14fe65b8c77164e392c8e58897193a324c44681fb08ee32b49ab93d3054d094e27d80d381a631da006cc7717d60034069ccb313324b32006cac518ee32ec3008b270922003464e80d3195a152c1298447852e30c2129ce4b112e231ca75844881a732dc3008b27092214fc3a682971862034c460841d088d003663b8601164e124465b87c7044a0e7c0bc81fb195a14fc3a68e4b274615d444b888f2baa0f9c350883b001a156c8bc82530b365b8a300ccb7190e05e403f86011c96472c44b8c9d158a207444681fb113632b46189357083a48420f2c1e507262aea0f2c07f2dea07c40f246018822185c659946911fe226430082230c0e4cf449446078c02185c2088cb328d223e440d8620830b0e34300861700fe188440c882f044613a46538163030a0e1c303462186b2032414a8c308c0318045ba460790f22b1c21a81330c032ddc30b8b688bb70e3422c45d5ac6630e22e4c4fd2b81170e28095c08b4b0e9c64645a3854227222cbc1d70885161e5a08cd28af74424abf918e88d34b1438588e288370b4c80e43c18f52244418f82ed0781003e349800e865b129c1d14047865a011c01f904887bb1c0c3108606865b161c86d4281883639447db80352041010e0219021007a41a207cc5eb01f106ae14081aa82ab0554ae392d515520a8c62b893709222874aab93eb11e622fc51383dd09da11a4629832d18dd15e638389b68aef267c02845758f8e2544b7045598352508a2a2c0250b8603522a1cfa1053a2ff2140c325094e42fa066c6f10e921b143e081e91e7901be2ec91668093197406685fb00de09cc2ac84fd0e2a012418a9367052e0a642a28281049a14040ba842f040a1eaca5691d30aea012c2a189a1268e128a2bac4a522fe180486645598cba01bc1409367053218dc1fd8213155503362f0806f0e6e03322a1d2f1155501262fd806f26ce0a6443685fb00de4d9c14c8273062a0bec13f854500920a0432e854304121564262825f07f64ac483c95750eb6260c93b9111221a21bc88b45738a3e56fc888916724ee40e22acc41b1ca2431a12fc25f218e433c85a89e907ad097e12c95bf109644dc12f91608a47128c29184a48a8b17ec94a4543881a4862046c08d1f690a0632e806f26ce0a0428fd01f215209fc86a8ddf10c6229470c90c68503) (q (ReplayFast.packedGroup 6 0x4f6a007c73712e2132c226800f0e6e152c17a8637001e59a42fd8074801f104c206800f288e1cdc2f08a17002221b4a8e810b02ca17dc23593dd015a0a9c3ca838725d5004620988d10f71003e01d873708260fec2f08011001e46848a981d321e9003e209803b0e6e106420685e1001e008c12d92bf19164ad4615829b0093272401cc5092b81008e00883fb0046175c01c95bf099e0ae201ccfbb21ce429485d83d50be60bf4af6889c801f00ec1928419083a003c02b804880473fcc86d9109228a00e417e82cf004615ea024c7370bc20044192800d016e140c1a9400f8e6e17840088325049a17ec95f800f0b7e14cc273829b0a06170a01dc4130832103402c88d1009245ac02a803a80b3104c39b805f22f900ee209915f00760f0c88a83fb0e6e17842eb83d5113a130c8bb903d1e56044c008913a809301242098fe48093178439b8ad88087177c0374031a31a447c8228209278d007e00f838f072a191400f803124064d9c1c78395070a0e64012834d054e1f5c349805880630e5400f838f0b6216bc018824d0c4a495a018c01f05323e9a00fc03100920e3c1ca801f0c52010c02d936700d60da41d1405b870a16c41ca804311c6007c31483fb00621dac02d851f2b7e44dc8b484e30bb9016e02d84cd0085016e1c285b1072a010c4718031130e0354020801f07f601242e5876b257206ac18f83d707ee228c4ad89030c7e147c88f86fb2219010e01885cb0bf61dac217805b01b209cc021828d00c2077418b869d0a3e0b848c69045223e461c0eb8a7080c3018402d40d980b609a41ca838500420b0c0ee806184fe007c1fd80310ae5016e018842f003e16c41fd838f072a0e142e5818126ce480c01082fb059204fc0ee92b923a60fec260825e803f00c4024838f072a17ec1cc801f0fae007414582990d324d9c55c83a327b213fc4ae8a12803f0e5431b80d90faa00c41c783850bf60e642d5801f11ba585c3ae829700b64784254802104820654326405b8c6e01241e0896b00b5007e1ca863701b21f543c18061052e007a030d1e3255a0a4200fc5390b560e5431b80d9071e0bc400f8567135900c60b884131e6213f41ca838f02e20e641c2869908263cc406c828d052e1f542fd828b094a128c29d856725721414193830f04d201840184171871e0e540b8824d0b6216bc3128503136905c600f838f072a239c282814e827f16c42d7824d063e4dec024814f0c4a26d206cc5b10faa4d9c90192dd00420b2a00fc01d09c60fec00e86370faa0e6400f935b23c64014a0e8073255a1af41c784f3052e0e540ba863709f209047d38372803f007c01083fb003a0e5431b872d1f4e04441c282c909ce09fc459876b201600147e6401f87f600741ca86370e5a3e9c0889367070a0e3c00f829705b2113461d401fa01a22cc11b82dd05c2238c217401d872a0fec09f85fb0d32007434982a10fae0a649b5900501b258bc901936702e2008400f84dd070a0e6430484290316311402c831f0dde4ae42b3843b08aa29dc66982bd0fe50166188835f00ba067c3ae8058831708dc360818c81b304fc14c92030546006c213401d8546006c00e932b0cde0362016d36709ba007c016413f8546006c349839d05460fec09f81eb00ae25a41f686930316006c1e387d703fa257427784be83fb04fc02b8ad707f61a4c0c584d1072a1a4c34e813f03d60fb41fd86930546006c1e385ad00ae0a8c1fd896903fa0b2e1c282c883fb4b144bc41eb87f61a643eb852503d61e0c22641eb87f61f5c29287a90d26062c09f82a300360f1c34c8057088e20e44b4936d05961a9c61d418b8fae178406c87a680eb01d402b40d98546006c4de80d8827f07ac2ae81eb0a220e5434982a3003604fc34e84cd077214e4192869909b60c346a2818a83d7144421886930546006c09f86990fae4ae41dc81fd077207aa0fec7350b2a07f41ad451187f61a4c151801b027e1f5c2f087a688631a649ec401d803a4caa20bc049063d0f1e2dc85bf0b62155c6cd41b38c5a4d8c02a81b2860b08ac8aa8a5d0f650aae0d48333043e05841558305076a1e343c788870ab107d61e3888e83671f1c1cf950527ee280c37a85cf29e617ac3628909115622a442281b311fa199c0fa42d985b20a9c9b395b90c250eee17a81c507350a962c492370a224e82103c741077504765838b230a822ca2007c697001d00c62259377126a10c423b841702221c5400d84b3006212fc02d92d9054a012c0ad814f150204a4acb82070356129c433811d05a642f44ca90a6840f58cc66c8b7d0f9e1eca09cc2072769002e2ef922f0272214c0058813276115fe2bf8a251fb515fe1ff8403229d14ce38489650e25138e2de84190afd0e9e1f78bde86ef0a840ecc4e303b232e41d38cb10c7216d4006837718861b2c299863486ef138c1d38cb103b232e431c8a3714660b344c4837718c9138e31c81d91972138c63a463997d216d400681d919720e9c658838d18ea18e45ba839318861b1c2778ca48c732fa42da800d071a31d41d394db196116d63218c750b6a0e345f445b58c8631d40ec8cb9074e32c42da858b0c6b0de463245b58c8631d41c38c4289c70e9c9b88cb083b30e9c658838f18ea16d437087d507320e145f48c6503522574655853d03b2497c27145b5874e003465883951886) (ReplayFast.packedGroup 6 0x3ec06b410582060a8c05d8297091a11ec06c80250a1a0e0c2b4844b0012020414f808701f616e4a9d86d907e216a44f08a870269040e15180bb052e123423d80d9004a143407e83830ad2112c0048081087e0a7c04380fb0f3e192c101927f03761b8c06bc9e1026a275c06b80a30eea047a040c73d0e5a044431987690d1d002614b80d9091a009407e83830ad20a7c05d8087285611ec07b81bd13ca022c90e80511d46131426780810f520024313826114f203d618d896680131ea406c848d004a143414b80fd053e021c36a83550012046433840dbacbe03d40a782668177021c05d80db0b4d02ee08180db073202ec082810b091a0c2a085c087053e00944da80d90216052a082c4cb0175040e14b80bb038a02ec37480db0546547405d80250dba021c14f89b5020604140a5c4cf085d0416082848d010e0a7c01280db136a0e6406c810b96d62f7c08581330b0d041601280db010e0a7c4da80d901f60a8c0749385020a496423385ff017a0692081c4810cee052c50740db8dc202ee14f8087004a02ec4da810301760e64192808701b21f541c2818d0a0205c49c2884101b61d6407e8297022a4b72081c02501760a7c043832681770e641c280ba81eb29d466840bb81ea02ec240847b053e342407a829f004a0364aab80bb08f606dc04382a316d62f7c68d8159060e14e442496191a3903d65a081b6817706dc3b5829f010e03ec15180e9017612341cc818d01ea18dc0e98b41065d02ee0db8399070a02ec14f808701b200941518b6b02b22f7a05dc0bb0a72237495c87b70faa040a0acc2670382346c4c88cfe81770a7c04380bb01ea03640ac40bb81b24e141fd876b041202ea0dbc76b010e03640128399039a06dc246847b031a14341c289d3004a0364043829f01f60a8c074863703a60cbc563843503a22f2c68382ab19f9074e5258fe92082462401a93c72235074607f8c82839b0a7c04380f5073206340dbc0d9191d06361ef87d5010e009423d85670a9e237401381530c99042e5b5810b19cd052e07d806508c202f2091c1230295062e262804a810f0e5404341879ada2d0468d40bb81f603a405d911d20863fac3af9166817703ec889865b1236204c45280bb20723f7c01a81b6817724b41ea8f96815b56443454087830e0df41c38087015a1f3c1c980fb01d20a5c1408c2718f231744398bdb1412199413b85412866201c110894d11e602ec44183d3101e51d435485e915bd061eacb8087853e036463980d907262f9c0c380ad191e11ec64c86ad0c12021a0c3c0d918e60e4c056802501b229bcaab8187005e03fc641848d191d061e01280d92aae29bcab386630cca061c14b8ccc830f009406c8a6f030e2764641418781b2120464c41598a024e120aacc27261e31b2043c1870546076414f839501b203ec074848d08f608044eb80d70ca2021c15181d901b20e5414f89d70f8611ec14b848d004a555c07e80f707b61814272820503da05540ac858d168241da0c3c0d9072a0a7c1fa415981b2323c23d815882e301944e5409b81fa03dc151809b0e621bf20acc4ed12cd055e28795e9131e14f45f6413f97ca275c6388ca90afa4b3208cc29f064a0094529411397522d3c5c8947f1749035e06c80250546076406b959716e6326411295fc821704cc5ef4109991e2b4c635410381b20a7c01289aa81b30a7c24880250b92036207fc6170019036606c8297092e0a7c2428491004a0a8c5b58c6b03b2040c44b8895118e241c6458c2b2dde258c64684f31589036624b849118f5033e104800f0dbd02de9bf88af261d00c6266829f01b20a8c1098031091a124406e91652082462488d8109231500c607f84cd016e03f407b80fb053e00c402884c502165754067862f010210e2085c29f14c503fe14f80d9059a03fc53182a30426125c562867481ff0b342468491053e0a8c10980dd0ce902de14f80d901ee009422580310746298c22580fb0546575424b84e907e618dc56280bd22ca46247f4918b2306444c3ba83ca806300945b580fb053e036407b8129054603a40ad8205016e575424b84ad01fe1dac1408637158a00c48b290412312446c084c641230503fe3ab810719a6342452f957481b30bcc07a40cf8fb210dcaea80ff2bf21e2a05bc02505462dac1168187105e224c17f8d19079a346a03ac07f0609011e17991fc800f44948d0800721b61764824804700e902b615181d880eb52fc8ff8884800f412400391a300ea422c04f90db07c2214c40984cb21b600fc910919c80eb133c8d1400786c2436c2ec8075211602dc8a28119015a0ba431182c928421afc17d830922120ee40ac8ff300a6001c2cc884b04fe215ca81919f04221c6408880e907f6255a056c0752116436c01f85d922be0b7405640b780ea422c86d803f0bb20b5c056c259109e217c4a984cd233901d686d85d90c7e00fc04f82e124ee01d40e681d1015a23c4427885f12a613048ce40ada1b623c442889031096232c42a885305c2091478e86af23361a8c4938109242a079c42187f92b621d343e086f30cd6057c06783e480eb436c17088f1109e217c4a9919d007e214c413921b0982466a037c09f27e6377a030cb1902ae31a202fd333285a49e202dc417063901668c58fed21ae0f448b9403b96be1dc457d40238e3e538c90740118446))))) (q (q (q (ReplayFast.packedGroup 6 0x4587411f80022d1a08dc001168904660008b2c8037000400d411583fe1432084c157195e263c65440858dce095200fc085001e007a004c3a100110266000809881a706140694105a1aa463416b914082070cd400640fb8afe45248a184011fa902de151801b1461029e3418a4b0f7a014439c833b1002474c2cb4037854231a4acb8c8301f6026c241848f075e000405380b7002600dc19283b1112e2074270811881f7026c2478001166902de27f89dc814f029c01b834d0205029eacb8c830b421c544e38037ab2e0bec0008115006e03dc6418b1b0732322404d8483075e1c540328229241e223c9318897118e224c49d88d7105e22643418299141a2da463e8c2901f602da01bc3af022a1c5403280372b2e026c000811b26da042412d8229241e223c93180a7023e351c9878104823f026c23c8d3c814f123c24180a68237565c6418115075e1c5403280010026483c44b881d0136123c24184e1166a04669248d36822b565c2d08c8282171a6404d41099672123c59a4037ab2e026c01b8483190503de0b58108806f1c1c01b809b014e123c07b40a789fe036201bc0010136042c38383af00ca1c44286800d0f9a322404c86ef05f6163c08a81cb0232261457f8b37044a1fbc0b18a030c5a483c595810702ee0154449888f06fe00dc46b8883165e2694a32874f28e60d9c05389b28233000404c8229293e1b5c0bb83930ba904561d780650a1a026c241848f001a0ebc00080130f9a483c449882f16360ebc00080131a72044c9b1856d1745044e00084e082170ebc38380650e2214343d486ef0732004c2c792b9028e1b0c267949f085e131c604410980660f8a082c2991989040e27f80f7875e03da07ed29b275103ee0d983c928c903e63cc802281a310b42c48ca881575b3c8694095883a1622034c2290159010e31782ea806703ec281838301f6053415189690066010c1c98b5112d500ce0c2803301f60e4c150851305320b42021c03307260614150856914ed00ce01980f9054625a49d280fb045e053400d80430ad212d404d8479089613bc06884d0808703ec1c98505098615a41508fb10732112c073852a806703ec28180d701b219cc1518969030a03ec117814d07060a841c98191073200cc0348095056a04e403385bf2c5e0ac423486d31376230c0f94033854625a407d819101ae036433993a5045e05341c182a10726006c0198043096a186429c84cb01ca02ac4f181dd0e0210a451c869b0d2e04f2021c1cb037a1a0c07e9167218e40e48888043088503f634180fd223a43548218043044d03f667a863b087a444a07dc17d01f3105404d40f780ca22c207ac567028503a623c925481b736740be964b08f2093a06cd3850135035e27d82a32785033e00085f88177000477240af868a030a04dc007010e010434196cf21ea1464856408b872e2d22043d0232d9e4122040c661242d019603289e080f729449a6406589fe573a02ec14d0ac5014603d8bbf0806464a026c5d310e1012e0ae815f0ff100c66868b391aa63384abc8d4a801306a40fc4001800200240034025827a2af4a4990f3219a439c38d80f880135b3c00080e9204643d400490ac802f47242eb85d1001e4712004c09f27f10006012829f0002021c32f8001053e03641518109030d0006004829f010e009400084ed136a133c27680308003002423d829701760a7c04380d9004a0a8c0268001040e0d5404d940a8003123400b804b00a2013414f80bb010e0e6c0e580cf001203f407b80d901f60094074934d064e1ca4000405181760a8c4b881110c6601943b484528003278409a872315aa00047da8249218d013614f80bb010e012c1cd800908f6123414b80fd01b20a8cb29816f009a119427687e8809b002414f8087004a1972025c009053e021c012838300960db432e804d2ca60e0c1b0801701f60a04246829701760a7c04380d9004a03a41aa8327240610bc35c849301b501361c1804b06da0a7c01280d92aae005c00480bb010e502c1aa813513ae04fc0ee81570e9a1b0c2ba941f18e5012e14f802501b2555c004847b091a0a5c07e80f70176021c151805109ca05d41aa832703b221a43f5833d005e568c639401781f6012c00480fd01ee02ec14f808713ca005c1cd81c703de15da004c48d052e03f407b80bb053e021c06c80fb004a1434004804d0aa2022c1cd876712be0b0425d9479037e0b1c25c818b0af10136151848d009a044431980bb01b20094286872d00ca1cf402e87690c4e003c004847b052e03f414f808713aa0dbc13092dd01e9013600480d9091a009423d829701fa03dc05d829f010e03ec074828101020144272815b07360d8435c804c8103002406c848d004a020426584cd01760a7c04380fb10d204d454787728103036424680250a1a11ec22580d7015e18bc76c811b0932292c04040d7891a11ec07e80f709ca033c040404d829e068c0478ac90226548c026408180120364246802501760a7c04380fb01d221a409f88010676055c3aa856b0a7d002606c848d004a143423d829701fa03dc05d808705460e0c2b4844b001202040818105022a042c2db864907e2126406b410b810e0364246802501fa0e0c07b8105022a0a8c05d829708f614342b4844b00120204b0984e513be133c06bc47b091a02ec14f808701b2) (ReplayFast.packedGroup 6 0x35c07b805714a206e40198699048d06e601984b10b45048e1d88897103a2d044bb941502b903de019810b09620c940dc403381ee00cc14c839305420c9420e8c6b17be087c1d88897118e322c9df8c2a81ef03dc28180f70136125409181b9991e0a8453041238652140407bc0d909fa036427f80d700ae18140858299041a00dc19480bc8067026c34c824b01ee036415080d700ae048c14c8033041a0c6418b84ff0371048e07b824b01ae015c30280bd006e048a12ec60326d503de04d841501ee026c125805705320a84019820d06260c5c28181b882470a6410640f781360a8424a8a62806700cc150869b042e1b3c0918f370a5225fa019c10b049600cc02b809b01ee12542d140f7849600cc14c820d01ee294415080370cbe02f2126caa306bd092e12582a106be13f428080d8849713fc28180d8841b09bc106826c81af035c2d14239ab2e323a0edc4ef013106be6358c7b030e30ac06485372dea003400e8c9480630264018803281772d04647405d80620172052c099035902260d6809902f200fc36f8441035e32140ed844f08ba02242a6824b017610ba044c6df007e08c41eb88a7102a22748ff9185207e43448b680a5011244620edc1ad013206bc27f81a4835f00fc11886df0d060f5c450885f2926435491490a8827706b455681af007e1b7c54888a702765b3c2c0413b885e06b404c8179007e08c40d78a55102a20a40ed813b2761075601f81d50463010450541d5807e1a0cb6790d5295e432a0d7c51d035900fe01f9039046210bc0eb81af22c213048b141af835a001c01f823103aa10bc863903903ae458c0bc8927035d08c60d68aad000d00fe81c90c7007e459ca5e9110835f132c8b441ad9fbe5b3c7da40899bbe02242f880c912ea08744404029a6b608e49b692c500521aec4df41a78cca03241d2822b27d65a3c1188771049a23cc47f807900fa498c93e87ff0c7e027c02581ad01060daa025c3d90466540c025885a810703240d481a7050d00d631f809f006a020c0d7880323fe211412e827c8547107416d429f8912171214ec41d089507c630b87c903e224ac4a1962683e3207c41a835903e250da14bc47901350a1634a809a84cb122c04d41f7a82e0f8a037c54124f223d4482925d11e6220c47f87c507425234a3a81a9275a1d3c6d780b30ef61a943fa81f700de08ca0efc0bd006d01be063806e805f1e6401741bd87f6061200ec505003a13f41328143ab2e2dca00ec4fd003904e60b181de803b007403f83fb073206f409c811918e60ccc1d88893105e062200ec58307f6565c639826500fe05e409c8399039a046416686e10286007414b801d0faa0a641424297864a025a142d3cb0196032466080e9197d09962828b66828704cc03a87cf09da0f7c6938d2b02c620b4027413987322f6cacb83990232301c5fe81390a0a2d5c03f8b571066058c2768c1c82330e546208395071e0e64370876b02860464b0b8567137504663ae81190a7a0dd20a1c26506ca050a08cc11906ca3352130c7cb0979048e3688122847b0ce4316422f813606ca0cbc7b1032d078e25b818683bf088c48941838436060a046c9a3011906e619288e4834301fc28a40f987f60e4c01883250a0a0e6427f81a1001a076407c81b92b920eac64440f9801a13fc2a2827702ae3104306822901f106e6183822b03dd06860ec80ff073208f2018c3930372141404d80df09fe070c06c81a103be05341178615078a132c231869918761ef401880a2838715a40dcc299029a08bc0f1932309420e4c13084ff038606e425c830d0d7e16fc142867318360a3634d809a850b0364b098449042f1a6c10b41b989fe0a1406c81c30d920d340a682a112de08bc0f1932307320e4c0dc844b2c26037c15880a6850b070c1a683930732053411781e30ce612840dc828508e211e423991db0562037c9678c3a850b0d3415084ff200a0c0c07489c883870a840e141b98d3213fc117814d03c6128499181b90e8658bc22680d9087a5962130c14d045e1ac2126d68d2d5507360e6824c807700ec5b9424d9f42098412641e189fa2e9a0cac195077a07840d140ab8156459213bc5ef188109ce0cd87bc82db05ac190816d032a1c94267895c84d311fc04d426785860b140109512821f426c087842e83ef0e9406481f684c308a409c40df806e1852018c2e11f71000600080308037006c06f425f8002171a030c00100c100ee000803a84b300042ea425180021c6208ec0010239093e000849e849b00042a142498002528a122c01b093909060008522846f000446c422d80020a12009c0010025089e0008944844300045604213800225a2031c00100c5081e0008322840b0004128414980360522101c0010a9107fe000876083fb000415d41f380021a7a0f7c001100907b6000876e83d7006c35541e780024e920e9c0011011074600d872e839b000414e40938002024a0e3c0011159070600095fa837f000458041bd80022c2a0ddc00120d506de0008546822f006c08b41b380020a9a0d2c0010945068e0008240831b0004590418b80022c420c3c001163905f60008b1282ef000458a417580022c1a0b8c001163105be0008b1682bf000458d415d80022cf20acc001167d055e0008b228297000457d414780022cea0a1c001161104fe0008b288273)) (q (ReplayFast.packedGroup 6 0xe54000401980020b9c0008345004200cc286940b14a200cc01080010032006c057844c805b00340308b410c0e055a00cc0370d32006c23c8001068a0d0c010803305ea0bcc00c86050186029a00cc00100420d1401981148003006400080b080330a6400c805d005a0c5418b8001004200cc00d90050a1a4a7c49a844d1222085a016c0190002008401992230a190066000809900ba008430a84d5070206b412c8019005a077414c826f0c061092016c00100660084286805d051e05cc0354019800201740198267279a0de41c18299034615ba000c05d0042006c00086150622006434c8211053200b200cc29901360004150805d0036070c010861506220c241928695042e037c0429005259e0eec0e2837115d20a2c0c9400185420a64146800100620174010801b0032012400784cf09960ac457484c301d24acc225827112fe2b3a024c10b01360a34000803100320e6c14c805d200a008401986830d2a012404e804d11ce32241f480588093094c1b782bf1469006614c828d006201740108033070a00642898145146a099c0ca878103ba021200cc28d053201241c2805d200a0004018816d016e00643d4878126f612cc09284d0813b00cc09a401980ba006c0a080f5247e065c00c804d006d01262b3801a8063006c2b48048800301740108033003600c4109809d039a034c3eb8299200a060434d844d027a14e44738c8909de033c00040d380ba084c49982990c61027649987e5053618c202ec05d013a015a02ec10b00420034018803301320a840e68077013a006c14c80d30a26019443a934d26da1f2c3d080e900ba59e40b88bf318d9034e04e80890a7201dc01f84d904620a84010800d0066132cae484c1015648acb67860f113a435486b90a901c2433a044c07700361134073844b02760222067d2cd128e342c1308d0e813b042c04e40b1804247f204ec0210c2a00cc04e82a1138902760108615006e0a8414c85c100421854192801b013611e404e80850d9203ec7dc82d504e502760108615061a0a6400d84790d36067c34a84b304920482042c0210066311461b95f3188101766108c3f187a05a4620402185420082026c68305021ce405e8fb901f60cec167883c809300c402e402180420e540108049006601341928351013a22c2026c04d02160a6401087dd010a015a026c10b053200843ee80990b66013421182ef04a9013604c810b003600842d980db09f254ac36f81790066012414c82cd009a1a0c1ee8f2303a2259c31d80d70cae217c43f409d81b2222a010c10b050a01243ee8299004202640f3821309f2018c04e80d30cda1eec05886e1019e286a069c7dd05a20a440b5835681630084018809d053201240f38063042602643ee82850cda02c4067c1990e560772058c7dd033a06444fa409d92de0086010804d021600cc34189e11f72040440040218fba0a140248605013a026402b8355049a13b41f989b90042208204ec0490c0a042c3ee828500663c8c27c952101a6097c1f980b1004219b40cd873b0ee50136067804d013a038c01b89da81c706f4071409d8216038c00d80db006201dc0199189013a45c401f83fd0401038e026810b009200cc06780570c0a1ce401b849a819f02c4192809d009200cc44580cf01b303645a087c719322dcc386815681b331cc5b381a102e1033e192809d00660a14445804d159602c402487dd0036070c1a681cd03fe033c6398c6d17b6312c76587910b1631c46378ab50e0a492a067c033064a02741a6888b00922d043e383b31932315444988d726fa13e465140b1864a00cc458409d8fba00cc00d86e10732107c503801d02ae565c0b8404d8066013406780b1064a0d447e080611682027445840b1819e0134085839501b243f47e090ed080202c206cc10b0fba012437387b4809b061402640d780921c54019833f06820becacb8299124901361668033009a04644eb404d89da042c3b5804d01620c940698738816300cc1c98200809b1b9c019810b11624c4416680490fba1c54341865904ae212c42691ff1156035c1a8804d0bca186c05840d78f6a06b48c4840122e10136019810b11620d4402680b1a02a01845a0809d96e601fc0ab404d86a200cc08588b126220b3402487150d0601342ce85ed0bd2179c2f5809d0c0a362c982913104fe593a04ec033040e0a1475a8fc50b5201843a387c7055a0ed2035c06b0745012614b801a806702c400dc01b054231ac27f8238803700cc5ef85a300920e6408584b100360c943418c8b030e325406583772dea31aa024c4fb022500ce5b5801b064a06fc01982a118d601241a3809d024621f400d40498092027608985010065012600d8325054231ac0e580330126224c4178b6b12ee058c0c484ed19c500ce150801b0066044c2cf809c806731ac019801b064a026c5a08495191d00ce14c801b064a06ba00dc2a10066140400d4033803601246358b4101ae31ac00d826901ee015c12d8d5d02ba35bc114920f111e498c14c930f198d006e01980d700ae03dc06c891d0136089c01b801b14a2113c34180e31442200439c950b2402248448a8ff70b9a48b200dc09b0066035c07b80d9044e044c0dc801b08e506e606b8a5100ad03de06b809b09060a8424a80f7035a13fc08940f789fe2dac63d95c109e6322c2d281868067) (q (ReplayFast.packedGroup 6 0x4ac0b88c690c3a2d9c03a837d006a04cc098404f98e2003409580e1009e31b40b880cb0c3a2d9c00687cf05f204d62808c68809f31ac006804f025713f4639404f809e04ac637404f81c205c430e8b67140a2824269961b034e23cc47a8c2711be49740278035072a31e41c98bdb01d24d5c20e87ae809f013c098c38317b5013e30e804f16cd04ae276800c824f087410d814a824b15a4225402582ce009200fc715003d00465b48c7d0022057a091c987084227aa090c05d08a2016208cc6210069045602e842d00b1035e2c580a5870e00d2041c3950069010649d871c806b00d427d8035008230dc61d84e909fe4f8427e83b9014a035c0e740538e2e07a2020c053006a020c020410f8196198c3e88229073e225c4478895103a231c483924908b61a3403c85eb0ca2193ca00861f0e9224240f488a90df20faa041c17d187227e40418b60814b0964052408389fe00d2029c4fb006b00d40be404b88ea157a01ac10f00c600d41c78c46806b043c610838d17ae310411580e10cca03241d28541286600e451180a9263223cc47f85cd016a02cc3279263110627ec4fb808324fa1ffc02585ed00a62d8401a850501fd01be037812b106104461d2961b0ee223dc47983e7127647b2087c295026901be93c88f524ba08ac037813125a5020644187cf275a1d3ca3a948d07a636bc3bb928d0d4a0202086c64f021a1f3c421883f101a22f4087943d28760314a83410fa4f223e440d88f3117e08ac05a8f4710b224f46e79248821b182c330894c821706b400b8098808313f46224027809a0f5c8638a4d22b5001627d8004801f0e3c1af4005804e1b8437584ff071e0d7c013800f071e1b8437584ff0ed601043668099035a1b7c031828104fe01341eb9111218e00148b3404d914e228442a885f009a59948c4844521a901363d1911a8083009c007838f0dc21bac27f89b5003e02aa013c4e909fa0e3c1ca802709fe0e64157402780821f6423b804d004e154a026c04d008211dc27f87d907320e540a985528083561c020404d8aba1f6421b81b509a2102c4e0404187322f7c1ca9369043208ec11f8b6b18d613f427d84e906c6011444980411ac634e44fc8146808b483cab380568083058c417893b177604cc0268cdd12c2311201cc66512f9009683782df21fd005e20a80070a5a103c20c8501001a005c26684cb021e01140124017882a1134296840f082a042c1179447000e021c020807707f631ac00b83d7113e22ac08680e1030e322c3e8822926162ebc5f994b3191e1c5401c410d800e021c020801707ae22748ff827f22fa377c88a410b82161054281850102220e445ef810d07162b72086c39107de0e2c086410b882a140c2808111021645e408a838d074d04568be84cf22fe1dd464a4111899a132c55c810b870e2b72080d57505ae44e207dc1f52679006e2b4801a81ef08941da8893105e4d2499d40f58672058c5019465168600aa074c0e10f8611d4117934508de146c6384095a6e2326423a822f268a11bc04a8ca8803f03fc07040018002007a073c0011909038e000825081c300040ec40df8002093a06ec001095d036e000824081b3000411b40d780020ea2069c0010459033e00087568187000411040bd8002104205bc00101b902c60008434815f000419740a780021f6a04ec00103d9026e0008110811300040b2408580023e9a03dc0012ab901ae00081b680cf000431b4063800206ca02ec0010349016600084de80af00046b9404d800233a2024c0011ad900de0008d60806700045e840318002363a010c0011b25006e97e844a803343d47dd90f7215a43c43ba83ce8003006c132810b013600c400080210066006c23c82a1072a0e4c0e6804900ee0064acc83f90b1a07cc47c88ff10362264924855a803301dc00c80370111012600083930062006402b804923c602f40008395054200cc10040498062006402b91e304b6006c000839505320a8423c802100660194acc81f3126e200411583f902a20e4c2c687bd13fa23cc0eb9263259a055201bc019003611040ea4031803200c401b84ef01324d34000802100660a845288395072652ec05e84932b9100de01880190092022402480310032006c01b844d00ae082c0ef4037804200cc00c850d0002567c0a8816b2896006c09380370ae24d6c23c82b713e61582024c0310032000401980210a1a054421784c10996292c024805726b6077a024c0310066008400c850d02f200041668077090e00fc76b90cf0f4a4bb2018c03100920e4c00040498542016404c816b00320134243821303ce012400080210036019409e847900ba0adc14c80630392186202ec05900ba0a6412e405d8092016400c804d0132121c0108065027a1a6c00088250532019c00d85510ca5016602c802100920a840328001059a1a0c39c84cd0f7a474c54d404d809201342609458809b006403d404980920a640ed800100320264168816b08da512c10982ef05da506c2f1801b089a1a6c22584330a4207aa024c019004200cc024810905420194026934d14a20142026c0210542013403240598032006c14b8570809b006402b935b00a1012600c80490ae200de01b8001059a1a0c1408fb90e7220f419d4049803611e4a0480e880330a8414c802100320d7404d801b08f20c9401984aa8063) (ReplayFast.packedGroup 6 0x21dc483804d05ca0b8c154806900b63e540208fd080d30a041049061008244d202dc5272926465a026c71501ce0264140804d152a1dd482f90571f464edc813404d808201343ba90af0602449a026d12b292642c2020c09f04f602e42ce863f0aca09d4871403f80a23ee439c80a310021dd410a833a8057133c266803b013200d4015809b007e00b41c188e2807f019c396809b073208240e58035191200fc1c188e3024606ac02d80d501720fdc04f8775223d00ae01d80990732133c266803502522a1c0738c89007e0e3406c8025007a1b2c1228b4109ee056c01581e1174900fe1c6814e8077140c017814d0336066401d84cd099e13fc28284c502f20a0401f876b071e239c013403f806a322401f84930992117a01fd479133900ee28280228067066c0c7803106f200f4acb8c83000a142c27a81c080630c84a10402f8a0a019a016c08d02460ffc01684a7020100b6433907905a642e2013c6df035a00b401383d522c900b602681ac804b45a4a4990d68043008415980a71b2900860128020805310240904025804a00a408f8d8d179e088c9ba933280530b6c0a586db02350086019802109d61b6c01840259772361427586db1af9008e00584ff0016007c0068387007a0094005801f07f6019c07080ff001a0e1c031802904fe00f43e482cd000a27e41148b79004601bc0458e4b171201a40f18b6d08ee44cc043927721e5008ea98917b00462daa014c03d001a038419285bb004b052ca8f84e90319008e23b8b6c803f0fec04c801f004647f40d64023803e00d4005800501c203fc0068025007a00a40a58b7904521b2c011402980fe145c09f4025801a038400f80350016001414a802900fe062c012813e80530034070800516f22d7c012c6cb0bf9007e01a800b000a0c944da811909aa0a541bc8abf01c22de40068b5f16de1b2c131400b801a007c0128029052a00fc0148025005a0fec04c800b02320ee40d6402d870e00a2005c029004a002c006801f01c20a54101803b00fe055c1c4818a80530fec01280990016003400f8067039a00f40578a6f241e00b44498fe9116a0d7c1668fbf1dae101a012c025007a002c0e6800d003e0384014802f0f32568c9948be6805f00f400f81cd00f60edc0208892804700bc0114029804a00f4005800d010202b401a8103005102b604083fb004a002c00680670d860384031827f00f600f40e6801f06fa02b41db817f112e223c44a883b1106241cab686612b2e2f9c5178cb518c61b143ba93a7242e4eb2040c025007a002c0e6800d01020cd404140818102483a012c00b001a009405e838f070e00a60708035005209da05ec0e1004a002c00680bd052a17f461740bd81c2007c183961503a605d2014c3070d96074c5f64025804a00a41a4838f017a002c00680bf070e1c9a05fc0e1003e02fc08e87712c2a51a403b8775262d02fe070801f036204bc47b87990cca24ec26b80770d96029203bc295186500a60148151006900a6006801f059a0cac03b82cd004a0c941fd8067052a0de455f84cf00522a1a03bc0e10e4e07f414a8771184500960cc837901c20fec1098325001a007c0338295070e00d419580250d862d441688c552c2a05da005c38d001500fe01d80e08017003400f83fb00ce01bc0058099005a271c0d6400b83960fec0bc814d01f2030c8c48383208207dc2178077007e434c5a5800b23020b349188ad4815f565c01e408181c22764006406f807a040c02f406188ea53a2027c66323e500f601e8c7309f6013a02fc393006900f607081710456013c01e8a05141201841c1837d070a2f6c01a8c790efe1504aad865101fa31ac3a480e918da043402f406181c205c4027803d0f9228145048c5d00c20e541c98c7917b601bc3a788070a8250cc0d4865118d623cc47a80e91106241463694730ef6017c352810c80c3317407081710456013c01e803500c20e6463c874f01fa31ac29c80be80c303840b8804f073631ac2b380be809f03840b8803d18d2013c63c800518e608ac1838081007a1c540308c6f09de26d2040c04f072a31e2030c04f18f20e640278c7917b6020c070803d0e2a02bc634804f18f2001463981710ee2309c9938c6d0cfe0394a2188f7127621ec11580c109a623d492e82df10220a4c638935b01b6511a027c04f09fe02046378c69009e05c4070803d0e2a02bc0338b6700c20264202900918da11dc635408189d2013e63980e1007a1c540578c6902e21dc4115876b01ba23e448388f5120a49744798a092b36585434587990d961dd401a839306fa2f6c0408c5c807b31ac0b8861d16ce088c00680e1009e00f43ef80ef09e61fdc634806118da29f45d7403d807a013c2b48c7302e2038405fc44b266e04ea01ecc73009e072c070812b18f21f0c30e8b67140a28240b88c6900ea0be4079803d018e03141c980bf025a00d2027c0e102e22824502861d16ce013c62e812b18f22f6c03785a118e501be0d487c30a82162c037412b801a05c400e8134809f0034027812b07be31e2095c04f026204ac6358c730ece05c40708e3f0a6a04ee1518c6c825703840b8813118e604ac3e1804f0a1e18745b3822317b650cc2a088f311f222fc40d890718d603a4636805f0d1a216449e924928d610ac32888b911565402098c00d0a0e04ae07087c3001a)))) (q (q (ReplayFast.packedGroup 6 0x54002800a802b320c6448bdd01ae0eb2002c00101c2005465a87cf0009005600b801500fe003c004800101c21f0c0028be7003a0c941a7834b006a31540b083790306265c631882b1106156200ec0e10f8600140048387002a00241bc8295002e003c5f38035026601fc085820f000e2afc06481391945001600a8009002e001417c40158012003c000813f02ae05d4008c0d706f205ba007c38d0013002427e8011001e13ec0044011801213ec0088009001a005c01e89f900020e4c27481c08023005c006803d13f2004463d80010022325400b803d0012003400880e12b3a22544838897118e207444988d7044a1f4450c8a15002a322c999893d2492013c3468cf9014218f42f5805500fa184407a84e91919005601e800d0012005c278847d191a018cb0f823c8023003400b803d13f200243008017001a00f44fc8009000217d4004800d002e00f4070959d112624ec4fc83390fa20a7c008950509d231fa008c0e1002e00f41128009001a27e4ace8897111a0054328864f14222834463881d06721f441cf8685003a32040fd80f7019a004463e80eb01664eca00ec891120a223c1cf874d00a6155200ac03d013a0a944804009802e00f4112800101c2272400e80af196a055c5178a2b17ce392c4498897112a235c40e88c7120e002400689f9190602542c28cf9127a4924027864f0ca202cc05a85eb00aa13ac07a8ca28013000400b89c9003a02bc65a803d17ce392c44b883b001200d453f813719520e6c38a8895120e224c4178a2b145e055c070837b0d22328c64c8a2d00290026057803d17ce089400f8c5502c20df465a8e4b112e055c070899718c6299400480c90196001c48f8c990b12115c297891d195211d408a401f815e32d401e8be702ae08940708707068e0df417b899718c60aa40d48a65244603ec06480cb0a02001c48f8c9901a21eba00ec0e1007a005c112933d112e231c4e487d1003a565c0f780f700fe22c40928061083a007a00ec017007a0ccc02f40058192006a000c395071e005c01a803d0666038400281bb2ace225c47d800106be23540028157003a14046414001871e005c01a803d066600141cc802117ce04cc0004021802e00d41c7803d06660e640708021026624fc0ba4021871e005c01a803d0666000200dc295000d0066070817513a227340d340178032005c5b9838f16f2006c5a480d706f22d9200dc38d003300f40a18017803613f400b8018803713ec5b580e102962da401e800516f2472c5b6847703f608bc5b8802308de29a420e8589169100660118b68802f140c1c784fb06f20e1c2ed4015821e013a009c03502660cdc000c001085d001e0038c2f09f6001c61784fd004630a2003c063071e30cc1c68bd501ae0de46124001899a00040098029002e001c00a800100da19a4267819b00e601c401a81e506da00c2003c4cf000200d4003819b0a061414277935b004600cc0f24007898a004c2268017000237141ed8129040a001c357801b09da1404a5696cf2776006200dc03516d6008400d8337004a34f40ae81f1009100965b587cb02263baa00dc0571ade056400d8d40804300d41fd84eb0042015c6b78d630f9e195436d4021866e1d8c6af8ab7028e00dc0d394930659005e0098035029a113400b401b8f9e01d200bcb6b071a31ac19980ba802713ec00080130b22164c00b84e9004218ac00d80431015008627484c50026005c0a68591000a000406f82830a62008403883a280430524b388090802f001400084fd006a04a427f84e9002a0fcc23b8b6b17be049c01180e711b6269c6a086471a71004e00284fd006a04a43f38017089a13fc6358b6b019e0d8c0098045048613a44498d39028e20bcabe4017889a08d42ca87bf029a1f9c27e812918d62dac1b18225008a041c4498163105e13a469c957d028d003e011815e8003003c000803b002e0a544cd401781c6003e01d8001001e005c266838d09f6008401e95971501008627d838d007a071c1d88897118e08e499b844b083a2d0400fc15701c24ccc64c40178252133c26684eb0a0213ec00b8295077a0de41df801f122e0fec01a93370896034c20e81ab004200943ba8104803f046422c40178a0226d427d84c5099a0e6ca3c81091319003e0008017007600d4094876b000a003c1cc84cf09d614041c789b505020e1401e8093112620bc00f84130112238c0f2401f87f6009c5dd8b410f0d003e000803b0a02003a000c03b099e133400080850bc6007c95c88dd071e011c4b9811704d6018a00fc001010a0c9401d802b098a133404c8035003e00b401e839b28f200fc0848050807f039c644808f09261f44a3f87e1174900b61dc8000803f13f40234001807600ac267809900020e3c1bc801f1912133c01a899d09fa073c2648024803f00d4543802d0136238a000c03b099e026401a8001003e001402c841b18f5007e01e801f2b2e01645408752800300ec01584cf098a133404c8035007e01040028001012e2a1c4584041807a565c1cd836128f2007c54081090fd900fe01d84cd099e00fc22680630a5e0a4c02e88dd003f13f400f403f80c61334072844d00ba01ac002801f89d2007c0e0402b806a00ec04c81cb099a133c0158085007e039c1408209064a04a41c68399008e036401e8c890e2a09fc5d98893112a) (ReplayFast.packedGroup 3 0x2c00280090002003c0098007003a007c06483a5145e06ec070837918c6265c00180f1102e006c1194003819219941d287c300f200844358889129e000c144922704f1008641d81f902f64b4a00fc00b003e002200ec0e10cca072c0dd85390212012c64c801b003a007e0d4837918c5007606483a5053a03b200dc1630b35004e14a8008801f0fec07080d7003650cc47c8907103623cc93185410f86199401c80a92d5a032493e9497051217342f694bf10c247c445595030c3e0cc437b8110801b002c0048c8f01ae0de4630400b89f60016004800509fa003c0118bdd001a005c1c383b90025001600780090002)) (q (ReplayFast.packedGroup 2 0x1a002c3b90a0200141669256800b0ee40028034800f13fc01188b0800b00041a2835100460c944bd887d1161000e281800180120e3400180170012000414a8019000d000e000800b00120e345f34001801600040018cb5027e038451f8a43002e00240d380768007002c00480030022055a001c00d002e) (q (ReplayFast.packedGroup 1 0x52003c007016e02aa004c003005e0294041805f09fe00140018505007a008c0328c890156320ca3f80b0800f040c01e40058772000400283250a0a) (ReplayFast.packedGroup 0 0x4282800300ce008c27f80050012000c003838d071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33824 : (runProg 6 (evenMask 217) (s33824,get4 s33824 0) p33824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h84 h86 h88 h94 h98 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3342,Z6852,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z4204 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z5147,Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R Z6056 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3585,(R Z7111 u40 40),(R Z164 u20 20)⟩,⟨Z1141,Z4464,Z1141,Z1141⟩,⟨Z2063,(R (R Z5272 u20 20) u84 84),Z2063,Z2063⟩,⟨Z2855,(R Z6212 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3765,(R (R Z7292 u82 82) u118 118),Z406⟩,⟨Z1356,(R Z4742 u38 38),Z1356,Z1356⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5659,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6466 u40 40),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4002,Z7675,Z579⟩,⟨(R u94 Z1533 94),(R Z4970 u38 38),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5832,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3210 94),(R Z6696 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R (R (R Z6907 u70 70) u82 82) u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z4230 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R Z5208 u20 20) u84 84),Z1886,Z1886⟩,⟨Z2678,(R Z6102 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R Z7175 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4560,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2080,(R (R Z5298 u20 20) u84 84),Z2080,Z2080⟩,⟨(R u49 Z2914 49),Z6246,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R (R Z7444 u85 85) u98 98),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z4778 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2318,Z5726,Z2318,Z2318⟩,⟨(R Z3094 u44 44),(R (R Z6544 u40 40) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4052,(R (R (R Z7752 u40 40) u98 98) u118 118),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5012 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2516 49),(R Z5887 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),(R Z6728 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z6979 u70 70),(R u1 Z42 1)⟩,⟨Z810,(R (R Z4250 u20 20) u84 84),Z810,Z810⟩,⟨Z1952,(R (R Z5231 u20 20) u84 84),Z1952,Z1952⟩,⟨(R u49 Z2712 49),(R Z6143 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3682,(R Z7224 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R Z4616 u38 38),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5456,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2958 113),(R Z6300 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3863,(R Z7576 u118 118),(R Z484 u42 42)⟩,⟨(R Z1420 u20 20),Z4877,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2364,(R Z5759 u38 38),Z2364,Z2364⟩,⟨(R u108 Z3116 108),Z6579,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4110,(R Z7820 u40 40),(R u79 Z657 79)⟩,⟨Z1659,Z5045,Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z5968,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z113,Z3519,(R Z7035 u70 70),Z113⟩,⟨(R Z939 u20 20),(R Z4388 u38 38),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2009,(R (R (R Z5249 u20 20) u38 38) u84 84),Z2009,Z2009⟩,⟨(R u63 Z2811 63),(R (R Z6176 u82 82) u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,(R (R Z7254 u82 82) u98 98),(R u79 Z343 79)⟩,⟨Z1308,Z4696,Z1308,Z1308⟩,⟨(R u108 Z2217 108),Z5547,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3003 106),(R Z6410 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3918,(R Z7646 u98 98),(R u15 Z518 15)⟩,⟨Z1447,(R (R Z4923 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2388,(R Z5804 u38 38),Z2388,Z2388⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4156 u38 38),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1783,(R (R Z5065 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6018,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z6820,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R Z6866 u40 40),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z4211 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 Z1849 108),Z5155,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2647,(R Z6068 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z174,Z3595,(R Z7128 u98 98),Z174⟩,⟨(R Z1154 u24 24),Z4500,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2067,(R (R Z5276 u20 20) u84 84),Z2067,Z2067⟩,⟨(R Z2881 u24 24),(R Z6224 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,(R (R Z7355 u40 40) u98 98),(R u1 Z415 1)⟩,⟨Z1369,Z4754,Z1369,Z1369⟩,⟨(R u108 Z2286 108),(R Z5708 u38 38),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3056 127),Z6482,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4016 u38 38),(R Z7685 u118 118),(R Z589 u44 44)⟩,⟨(R u94 Z1538 94),Z4978,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2477 u44 44),Z5856,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3222 94),Z6706,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z6916 u70 70) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R (R Z4236 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R (R Z5212 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2685,Z6108,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z212 1),Z3642,(R (R Z7190 u82 82) u85 85),(R u1 Z212 1)⟩,⟨Z1235,Z4576,Z1235,Z1235⟩,⟨Z2095,(R (R Z5303 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u49 Z2927 49),Z6260,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3831,(R (R Z7450 u85 85) u98 98),Z459⟩,⟨Z1397,(R (R Z4783 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2338,Z5743,Z2338,Z2338⟩,⟨Z3099,(R Z6555 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4068,(R (R Z7766 u98 98) u118 118),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5020,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2521 49),Z5922,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),Z6735,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R (R (R Z6994 u40 40) u70 70) u98 98),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4320,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z5235 u20 20) u84 84),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,(R Z7229 u82 82),(R u15 Z308 15)⟩,⟨Z1286,Z4644,Z1286,Z1286⟩,⟨(R u106 Z2169 106),Z5482,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2976,(R (R Z6311 u85 85) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u106 Z492 106),Z3873,(R Z7594 u98 98),(R u106 Z492 106)⟩,⟨Z1426,(R (R Z4904 u20 20) u84 84),Z1426,Z1426⟩,⟨(R u106 Z2375 106),Z5774,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3125 63),Z6592,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,Z4119,(R (R Z7832 u40 40) u118 118),Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z5980,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),(R (R Z6783 u85 85) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R (R Z7043 u82 82) u98 98),(R u65 Z118 65)⟩,⟨Z960,Z4404,Z960,Z960⟩,⟨Z2016,(R (R Z5258 u20 20) u84 84),Z2016,Z2016⟩,⟨(R u63 Z2821 63),(R Z6188 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z353,Z3742,(R Z7261 u82 82),Z353⟩,⟨Z1317,Z4712,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5556 u38 38),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6424 u40 40),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3958,(R Z7651 u98 98),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),(R (R Z4927 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2392 106),(R Z5809 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3175,(R Z6640 u40 40),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4172,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R (R Z5070 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2596 49),Z6028,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3316,Z6826,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,Z6878,(R u1 Z16 1)⟩,⟨(R u79 Z753 79),(R (R Z4215 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,(R Z5161 u38 38),Z1854,Z1854⟩,⟨Z2658,(R Z6080 u70 70),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u84 84),Z3615,(R Z7136 u98 98),(R Z188 u84 84)⟩,⟨Z1174,(R Z4519 u38 38),Z1174,Z1174⟩,⟨Z2071,(R (R (R Z5282 u20 20) u38 38) u84 84),Z2071,Z2071⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6228 u82 82) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3799,(R (R Z7424 u85 85) u98 98),(R u1 Z424 1)⟩,⟨Z1376,(R (R Z4769 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2300,Z5716,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4030,(R Z7735 u98 98),(R u108 Z600 108)⟩,⟨(R u94 Z1542 94),Z5002,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u108 Z2497 108),Z5865,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3234 63),(R Z6713 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R (R Z6934 u70 70) u85 85),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R (R Z4240 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,(R (R Z5220 u20 20) u84 84),Z1901,Z1901⟩,⟨(R Z2695 u84 84),Z6124,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3651,(R (R (R Z7200 u82 82) u85 85) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1251,Z4584,Z1251,Z1251⟩,⟨(R Z2105 u42 42),(R (R Z5307 u20 20) u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2940 113),Z6282,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z470,Z3847,(R (R Z7459 u85 85) u118 118),Z470⟩,⟨Z1404,(R Z4850 u38 38),Z1404,Z1404⟩,⟨Z2343,Z5749,Z2343,Z2343⟩,⟨(R u108 Z3107 108),(R (R Z6562 u98 98) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4084,(R (R Z7780 u40 40) u118 118),(R u15 Z633 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5028 u38 38),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2527 113),Z5942,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z6747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R (R Z7002 u40 40) u70 70),(R u1 Z90 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4340,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1989,(R (R Z5239 u20 20) u84 84),Z1989,Z1989⟩,⟨Z2764,Z6160,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z318 15),Z3704,(R Z7234 u82 82),(R u15 Z318 15)⟩,⟨Z1291,Z4676,Z1291,Z1291⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5532,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2989 u42 42),(R (R Z6322 u40 40) u85 85),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z3879,Z7604,(R u106 Z501 106)⟩,⟨Z1436,(R Z4912 u38 38),Z1436,Z1436⟩,⟨(R u106 Z2379 106),Z5782,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3136 63),Z6600,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z682,(R (R Z4123 u20 20) u84 84),Z682,Z682⟩,⟨(R (R Z1733 u38 38) u42 42),Z5055,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2544 49),(R Z5992 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R Z6792 u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,(R (R Z7051 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R Z966 u84 84),Z4418,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2028,(R (R Z5263 u20 20) u84 84),Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R Z6198 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3756,(R (R Z7274 u40 40) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,Z4724,Z1324,Z1324⟩,⟨(R u108 Z2273 108),Z5573,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3019 63),Z6440,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3978,(R Z7658 u118 118),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R (R Z4932 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2401,(R Z5813 u38 38),Z2401,Z2401⟩,⟨Z3188,Z6659,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z735 15),Z4188,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R Z5106 u38 38),Z1812,Z1812⟩,⟨(R u49 Z2609 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R Z6840 u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R (R Z6884 u70 70) u82 82),(R u65 Z21 65)⟩,⟨Z758,(R (R (R Z4219 u20 20) u38 38) u84 84),Z758,Z758⟩,⟨(R u108 Z1864 108),Z5168,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2668,(R Z6092 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R Z192 u84 84),Z3619,Z7144,(R Z192 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4548,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2076,(R (R Z5288 u20 20) u84 84),Z2076,Z2076⟩,⟨(R u88 Z2904 88),(R Z6234 u85 85),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R Z7430 u85 85),(R u65 Z440 65)⟩,⟨Z1387,(R (R Z4773 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2312,(R Z5721 u38 38),Z2312,Z2312⟩,⟨Z3082,(R Z6539 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z606 108),Z4040,(R Z7745 u98 98),(R u108 Z606 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5007,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2510 49),Z5874,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R (R Z6721 u70 70) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R (R Z6972 u70 70) u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R (R Z4244 u20 20) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1919,(R (R Z5225 u20 20) u84 84),Z1919,Z1919⟩,⟨(R Z2699 u84 84),Z6135,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3663,(R Z7218 u82 82),(R Z269 u38 38)⟩,⟨Z1262,(R Z4600 u38 38),Z1262,Z1262⟩,⟨(R u106 Z2113 106),(R (R Z5311 u20 20) u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2952 113),(R Z6288 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z480,Z3858,Z7569,Z480⟩,⟨Z1413,Z4864,Z1413,Z1413⟩,⟨Z2348,(R Z5755 u38 38),Z2348,Z2348⟩,⟨Z3112,(R Z6567 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),Z4098,(R Z7794 u118 118),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5035,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2531 113),Z5960,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z6755 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R (R Z7019 u40 40) u70 70),(R u1 Z101 1)⟩,⟨(R Z889 u22 22),Z4368,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5245 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6168,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3721,(R (R Z7248 u82 82) u98 98),(R u79 Z334 79)⟩,⟨Z1298,Z4684,Z1298,Z1298⟩,⟨(R Z2210 u44 44),Z5539,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z2994 106),(R Z6340 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z506,Z3885,(R Z7632 u118 118),Z506⟩,⟨Z1443,Z4918,Z1443,Z1443⟩,⟨Z2383,(R Z5790 u38 38),Z2383,Z2383⟩,⟨(R u127 Z3151 127),Z6615,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4136,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5060 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2548 49),Z6000,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z6814,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z146,Z3572,Z7098,Z146⟩,⟨Z1038,Z4448,Z1038,Z1038⟩,⟨Z2059,(R (R Z5267 u20 20) u84 84),Z2059,Z2059⟩,⟨(R u127 Z2847 127),(R Z6204 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3761,(R Z7287 u82 82),(R u88 Z396 88)⟩,⟨(R Z1338 u82 82),Z4733,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2278 108),Z5607,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3030 63),(R Z6454 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z565,Z3992,(R Z7669 u40 40),Z565⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z4936 u20 20) u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3199 u30 30),(R Z6668 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4198 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5138,Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6040 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R (R Z6846 u98 98) u118 118),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z6854 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z4206 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1834,(R Z5148 u38 38),Z1834,Z1834⟩,⟨(R u113 Z2635 113),(R (R Z6062 u70 70) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3589,Z7115,(R Z165 u20 20)⟩,⟨Z1142,Z4468,Z1142,Z1142⟩,⟨Z2064,(R (R Z5273 u20 20) u84 84),Z2064,Z2064⟩,⟨Z2859,(R Z6219 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R (R Z7297 u85 85) u98 98),(R u1 Z408 1)⟩,⟨Z1361,Z4746,Z1361,Z1361⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5660,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6468 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,Z4006,Z7682,Z586⟩,⟨(R u94 (R u86 Z1534 86) 94),Z4973,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨(R u94 Z3213 94),Z6700,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,(R (R (R Z6910 u40 40) u70 70) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R (R Z4231 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1891,(R (R Z5209 u20 20) u84 84),Z1891,Z1891⟩,⟨Z2679,(R Z6104 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R Z7176 u82 82),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4568,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2081,(R (R Z5299 u20 20) u84 84),Z2081,Z2081⟩,⟨(R u49 Z2920 49),Z6248,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3828,(R (R Z7445 u85 85) u98 98),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z4780 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2319,Z5728,Z2319,Z2319⟩,⟨(R Z3095 u44 44),(R Z6546 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z612,(R (R Z4054 u20 20) u84 84),(R (R Z7753 u40 40) u98 98),Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5013,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2517 49),Z5890,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3250 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R (R Z6980 u70 70) u118 118),(R u1 Z43 1)⟩,⟨Z811,(R (R Z4251 u20 20) u84 84),Z811,Z811⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z5232 u20 20) u84 84),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u49 Z2713 49),(R Z6144 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z300,Z3683,(R (R Z7225 u82 82) u118 118),Z300⟩,⟨Z1282,(R Z4620 u38 38),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5460,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2965,(R Z6302 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u42 42),Z3864,(R Z7588 u98 98),(R Z485 u42 42)⟩,⟨Z1421,Z4890,Z1421,Z1421⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5760 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u108 Z3117 108),Z6580,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4112,(R Z7827 u40 40),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5970 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z6763 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R (R Z7038 u82 82) u85 85),(R u65 Z115 65)⟩,⟨(R Z940 u20 20),Z4392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2010,(R (R Z5254 u20 20) u84 84),Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z6182 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3737,(R (R (R Z7255 u82 82) u98 98) u118 118),(R u79 Z344 79)⟩,⟨(R Z1311 u30 30),Z4704,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2223 108),(R Z5553 u38 38),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3005 106),(R Z6412 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3922,(R Z7648 u98 98),(R u15 Z519 15)⟩,⟨Z1464,(R (R Z4924 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2389,(R Z5805 u38 38),Z2389,Z2389⟩,⟨(R u127 Z3163 127),(R Z6631 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4158,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1785,(R (R Z5067 u20 20) u84 84),Z1785,Z1785⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6020,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨(R u127 Z3298 127),Z6821,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R (R Z6867 u40 40) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4212 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1850,Z5156,Z1850,Z1850⟩,⟨Z2652,(R (R Z6074 u40 40) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z178,Z3596,(R (R Z7130 u40 40) u98 98),Z178⟩,⟨(R u88 Z1161 88),Z4502,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2068,(R (R (R Z5277 u20 20) u38 38) u84 84),Z2068,Z2068⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6225 u82 82) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R Z7363 u40 40),(R u1 Z420 1)⟩,⟨Z1370,Z4757,Z1370,Z1370⟩,⟨(R u108 Z2287 108),Z5711,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3057 127),Z6484,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4018,Z7686,(R Z590 u44 44)⟩,⟨(R u94 Z1539 94),Z4986,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2478 u40 40),Z5857,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3224 u118 118),Z6708,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R Z6919 u70 70),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R (R Z4237 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5213 u20 20) u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2687,(R Z6110 u85 85),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z213 1),Z3644,(R (R Z7194 u82 82) u85 85),(R u1 Z213 1)⟩,⟨Z1236,Z4578,Z1236,Z1236⟩,⟨Z2096,(R (R Z5304 u20 20) u84 84),Z2096,Z2096⟩,⟨(R u49 Z2929 49),Z6264,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z460,Z3832,(R (R (R Z7451 u85 85) u98 98) u118 118),Z460⟩,⟨Z1398,Z4816,Z1398,Z1398⟩,⟨Z2339,Z5744,Z2339,Z2339⟩,⟨(R u108 Z3100 108),(R Z6556 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4072,(R Z7767 u98 98),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5024 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5926 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z6738 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3488,(R (R Z6995 u70 70) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4324,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R Z5236 u20 20) u84 84),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2743 113),Z6156,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,(R Z7230 u82 82),(R u15 Z309 15)⟩,⟨Z1287,Z4646,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5495,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2978,(R (R Z6312 u85 85) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z497,Z3874,(R Z7596 u98 98),Z497⟩,⟨Z1427,Z4907,Z1427,Z1427⟩,⟨Z2376,Z5775,Z2376,Z2376⟩,⟨(R u63 Z3126 63),(R Z6594 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,Z4120,Z7841,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5051,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5982,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z6784 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R Z7044 u82 82),(R u65 Z126 65)⟩,⟨Z961,Z4408,Z961,Z961⟩,⟨Z2024,(R (R (R Z5259 u20 20) u38 38) u84 84),Z2024,Z2024⟩,⟨(R u63 Z2824 63),(R (R Z6194 u82 82) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3745,(R Z7262 u82 82),Z354⟩,⟨Z1318,Z4716,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5558 u38 38),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u106 Z3010 106),Z6428,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z544 79),Z3963,(R Z7653 u40 40),(R u79 Z544 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z4928 u20 20) u38 38) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2393 106),(R Z5810 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3177,(R Z6644 u40 40),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4176,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R (R Z5071 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z6030 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z6827 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z6880,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R Z4216 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1861 108),(R Z5163 u38 38),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2659,(R Z6087 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z189,Z3616,(R Z7138 u40 40),Z189⟩,⟨(R Z1181 u85 85),Z4522,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2072,(R (R (R Z5283 u20 20) u38 38) u84 84),Z2072,Z2072⟩,⟨(R u88 Z2892 88),(R Z6230 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3800,(R Z7426 u85 85),(R u1 Z426 1)⟩,⟨Z1377,(R (R Z4770 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2302,(R Z5717 u38 38),Z2302,Z2302⟩,⟨Z3068,(R Z6534 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4032,(R Z7737 u98 98),(R u108 Z601 108)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5003 u38 38),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u108 Z2498 108),Z5870,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3235 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z6959 u70 70),Z35⟩,⟨(R u79 Z787 79),(R (R Z4241 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1905,(R (R Z5221 u20 20) u84 84),Z1905,Z1905⟩,⟨(R Z2696 u84 84),(R Z6130 u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z249,Z3652,(R (R Z7201 u82 82) u85 85),Z249⟩,⟨Z1254,Z4588,Z1254,Z1254⟩,⟨(R Z2107 u42 42),(R (R Z5308 u20 20) u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2943 113),Z6284,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z471,Z3848,(R (R Z7471 u40 40) u85 85),Z471⟩,⟨Z1406,Z4855,Z1406,Z1406⟩,⟨Z2344,Z5751,Z2344,Z2344⟩,⟨Z3108,(R (R Z6563 u98 98) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4086 u38 38),(R Z7781 u40 40),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5030,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2528 113),(R Z5954 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z6751 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7005 u70 70),(R u1 Z91 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4348,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1990,(R (R Z5241 u20 20) u84 84),Z1990,Z1990⟩,⟨(R Z2774 u38 38),(R Z6162 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3706,(R Z7235 u82 82),(R u15 Z320 15)⟩,⟨Z1292,Z4678,Z1292,Z1292⟩,⟨Z2189,(R Z5533 u38 38),Z2189,Z2189⟩,⟨(R Z2990 u42 42),(R (R Z6323 u40 40) u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3880,(R (R Z7616 u40 40) u118 118),(R u106 Z503 106)⟩,⟨Z1439,Z4915,Z1439,Z1439⟩,⟨(R u106 Z2380 106),Z5784,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3137 63),(R Z6604 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z684,(R (R Z4124 u20 20) u84 84),Z684,Z684⟩,⟨(R (R Z1734 u38 38) u42 42),Z5056,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2545 49),Z5994,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z6806,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7052 u82 82),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z4428,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R (R Z5264 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z6200 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3758,(R (R Z7275 u40 40) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1326 94),Z4726,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 Z2274 108),Z5577,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3023 63),(R Z6442 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3980,Z7659,(R u79 Z556 79)⟩,⟨Z1492,(R (R Z4933 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5814 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3189,Z6664,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4194 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1813,Z5109,Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R (R Z6841 u40 40) u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R (R Z6891 u70 70) u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4220 u20 20) u38 38) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1867 u98 98),Z5178,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2669 u20 20),(R (R Z6095 u70 70) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z193 u84 84),Z3620,(R Z7155 u40 40),(R Z193 u84 84)⟩,⟨(R u88 Z1217 88),Z4550,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2077,(R (R Z5289 u20 20) u84 84),Z2077,Z2077⟩,⟨(R u88 Z2905 88),(R Z6236 u85 85),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R Z7431 u85 85),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z4774 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2313,(R Z5722 u38 38),Z2313,Z2313⟩,⟨Z3086,(R Z6540 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z607 108),Z4044,(R (R Z7748 u40 40) u98 98),(R u108 Z607 108)⟩,⟨(R u94 Z1549 94),Z5008,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2511 49),(R Z5879 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z6722 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z6973 u70 70),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R (R Z4246 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1920,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1920,Z1920⟩,⟨Z2700,Z6136,Z2700,Z2700⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3666,(R (R Z7220 u40 40) u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1264,(R Z4602 u38 38),Z1264,Z1264⟩,⟨(R u106 Z2115 106),(R (R Z5312 u20 20) u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3860,(R Z7571 u40 40),(R Z481 u42 42)⟩,⟨(R Z1415 u20 20),(R Z4870 u38 38),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2351,(R Z5756 u38 38),Z2351,Z2351⟩,⟨(R u108 Z3113 108),(R Z6568 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4100,Z7795,(R u79 Z647 79)⟩,⟨(R u94 Z1645 94),Z5042,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2532 113),(R Z5962 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3262 127),(R (R Z6757 u40 40) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R (R Z7021 u40 40) u70 70),(R u1 Z102 1)⟩,⟨Z917,Z4378,Z917,Z917⟩,⟨(R Z2002 u40 40),(R (R Z5246 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6170 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3722,(R (R (R Z7250 u40 40) u82 82) u98 98),(R u79 Z335 79)⟩,⟨Z1302,Z4688,Z1302,Z1302⟩,⟨(R Z2211 u44 44),Z5541,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2995,(R Z6346 u85 85),Z2995,Z2995⟩⟩,⟨⟨Z512,Z3886,(R Z7643 u98 98),Z512⟩,⟨(R Z1444 u84 84),Z4919,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2385 106),(R Z5791 u38 38),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4140,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,(R (R Z5062 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z6004 u40 40),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z6815,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z150,Z3575,(R Z7100 u40 40),Z150⟩,⟨(R Z1046 u22 22),Z4452,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2060,(R (R (R Z5268 u20 20) u38 38) u84 84),Z2060,Z2060⟩,⟨(R u127 Z2849 127),(R (R Z6206 u40 40) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z398 88),Z3762,(R Z7289 u82 82),(R u88 Z398 88)⟩,⟨Z1341,(R (R Z4734 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5621 u38 38),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3031 63),(R Z6455 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z567,Z3994,(R Z7670 u40 40),Z567⟩,⟨(R u94 Z1530 94),Z4955,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3200 u30 30),Z6672,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4199 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z5139 u38 38),Z1818,Z1818⟩,⟨(R u113 Z2624 113),(R Z6050 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R Z6847 u98 98),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z6855,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R Z4209 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5152,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2636 113),(R (R Z6063 u70 70) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3591,(R Z7116 u118 118),(R Z167 u20 20)⟩,⟨Z1148,Z4470,Z1148,Z1148⟩,⟨Z2065,(R (R Z5274 u20 20) u84 84),Z2065,Z2065⟩,⟨Z2860,(R Z6220 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),Z3773,(R Z7333 u98 98),(R u1 Z411 1)⟩,⟨Z1364,Z4747,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5683,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3050 127),Z6472,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4009,(R Z7683 u118 118),(R Z587 u44 44)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4974,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5834,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u94 Z3216 94),(R Z6702 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R (R Z6913 u70 70) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R Z4232 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R (R Z5210 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2681,Z6106,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z3639,(R (R Z7181 u40 40) u82 82),(R u1 Z207 1)⟩,⟨(R u88 Z1228 88),Z4572,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2082,(R (R Z5300 u20 20) u84 84),Z2082,Z2082⟩,⟨(R u49 Z2921 49),(R Z6254 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R (R (R Z7446 u40 40) u85 85) u98 98),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z4781 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2326,Z5739,Z2326,Z2326⟩,⟨(R Z3096 u44 44),(R Z6547 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4056 u20 20) u84 84),(R Z7763 u98 98),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5017,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R Z5915 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6730 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z6981 u70 70),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4252 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z5233 u20 20) u84 84),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u49 Z2717 49),Z6147,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3684,(R Z7226 u82 82),(R u15 Z302 15)⟩,⟨Z1283,Z4636,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5469,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2966,(R Z6304 u85 85),Z2966,Z2966⟩⟩,⟨⟨Z486,Z3866,(R (R Z7590 u40 40) u98 98),Z486⟩,⟨Z1423,Z4893,Z1423,Z1423⟩,⟨(R (R Z2370 u38 38) u42 42),Z5763,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3119,Z6588,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4116,(R (R Z7830 u40 40) u118 118),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5047,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5972 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R Z6777 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7040 u82 82),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),Z4400,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2013,(R (R Z5255 u20 20) u84 84),Z2013,Z2013⟩,⟨(R u63 Z2815 63),(R Z6184 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,(R (R Z7256 u82 82) u98 98),(R u79 Z346 79)⟩,⟨(R Z1314 u30 30),Z4708,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2224 108),(R Z5554 u38 38),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3006,Z6414,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z525 15),Z3931,(R Z7649 u98 98),(R u15 Z525 15)⟩,⟨Z1465,(R (R Z4925 u20 20) u84 84),Z1465,Z1465⟩,⟨Z2390,(R Z5806 u38 38),Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z6632 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4160,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,(R (R Z5068 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2594,(R Z6022 u118 118),Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z6822 u40 40),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R Z6868 u40 40),(R u1 Z14 1)⟩,⟨(R u79 Z751 79),(R (R Z4213 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1852 108),(R Z5159 u38 38),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2653,(R Z6078 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z180,Z3613,(R Z7131 u98 98),Z180⟩,⟨(R u88 Z1162 88),Z4508,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2069,(R (R (R Z5279 u20 20) u38 38) u84 84),Z2069,Z2069⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6226 u82 82) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3795,(R Z7411 u85 85),(R u1 Z421 1)⟩,⟨Z1371,(R Z4759 u38 38),Z1371,Z1371⟩,⟨(R u108 Z2293 108),Z5713,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3061 127),(R Z6486 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4020,(R Z7687 u118 118),(R Z591 u44 44)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z4987,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5859,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R Z6710 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z6920 u70 70),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R (R Z4238 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1899,(R (R Z5214 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2690,(R Z6112 u85 85),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R (R (R Z7195 u40 40) u82 82) u85 85),(R u65 Z233 65)⟩,⟨Z1239,Z4580,Z1239,Z1239⟩,⟨Z2099,(R (R Z5305 u20 20) u84 84),Z2099,Z2099⟩,⟨(R u49 Z2930 49),Z6272,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z462,Z3842,(R (R Z7454 u40 40) u85 85),Z462⟩,⟨Z1400,Z4821,Z1400,Z1400⟩,⟨Z2341,Z5747,Z2341,Z2341⟩,⟨(R u108 Z3105 108),(R Z6558 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4076,(R (R Z7768 u98 98) u118 118),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5025 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5927 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6739,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R (R Z6998 u70 70) u98 98),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4332,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R Z5237 u20 20) u84 84),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6158,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3701,(R (R Z7231 u40 40) u82 82),(R u15 Z315 15)⟩,⟨Z1288,Z4648,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5504,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2983,(R Z6314 u85 85),Z2983,Z2983⟩⟩,⟨⟨(R u106 Z498 106),Z3875,Z7601,(R u106 Z498 106)⟩,⟨Z1430,Z4910,Z1430,Z1430⟩,⟨Z2377,Z5779,Z2377,Z2377⟩,⟨(R u63 Z3127 63),(R Z6595 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R (R Z4121 u20 20) u84 84),Z7850,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z5984,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R (R Z6786 u40 40) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R (R Z7046 u40 40) u82 82),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),Z4410,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2025,(R (R Z5260 u20 20) u84 84),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R (R Z6195 u82 82) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3746,(R (R Z7263 u82 82) u118 118),Z364⟩,⟨(R u94 Z1320 94),Z4720,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5562,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3013,Z6435,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),Z3966,Z7656,(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),(R (R Z4929 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2394,(R Z5811 u38 38),Z2394,Z2394⟩,⟨Z3182,(R (R Z6647 u40 40) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),Z4178,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z5072 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6031 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6828,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R Z6881 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R (R Z4217 u20 20) u38 38) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z1862 108),(R Z5164 u38 38),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2661,(R Z6088 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R Z190 u84 84),Z3617,Z7139,(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4534,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2073,(R (R (R Z5284 u20 20) u38 38) u84 84),Z2073,Z2073⟩,⟨(R u88 Z2895 88),(R Z6231 u82 82),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R (R Z7427 u40 40) u85 85),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z4771 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2303,(R Z5719 u38 38),Z2303,Z2303⟩,⟨Z3071,(R Z6536 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z604 108),Z4036,(R (R Z7739 u98 98) u118 118),(R u108 Z604 108)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5004,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2504,Z5871,Z2504,Z2504⟩,⟨(R u63 Z3237 63),(R Z6718 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R (R Z6961 u70 70) u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R Z4242 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1906,(R (R Z5222 u20 20) u84 84),Z1906,Z1906⟩,⟨(R Z2697 u84 84),(R Z6131 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z258,Z3654,(R Z7215 u82 82),Z258⟩,⟨Z1259,(R Z4592 u38 38),Z1259,Z1259⟩,⟨(R Z2108 u42 42),(R (R Z5309 u20 20) u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6285 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z473,Z3849,(R Z7487 u85 85),Z473⟩,⟨Z1407,(R Z4859 u38 38),Z1407,Z1407⟩,⟨Z2345,Z5752,Z2345,Z2345⟩,⟨(R u108 Z3109 108),(R (R Z6564 u98 98) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z643,(R Z4088 u38 38),Z7791,Z643⟩,⟨(R Z1629 u30 30),Z5031,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2529 113),(R Z5956 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z6752 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7006 u70 70),(R u1 Z92 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4356,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1993,(R (R Z5243 u20 20) u84 84),Z1993,Z1993⟩,⟨(R Z2775 u22 22),(R Z6163 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3716,(R (R Z7236 u82 82) u118 118),(R u79 Z328 79)⟩,⟨Z1296,Z4680,Z1296,Z1296⟩,⟨Z2203,Z5537,Z2203,Z2203⟩,⟨(R Z2991 u42 42),(R Z6335 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3881,(R Z7617 u40 40),(R u106 Z504 106)⟩,⟨(R Z1441 u84 84),Z4916,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u106 Z2381 106),Z5785,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3138 63),Z6607,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z686,Z4132,Z686,Z686⟩,⟨(R Z1735 u38 38),(R (R Z5058 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6808 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3560,Z7095,Z139⟩,⟨Z969,Z4432,Z969,Z969⟩,⟨Z2057,(R (R Z5265 u20 20) u84 84),Z2057,Z2057⟩,⟨(R u127 Z2841 127),(R Z6202 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3759,(R (R (R Z7276 u40 40) u82 82) u118 118),(R u88 Z385 88)⟩,⟨(R u94 Z1327 94),Z4728,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 Z2275 108),(R Z5589 u38 38),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3024 63),(R Z6444 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3982 u20 20) u84 84),Z7664,(R u79 Z557 79)⟩,⟨(R Z1499 u85 85),(R (R Z4934 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5815 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R Z6666 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4196 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,Z5116,Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R Z6844 u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R (R Z6904 u70 70) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R Z4222 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5179,Z1871,Z1871⟩,⟨(R Z2670 u20 20),(R Z6098 u70 70),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z194,Z3632,(R Z7157 u40 40),Z194⟩,⟨(R u88 Z1218 88),(R Z4554 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2078,(R (R Z5290 u20 20) u84 84),Z2078,Z2078⟩,⟨(R Z2906 u118 118),Z6242,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R (R Z7432 u85 85) u118 118),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R Z4775 u20 20) u38 38) u84 84),Z1389,Z1389⟩,⟨Z2314,(R Z5723 u38 38),Z2314,Z2314⟩,⟨(R Z3092 u44 44),(R (R Z6541 u40 40) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4046,(R (R Z7750 u40 40) u98 98),(R u108 Z609 108)⟩,⟨Z1553,Z5009,Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z5882,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R (R Z6724 u40 40) u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R (R Z6975 u40 40) u70 70),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R (R Z4248 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,(R (R Z5227 u20 20) u84 84),Z1922,Z1922⟩,⟨(R u49 Z2706 49),Z6139,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3668,(R Z7221 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1265,(R Z4608 u38 38),Z1265,Z1265⟩,⟨Z2125,Z5418,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6292,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3861,Z7574,(R Z482 u42 42)⟩,⟨(R Z1416 u20 20),(R Z4872 u38 38),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2352,(R Z5757 u38 38),Z2352,Z2352⟩,⟨(R u108 Z3114 108),Z6572,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4104,(R Z7800 u40 40),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5043,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2533 113),(R Z5964 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R Z6760 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z7031 u70 70),(R u1 Z103 1)⟩,⟨Z934,Z4380,Z934,Z934⟩,⟨Z2004,(R (R Z5247 u20 20) u84 84),Z2004,Z2004⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6172 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3724,(R (R Z7251 u82 82) u98 98),(R u79 Z340 79)⟩,⟨Z1303,Z4692,Z1303,Z1303⟩,⟨(R Z2212 u44 44),(R Z5542 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z2997 106),(R Z6348 u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3902,(R Z7644 u98 98),(R u15 Z513 15)⟩,⟨(R Z1445 u84 84),Z4920,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u106 Z2386 106),(R Z5792 u38 38),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3153 127),Z6620,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4144,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1770,(R (R Z5063 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2550 49),Z6008,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z6817,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z152,Z3578,Z7104,Z152⟩,⟨(R Z1048 u22 22),Z4456,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2061,(R (R Z5269 u20 20) u84 84),Z2061,Z2061⟩,⟨(R u127 Z2850 127),(R (R Z6208 u40 40) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z399 88),Z3763,(R (R Z7290 u82 82) u118 118),(R u88 Z399 88)⟩,⟨Z1343,Z4740,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5647,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3036 63),(R Z6456 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z576,Z3996,(R (R Z7671 u40 40) u118 118),Z576⟩,⟨(R u94 (R u86 Z1531 86) 94),Z4968,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5827,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3201 u30 30),Z6692,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4200 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,Z5144,Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R Z6052 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z6860,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4210 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5153,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2645,(R (R Z6064 u70 70) u98 98),Z2645,Z2645⟩⟩,⟨⟨Z172,Z3593,Z7117,Z172⟩,⟨(R Z1153 u24 24),Z4496,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2066,(R (R Z5275 u20 20) u84 84),Z2066,Z2066⟩,⟨Z2870,(R Z6222 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R Z7336 u40 40),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z4751 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u108 Z2285 108),Z5702,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3051 127),Z6480,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4012,Z7684,(R Z588 u44 44)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z4975,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5853,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u94 Z3219 94),(R Z6704 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R (R (R Z6915 u70 70) u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R (R Z4234 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R (R Z5211 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2684,Z6107,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z211 1),Z3641,(R (R Z7189 u82 82) u85 85),(R u1 Z211 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4573,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,(R (R Z5301 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6256 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z3830,(R (R Z7449 u85 85) u98 98),Z455⟩,⟨Z1395,(R (R Z4782 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2329,Z5740,Z2329,Z2329⟩,⟨(R Z3097 u44 44),(R Z6548 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4064,(R Z7765 u98 98),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5019,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),Z5918,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),(R Z6731 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R (R Z6992 u70 70) u98 98),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4316,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R Z5234 u20 20) u84 84),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3686,(R (R Z7228 u82 82) u98 98),(R u15 Z305 15)⟩,⟨Z1285,Z4638,Z1285,Z1285⟩,⟨(R u106 Z2168 106),(R Z5477 u38 38),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2972,(R (R Z6310 u85 85) u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u106 Z489 106),Z3868,(R Z7593 u98 98),(R u106 Z489 106)⟩,⟨Z1424,Z4900,Z1424,Z1424⟩,⟨(R (R Z2374 u38 38) u42 42),Z5764,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3124,Z6590,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4117,(R Z7831 u40 40),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5049,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5978,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R Z6781 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z7041 u82 82),(R u65 Z117 65)⟩,⟨Z943,Z4402,Z943,Z943⟩,⟨Z2015,(R (R Z5256 u20 20) u84 84),Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R Z6186 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3741,(R (R Z7258 u40 40) u82 82),Z349⟩,⟨(R u94 Z1315 94),Z4710,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2241,(R Z5555 u38 38),Z2241,Z2241⟩,⟨(R u106 Z3007 106),Z6416,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3938 u38 38),(R (R Z7650 u98 98) u118 118),(R u15 Z530 15)⟩,⟨(R Z1469 u30 30),(R (R Z4926 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2391 106),(R Z5807 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3166 127),(R Z6639 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4168,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R (R Z5069 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2595 49),(R Z6024 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),Z6825,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z6871,(R u1 Z15 1)⟩,⟨(R u79 Z752 79),(R (R Z4214 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z1853 108),(R Z5160 u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2655,(R Z6079 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z185,Z3614,(R Z7134 u98 98),Z185⟩,⟨(R u88 Z1165 88),(R Z4517 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2070,(R (R (R Z5281 u20 20) u38 38) u84 84),Z2070,Z2070⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6227 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3797,(R (R Z7416 u40 40) u85 85),(R u1 Z423 1)⟩,⟨Z1375,Z4764,Z1375,Z1375⟩,⟨Z2295,Z5715,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6488 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4028,(R (R Z7734 u40 40) u98 98),(R u108 Z595 108)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4990,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u108 Z2491 108),Z5861,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3233 63),(R Z6712 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R Z6926 u70 70),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R (R Z4239 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1900,(R (R Z5218 u20 20) u84 84),Z1900,Z1900⟩,⟨Z2694,Z6120,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R (R Z7198 u82 82) u85 85),(R u65 Z238 65)⟩,⟨Z1242,Z4581,Z1242,Z1242⟩,⟨(R Z2104 u42 42),(R (R Z5306 u20 20) u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z6280,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,Z3843,(R Z7458 u85 85),Z465⟩,⟨Z1401,Z4839,Z1401,Z1401⟩,⟨Z2342,Z5748,Z2342,Z2342⟩,⟨Z3106,(R Z6560 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z632 15),Z4080,(R Z7779 u40 40),(R u15 Z632 15)⟩,⟨Z1606,(R Z5027 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z5930,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R (R Z6999 u70 70) u98 98) u118 118),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4336 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1977,Z1977⟩,⟨Z2755,Z6159,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z317 15),Z3703,(R Z7232 u82 82),(R u15 Z317 15)⟩,⟨Z1290,Z4675,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5509,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2986 u42 42),(R Z6316 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),Z3878,Z7602,(R u106 Z500 106)⟩,⟨Z1433,Z4911,Z1433,Z1433⟩,⟨Z2378,Z5781,Z2378,Z2378⟩,⟨(R u63 Z3128 63),(R Z6596 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,(R (R Z4122 u20 20) u84 84),(R Z7852 u118 118),Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5990 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R Z6790 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z7050 u82 82),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),Z4412,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2027,(R (R Z5262 u20 20) u84 84),Z2027,Z2027⟩,⟨(R u127 Z2834 127),(R (R Z6196 u82 82) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3749,(R Z7264 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1321 94),Z4722,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5572,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z3976,Z7657,(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),(R (R Z4931 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2398,(R Z5812 u38 38),Z2398,Z2398⟩,⟨Z3185,(R Z6652 u40 40),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z733 15),Z4184,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1797,Z5104,Z1797,Z1797⟩,⟨(R u49 Z2608 49),(R Z6032 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3319,(R Z6839 u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z6882,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4218 u20 20) u38 38) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1863,Z5166,Z1863,Z1863⟩,⟨Z2664,(R Z6090 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z191 u84 84),Z3618,Z7142,(R Z191 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4542,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2074,(R (R Z5287 u20 20) u84 84),Z2074,Z2074⟩,⟨(R u88 Z2903 88),(R Z6232 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R Z7428 u85 85),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z4772 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2304,(R Z5720 u38 38),Z2304,Z2304⟩,⟨Z3073,(R Z6537 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z605,Z4038,(R Z7740 u98 98),Z605⟩,⟨(R u94 Z1545 94),Z5006,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R Z6719 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R Z6970 u70 70),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R (R Z4243 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1918,(R (R Z5224 u20 20) u84 84),Z1918,Z1918⟩,⟨(R Z2698 u84 84),(R Z6132 u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z268 u22 22),Z3661,(R (R Z7217 u82 82) u98 98),(R Z268 u22 22)⟩,⟨Z1260,(R Z4597 u38 38),Z1260,Z1260⟩,⟨(R u106 Z2110 106),(R (R Z5310 u20 20) u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2947 113),(R Z6286 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z476,Z3854,(R Z7568 u98 98),Z476⟩,⟨Z1410,Z4862,Z1410,Z1410⟩,⟨Z2347,(R Z5753 u38 38),Z2347,Z2347⟩,⟨(R u108 Z3111 108),(R Z6566 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4092,Z7793,(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5032,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),Z5959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R (R Z6754 u82 82) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R (R Z7007 u70 70) u118 118),(R u1 Z100 1)⟩,⟨(R Z888 u20 20),Z4364,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z5244 u20 20) u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6164 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨Z1297,Z4682,Z1297,Z1297⟩,⟨Z2204,Z5538,Z2204,Z2204⟩,⟨Z2992,(R Z6338 u85 85),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z505 106),Z3883,Z7631,(R u106 Z505 106)⟩,⟨(R Z1442 u84 84),Z4917,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2382,Z5788,Z2382,Z2382⟩,⟨(R u63 Z3140 63),Z6608,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,⟨(R Z1736 u42 42),(R (R Z5059 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),Z6809,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7097 u98 98),Z141⟩,⟨Z1037,(R Z4436 u38 38),Z1037,Z1037⟩,⟨Z2058,(R (R Z5266 u20 20) u84 84),Z2058,Z2058⟩,⟨(R u127 Z2846 127),(R Z6203 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z389 88),Z3760,(R (R Z7277 u40 40) u82 82),(R u88 Z389 88)⟩,⟨(R u94 Z1333 94),Z4732,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u108 Z2276 108),Z5598,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z562,(R (R Z3984 u20 20) u84 84),(R Z7667 u40 40),Z562⟩,⟨(R u94 Z1527 94),(R (R Z4935 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5816 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,(R Z6667 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4197 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1815,Z5127,Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R Z6038 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R Z6845 u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R (R Z6905 u70 70) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R Z4224 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z5182,Z1885,Z1885⟩,⟨(R Z2671 u20 20),(R Z6100 u70 70),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,Z7171,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4556 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2079,(R (R Z5291 u20 20) u84 84),Z2079,Z2079⟩,⟨Z2912,Z6244,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7433 u85 85),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z4776 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2315,(R Z5724 u38 38),Z2315,Z2315⟩,⟨Z3093,(R (R Z6543 u40 40) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z610 108),Z4048,(R (R Z7751 u40 40) u98 98),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5011,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z5886 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6727 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z6978 u70 70),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R (R Z4249 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,(R (R Z5229 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6140,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3680,(R Z7223 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R Z4612 u38 38),Z1273,Z1273⟩,⟨Z2135,(R Z5455 u38 38),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6298 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3862,Z7575,(R Z483 u42 42)⟩,⟨(R Z1418 u20 20),(R Z4874 u38 38),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2358,(R Z5758 u38 38),Z2358,Z2358⟩,⟨Z3115,(R Z6576 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4108,Z7816,(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5044,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2534 113),Z5966,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z6761 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R (R Z7034 u70 70) u118 118),(R u1 Z104 1)⟩,⟨Z936,Z4384,Z936,Z936⟩,⟨Z2006,(R (R Z5248 u20 20) u84 84),Z2006,Z2006⟩,⟨Z2806,(R (R Z6174 u82 82) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3733,(R (R Z7253 u82 82) u98 98),(R u79 Z341 79)⟩,⟨Z1304,Z4695,Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z5545,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3002,Z6404,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3907 u20 20) u84 84),(R (R Z7645 u40 40) u98 98),(R u15 Z517 15)⟩,⟨(R Z1446 u84 84),(R (R Z4922 u20 20) u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u106 Z2387 106),(R Z5803 u38 38),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3154 127),(R Z6623 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4152,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1782,(R (R (R Z5064 u20 20) u38 38) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2551 49),Z6016,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),(R Z6819 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z159,Z3583,(R Z7108 u98 98),Z159⟩,⟨Z1129,Z4460,Z1129,Z1129⟩,⟨Z2062,(R (R Z5271 u20 20) u84 84),Z2062,Z2062⟩,⟨(R u127 Z2852 127),(R Z6210 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z401 u70 70),Z3764,(R Z7291 u82 82),(R Z401 u70 70)⟩,⟨Z1355,Z4741,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5654 u38 38),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3037 63),Z6460,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z577,Z4000,(R Z7672 u40 40),Z577⟩,⟨(R u94 Z1532 94),Z4969,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3203 u30 30),(R Z6695 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4202 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z5145,Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R Z6054 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z6849 u40 40),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33824 ok33824)
