import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227955) (lf 5369200652) (lf 90117)) (node (lf 1482885) (lf 100059182333976) (lf 1044942872938086468) (lf 1482885)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257865) (lf 1004410480183771174) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 3473761) (lf 81371108704276) (lf 1812045835)) (node (lf 1089973376486105234) (lf 981897974504865816) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 102158438020455122562727954) (lf 8265042165009354391606) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415221) (lf 122610042732604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190542357) (lf 864790088797028387) (lf 990899676335603754) (lf 46731190542357)) (node (lf 33539064422427) (lf 7600923335263932383260) (lf 33539064422427) (lf 33539064422427)) (node (lf 123159866687688) (lf 8855365006862502707272) (lf 123159866687688) (lf 123159866687688)) (node (lf 9298289549712696230074) (lf 127558314983528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025421) (lf 7600869285471334072336) (lf 990893080339775544) (lf 33537051025421)) (node (lf 118211393167559) (lf 927847081589604392) (lf 118211393167559) (lf 118211393167559)) (node (lf 106389051217826615441096736) (lf 1098983321566609416) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3350935) (lf 8117450172732132589576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3326269) (lf 1044943972181000204) (lf 1409359877)) (node (lf 31338833174537) (lf 963865983540641816) (lf 1044946171472969802) (lf 31338833174537)) (node (lf 7315529741) (lf 8043618184630142189620) (lf 7315529741) (lf 7315529741)) (node (lf 7584194661) (lf 122608834625578) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301723147) (lf 3375473) (lf 945837291111841812) (lf 5301723147)) (node (lf 101716973740181) (lf 1135039055815114776) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158293) (lf 7600923351756606799930) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 107759387836479) (lf 7986896951) (lf 7986896951))) (node (node (lf 98966516703364) (lf 819734300642705424) (lf 972875381952970802) (lf 98966516703364)) (node (lf 68723570860085) (lf 8855364982673246896156) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407790235) (lf 981897974504915022) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000128732) (lf 666607514460258312) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489084564) (lf 837748701165731856) (lf 115454224498748) (lf 990879889489084564)) (node (lf 40136939708425) (lf 1135020364117164072) (lf 40136939708425) (lf 40136939708425)) (node (lf 843843) (lf 122608834625548) (lf 843843) (lf 843843)) (node (lf 3440913) (lf 7969939270536971042824) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1044953867785797644) (lf 4765048839)) (node (lf 61026049810471) (lf 864791188308672536) (lf 990910672525819992) (lf 61026049810471)) (node (lf 999912930287337614) (lf 8855337974269622157364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 3416479) (lf 801731997163995174) (lf 18143082815497)) (node (lf 93696104730988573316399126) (lf 6862972507520915324956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 9298140900131284402234) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577798329) (lf 972888583004946506) (lf 16577798329) (lf 16577798329))) (node (node (lf 48929945346069) (lf 7084252365015470014480) (lf 972875383295377458) (lf 48929945346069)) (node (lf 1564855) (lf 837765192095219752) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 1135039055815114836) (lf 6510321749) (lf 6510321749)) (node (lf 2056415) (lf 891787497708011528) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 8855337954478412857360) (lf 1099005860212703292) (lf 1826977)) (node (lf 57730333745161) (lf 7084360467899201519662) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 134155384815628) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 945837291111350284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 7748434233061047418900) (lf 40133852274697)) (node (lf 63225610018867) (lf 900825483422728216) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436416017) (lf 9298167918430513791028) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 122607895183416) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 783712101566103580) (lf 9002893904764476096550) (lf 5570256915)) (node (lf 35737953558569) (lf 8855247889082935050268) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 981890277923520576) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153056760108089528) (lf 972892974139195455) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 3959660571) (lf 963849490866176016) (lf 7969876246530466807864) (lf 3959660571)) (node (lf 1614019) (lf 837769590141796392) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520860) (lf 860288693024784392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 828737103596027912) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214797329) (lf 85764591550488) (lf 990899676335702084) (lf 2214797329)) (node (lf 1044945627757707400) (lf 864786791604420654) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 972882532805312532) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 134148203560972) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 7248248844) (lf 155655)) (node (lf 30239724216359) (lf 113254932480024) (lf 972886377069412422) (lf 30239724216359)) (node (lf 5436432397) (lf 6863008549512073887796) (lf 5436432397) (lf 5436432397)) (node (lf 16175145161) (lf 1004418176765280294) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3162467) (lf 882786896194338836) (lf 13624270987)) (node (lf 31339638579221) (lf 119852807913496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771729391762) (lf 9298086854736732602422) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798452) (lf 134155384815676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980732527781374738436) (lf 107214463991860) (lf 1044943972181000234) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 8265006121918684200988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 1008916274136907848) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 747672307484426248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 8264952072126085890064) (lf 909834881834975292) (lf 51131384569877)) (node (lf 127007083520135) (lf 1008911876090232872) (lf 127007083520135) (lf 127007083520135)) (node (lf 141302345474265) (lf 122606686879756) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 891787498379329544) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1044946171204288524) (lf 4630683653)) (node (lf 1333096278779019272) (lf 819754091852234776) (lf 1044953867785797712) (lf 1333096278779019272)) (node (lf 7315628045) (lf 7600923348458071916596) (lf 7315628045) (lf 7315628045)) (node (lf 7584211051) (lf 14966161450) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956871) (lf 3482023) (lf 81371108868116) (lf 9731956871)) (node (lf 134702322573461) (lf 837755296490520604) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 8855301948771138011194) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023655) (lf 1098986074036666436) (lf 2023655) (lf 2023655))) (node (node (lf 3691192343) (lf 927820693310210064) (lf 7305793456577180106802) (lf 3691192343)) (node (lf 68723839311901) (lf 1008892084881096732) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 8855446074954330406990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 666607517010395144) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 7379562399781945344016) (lf 7248412732) (lf 270363)) (node (lf 57730333745223) (lf 131948912214056) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 14965932044) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 972852293551194120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 127550597431308) (lf 13355786375)) (node (lf 16040452263) (lf 1008906378532012056) (lf 1099005860212736104) (lf 16040452263)) (node (lf 5436465225) (lf 8043708256622689763380) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 105015306715186) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 828753596270444582) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 7600959383852160712768) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985273) (lf 122609103372362) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759285257) (lf 7895909104260166680592) (lf 882806686598266936) (lf 31337759285257)) (node (lf 70922862567481) (lf 1008901980485435432) (lf 70922862567481) (lf 70922862567481)) (node (lf 6510321693) (lf 9298167939321234718810) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 74774038790152) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 8117459212916736180292) (lf 1826971)) (node (lf 119310502125765) (lf 8264952088618760306734) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908965) (lf 860285395295158292) (lf 1908965) (lf 1908965)) (node (lf 3490077) (lf 828753594659684364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 828743699323617300) (lf 79791760605864921497911300)) (node (lf 92487031319406406334308386) (lf 981890277923356696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192777) (lf 837769591886659638) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1004421476508172344) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 98960543219752) (lf 91266713518118) (lf 12013707411)) (node (lf 35737953542169) (lf 819740899725983772) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 8265105220901695832128) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615707) (lf 122609640243282) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 1134986279256391696) (lf 9002893914660080746552) (lf 6107389979)) (node (lf 1613893) (lf 1008906378532012072) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 882810539452432392) (lf 1826911) (lf 1826911)) (node (lf 2105569) (lf 891787497708158984) (lf 2105569) (lf 2105569))) (node (node (lf 6509830161) (lf 837755296490422296) (lf 7969939303522319876164) (lf 6509830161)) (node (lf 1663051) (lf 900815588623450158) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 122605479493652) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 1098976173398310924) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 107757508788236) (lf 1138821)) (node (lf 127005875364007) (lf 131948911853592) (lf 972886378411655238) (lf 127005875364007)) (node (lf 7315628107) (lf 8264961099116549947444) (lf 7315628107) (lf 7315628107)) (node (lf 7315742763) (lf 122606687453222) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957189) (lf 3309923) (lf 8560172037099036901396) (lf 1140957189)) (node (lf 64324987412501) (lf 1008923970718318616) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 1080963973643927606) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101521842143284) (lf 1004413780731969604) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 83418980840616371656237060) (lf 1080969471201902627) (lf 134148203872298) (lf 83418980840616371656237060)) (node (lf 104466155454618) (lf 900805693018800156) (lf 104466155454618) (lf 104466155454618)) (node (lf 138003542139091) (lf 8855401035659521736776) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 891787497707765768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 7084369458605781860368) (lf 990899676335603772) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 109956800512040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445746397716005191840) (lf 122607492284428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326217) (lf 9002902895471056437256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3547567) (lf 118753162035212) (lf 1220741)) (node (lf 1333122668064743432) (lf 927840484519739416) (lf 127550597431376) (lf 1333122668064743432)) (node (lf 44535523139655) (lf 8265006135112823734324) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 1004403883919212594) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 3277173) (lf 8560235087493820203028) (lf 13892706443)) (node (lf 1098979476296319124) (lf 85767544438812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995510293) (lf 9298059835337991585850) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 1004421477447696454) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1008885487810838544) (lf 8560181060790966075442) (lf 12282159251)) (node (lf 11658900734477227950108) (lf 8855401011470265925660) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725987057755) (lf 1008923970718318676) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 666607518889443336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 8043645186436697161744) (lf 1098993765584617532) (lf 221199)) (node (lf 57729796874309) (lf 1135024762163740712) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 120959097602060) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 1044909887589253128) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 7231871355800711905300) (lf 13355901063)) (node (lf 1433745) (lf 900822184887795736) (lf 1433745) (lf 1433745)) (node (lf 53331750412361) (lf 981883680853753908) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 105015708975160) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956873) (lf 864770297587589136) (lf 972868784883204134) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 6862999529118679597084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 8855337980866691924032) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248887001) (lf 118760074313808) (lf 17248887001) (lf 17248887001))) (node (node (lf 48932092846089) (lf 783705503087001616) (lf 990893079265771576) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 837768490630152232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718556701) (lf 122608834625599) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 801715505831755784) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 1008885487811330064) (lf 909834882237677636) (lf 1564815)) (node (lf 119310502125705) (lf 819750795330633774) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 105013293056020) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 91264834125836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79174032212100) (lf 3359067) (lf 7969822183543728963604) (lf 79174032212100)) (node (lf 100617462112403) (lf 927851479636181016) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 9297996782744185028662) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1098983324787834936) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 109955995164712) (lf 9002983976757023670310) (lf 12013756563)) (node (lf 106115288719541) (lf 7084387479601361141788) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 8855419045659984740416) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599019) (lf 118760074477656) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 783705505637187600) (lf 972878680488017976) (lf 14698127515)) (node (lf 109964384813188) (lf 900822184887795752) (lf 109964384813188) (lf 109964384813188)) (node (lf 778319) (lf 1004413776705437704) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1044909887320457224) (lf 3162371) (lf 3162371))) (node (node (lf 15100813469) (lf 85767544340504) (lf 9002956971651933814852) (lf 15100813469)) (node (lf 129207314800843) (lf 927837186387722286) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 122606686912550) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 101160438923276) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1044942872669356044) (lf 1204363)) (node (lf 126456052433063) (lf 837765192095219736) (lf 1044946171204337738) (lf 126456052433063)) (node (lf 7315529797) (lf 7379535397975390371892) (lf 7315529797) (lf 7315529797)) (node (lf 137454927306954) (lf 105015708942378) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1140973579) (lf 3309929) (lf 8560181044298291658772) (lf 1140973579)) (node (lf 64325524299797) (lf 1080983764853276696) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045651) (lf 8855446061760190873654) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549813) (lf 1004418178778546244) (lf 16980549813) (lf 16980549813))) (node (node (lf 85771907383428) (lf 702640708586242064) (lf 828760191998033970) (lf 85771907383428)) (node (lf 35738222026805) (lf 8855337961075482624028) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139035) (lf 8855446071655795523656) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 1044909887320064008) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 9297978747454954586128) (lf 108857020432444) (lf 121506572230805)) (node (lf 1646665) (lf 1135017065582231592) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 14965768204) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 972852292208951304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 134148203872268) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 1008905279020367896) (lf 9002984000946279481426) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 900818887158333492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 9002983966861419020308) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 1080949679992406044) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 1008908577555513402) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896681) (lf 1098987173548294214) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429905047) (lf 6420169578360718196752) (lf 97863783284786) (lf 14429905047)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 51133398294557) (lf 1080983764853276756) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 747672310303211528) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 7600959357463881646096) (lf 1044956066809086012) (lf 1319067)) (node (lf 57729259970569) (lf 1080987063388209192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 12818677772) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 828743699054886924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293831) (lf 3277139) (lf 6789203541226405904404) (lf 22541129293831)) (node (lf 1974417) (lf 981886979388424216) (lf 1974417) (lf 1974417)) (node (lf 53331750412305) (lf 8043744285419708792884) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952553) (lf 891817741928415288) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 105557411520536) (lf 7453367402570055188518) (lf 3422724115)) (node (lf 1515577) (lf 810733700471226396) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 8265069192104676802624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153056760913527000) (lf 7248535632) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 84628054252196339615170568) (lf 864770297587630096) (lf 7305793459875714990136) (lf 84628054252196339615170568)) (node (lf 1153027620231119008) (lf 981883680853491752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 9002812823478508863496) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 8855419019271705673744) (lf 909834884116725828) (lf 2214830105)) (node (lf 128106595131529) (lf 837765193840148526) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1004411578487455764) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 97859890659340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109960827576454) (lf 3318163) (lf 882786895388966932) (lf 109960827576454)) (node (lf 133603213631667) (lf 1080973869248479256) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026216531) (lf 8855301946572114755638) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 122608834625596) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 123151745310760) (lf 909834881834975274) (lf 1220629)) (node (lf 105565532897460) (lf 8264979100320919928860) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 9298239982621621616704) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 120959097733212) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 6715425569931664982032) (lf 7969939296925250109496) (lf 14698111115)) (node (lf 1630279) (lf 1008908577555300392) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 1004423672310235144) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 7453367386077380771848) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453062800) (lf 1080949679992307736) (lf 9002983993249698086980) (lf 1008911880453062800)) (node (lf 1053962173398212802) (lf 981880382318870574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282128667113555558440) (lf 1004403883113906214) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457327) (lf 1044936275599491084) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 118753161871372) (lf 155653)) (node (lf 1876149) (lf 102258474024984) (lf 9003056050843736145988) (lf 1876149)) (node (lf 5436432453) (lf 8855446057362144362542) (lf 5436432453) (lf 5436432453)) (node (lf 16175145189) (lf 1004411579695415334) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 3490145) (lf 1098959680723976212) (lf 2885787659)) (node (lf 1089973376620322962) (lf 1008919572671741976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605361377491) (lf 8855337975369133785142) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329300533) (lf 12818677820) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801155093) (lf 864790088998453300) (lf 1044942872669356074) (lf 46732801155093)) (node (lf 67624059232299) (lf 864776895999770652) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 9298086864632337252424) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 134153237332076) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 810727103401459728) (lf 9003002001051137835064) (lf 33537319477269)) (node (lf 127007486189767) (lf 105558753935400) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194929471084095537184) (lf 1099000913752653832) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3482023) (lf 8560172030501967134728) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 111056043720716) (lf 4630585349)) (node (lf 57728185999399) (lf 1008901980485435416) (lf 1098989367538319434) (lf 57728185999399)) (node (lf 7315628101) (lf 8264979113515059462196) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 122609640030250) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723143) (lf 3408241) (lf 972858889278717972) (lf 5301723143)) (node (lf 134702591025331) (lf 783712100156768284) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133264076869) (lf 864793388674187322) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798679) (lf 107764958199876) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 837748699420622864) (lf 1044932977064640562) (lf 1237015)) (node (lf 68723570860061) (lf 9298086840443081441308) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 1008919572671791182) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468896988) (lf 6567707497755597504520) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 120957017759898) (lf 8264979093723850162192) (lf 118753162035260) (lf 120957017759898)) (node (lf 48933703852103) (lf 117653516222504) (lf 48933703852103) (lf 48933703852103)) (node (lf 843811) (lf 5369225228) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 945830695786921992) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 118754504278028) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 900819985864507416) (lf 9003002018643323879512) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 9298059832039456702516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3506557) (lf 801731998506172454) (lf 44531361882121)) (node (lf 101717107957927) (lf 7379481341585722294300) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 8855446063959214129210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577667257) (lf 1004423676739420234) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759301641) (lf 7379400270195359711248) (lf 9002983983354093436978) (lf 31337759301641)) (node (lf 1564847) (lf 864786790262095912) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 8855446079352376918102) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 74772159741960) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 9298059812248247402512) (lf 134148204101692) (lf 1269911)) (node (lf 99135164195684672269221896) (lf 7600869301964008489006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 972858889278226444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 7969795161945964691476) (lf 40134926016521)) (node (lf 32439150206995) (lf 927847081589604376) (lf 32439150206995) (lf 32439150206995)) (node (lf 7584096337) (lf 9298239976024551850036) (lf 7584096337) (lf 7584096337)) (node (lf 7986896947) (lf 945860937456959544) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 900805692213190684) (lf 891803991053746214) (lf 5570453523)) (node (lf 35737953558553) (lf 9297969746852769595420) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 1008911876090396736) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153055660596461752) (lf 1004421478253002834) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 6107144219) (lf 981863889644093456) (lf 8117450199120411656248) (lf 6107144219)) (node (lf 1630403) (lf 864791188308672552) (lf 1630403) (lf 1630403)) (node (lf 1135030266232520860) (lf 1004403881100640264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 7969822176946659196936) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346521) (lf 783712100156669976) (lf 1044942872669454404) (lf 4362346521)) (node (lf 8560262138234951729288) (lf 7896071250339426730030) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1004421474092253204) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 882803388063301644) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 134148203708428) (lf 155659)) (node (lf 56628540203047) (lf 5637472280) (lf 1044943972181082182) (lf 56628540203047)) (node (lf 6241738821) (lf 7084369478396991160372) (lf 6241738821) (lf 6241738821)) (node (lf 1080992019110461640) (lf 1004421475300212774) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3195235) (lf 7748515297854340235284) (lf 13624369291)) (node (lf 64325255864371) (lf 123151745450008) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 963870381587464246) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781667380) (lf 891820491177246788) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 83418980840616371656237074) (lf 927847081589604387) (lf 108858899480618) (lf 83418980840616371656237074)) (node (lf 94905178124558541550600218) (lf 8855301932278463594524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1080973869248577608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 828737101985054728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 8855247882485865283600) (lf 107757508788284) (lf 51131384569869)) (node (lf 127008023109831) (lf 1080969471201902632) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961569) (lf 12818137100) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 111057922768908) (lf 10000343173)) (node (lf 1333122668064743462) (lf 837768490630152216) (lf 118754504278096) (lf 1333122668064743462)) (node (lf 12249124504285802479684) (lf 864790090139303988) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584211047) (lf 134153237332010) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 3506545) (lf 1098959680724140052) (lf 11745239183)) (node (lf 12416622741) (lf 864776894657396764) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 9298023806540972556346) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 1099000917779185732) (lf 2023639) (lf 2023639))) (node (node (lf 5838675991) (lf 79170474541072) (lf 882803388868755506) (lf 5838675991)) (node (lf 68723570810909) (lf 1080949679992766492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 9298167932724164952142) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 7600923328666862616592) (lf 134148203872316) (lf 270359)) (node (lf 48933166964745) (lf 138546787287080) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 122609640030220) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 9002983960264349253640) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 134148204101644) (lf 11208351879)) (node (lf 16040452239) (lf 1080963973643681816) (lf 16040452239) (lf 16040452239)) (node (lf 6510223439) (lf 8265069185507607035956) (lf 6510223439) (lf 6510223439)) (node (lf 70926084186217) (lf 122607492759602) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035389081661512728588) (lf 3441023) (lf 8117396146029278461990) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 8855220867485170778140) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 900825484228100160) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443580633) (lf 1098989372571549770) (lf 16443580633) (lf 16443580633))) (node (node (lf 48929945329673) (lf 8264843985735028801552) (lf 909828284765143096) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 1080959575597105192) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725987057693) (lf 9298240000213807661152) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 801715504489578504) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 8560181070686570725444) (lf 1237135)) (node (lf 128106595147973) (lf 8855247898978539700270) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 91263491948556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 7231952420594004721684) (lf 79791760605869319544422404)) (node (lf 92487031301390908245950482) (lf 1008911876090232856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 7896044233139708969014) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 990896933730746424) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 105557411561507) (lf 1098969576328790054) (lf 14161191059)) (node (lf 31339638497305) (lf 8264961085922410414108) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 8855401031261475225664) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 6641611572038928285712) (lf 891813886658396216) (lf 10537361555)) (node (lf 5704851525) (lf 1080963973643681832) (lf 5704851525) (lf 5704851525)) (node (lf 794719) (lf 1004410478170505224) (lf 794719) (lf 794719)) (node (lf 2105537) (lf 74772159889416) (lf 2105537) (lf 2105537))) (node (node (lf 6510092321) (lf 864776894657298456) (lf 8117513256112264724548) (lf 6510092321)) (node (lf 6107553867) (lf 8265042160611307880494) (lf 6107553867) (lf 6107553867)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 101159096745996) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 945863679390810124) (lf 1204357)) (node (lf 127005338427527) (lf 138546786926616) (lf 1044943972449714246) (lf 127005338427527)) (node (lf 6241738765) (lf 8855256909476329340980) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 1098983323579875366) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3342691) (lf 882786898073387028) (lf 1946296333)) (node (lf 33538930286613) (lf 1080981565829988376) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610195) (lf 1135007169977679926) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549875) (lf 107758515519556) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 113255335444515) (lf 118754504278058) (lf 99516339626131)) (node (lf 137451705688242) (lf 7896107269240841109532) (lf 137451705688242) (lf 137451705688242)) (node (lf 121510733439131) (lf 9298122893429356281928) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 74772159496200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 819734302656217104) (lf 1044942872669356092) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 963880277192015912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564941984) (lf 105015708942348) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 909801896888844296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 120952453726220) (lf 13221666949)) (node (lf 32438747488267) (lf 98961684070424) (lf 1099005860212703312) (lf 32438747488267)) (node (lf 44535523106831) (lf 8855301945472603127860) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 105015306321970) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3309941) (lf 9002956945263654748180) (lf 11745222791)) (node (lf 1499191) (lf 963856087935942684) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 8265069188806141919290) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1004423676470984774) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1080943082922508304) (lf 909824986633027634) (lf 14429642899)) (node (lf 1564735) (lf 8265123215508996046876) (lf 1564735) (lf 1564735)) (node (lf 53332555816989) (lf 1080981565829988436) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 9002677715489687502856) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 8265006115321614434320) (lf 1044953867785797692) (lf 188431)) (node (lf 44535120437257) (lf 1008926169741606952) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 122610311200780) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 9003056017858387312648) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 7748380189865518874644) (lf 13356032135)) (node (lf 1974447) (lf 927843783054671896) (lf 1974447) (lf 1974447)) (node (lf 62127843434569) (lf 1008905279020630068) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 122607895019576) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715081) (lf 864770297789153296) (lf 990883183661121574) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 7084360458003596869660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 9298059838636526469184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248886969) (lf 122610042732624) (lf 17248886969) (lf 17248886969))) (node (node (lf 84626873552489231146975240) (lf 810727101253877776) (lf 1044936275599523896) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 864790088797028392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389369885) (lf 105012487356424) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 7969795155348894924808) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 1080943082922999824) (lf 7748542345840383574084) (lf 1826959)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 122605479100436) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 972868784883023884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900799099506311300) (lf 3391835) (lf 8117396136133673811988) (lf 900799099506311300)) (node (lf 133602945179827) (lf 109956800512024) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618231379) (lf 7379562420672666271798) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1099000916973879352) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 5637472291) (lf 8560280133385698639910) (lf 14161240211)) (node (lf 12416639157) (lf 7379535384781250838556) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565960) (lf 9298140903429819285568) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980599003) (lf 122610042896472) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 990893079265935416) (lf 12550627475)) (node (lf 1026930679425286276) (lf 927843783054671912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843423) (lf 122604673957896) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 74774038937608) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 963856087935844376) (lf 8117540277710028996676) (lf 12953329809)) (node (lf 120410416439435) (lf 8265069182209072152622) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454227497) (lf 860285396503117862) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326251) (lf 945857082320945164) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 873778601320824964) (lf 3178813) (lf 107759387836428) (lf 873778601320824964)) (node (lf 126455515504774) (lf 864786790262095896) (lf 111057922818122) (lf 126455515504774)) (node (lf 5436383245) (lf 7600896326860307644468) (lf 5436383245) (lf 5436383245)) (node (lf 68727060930667) (lf 14965768234) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3342697) (lf 909808493958610964) (lf 1140973575)) (node (lf 11363464596172608782356) (lf 1135026961187029016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995624981) (lf 9298167919530025418806) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547829) (lf 1004421477313478724) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966516703378) (lf 79167521751056) (lf 9002839868166017318962) (lf 98966516703378)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 9298167929425630068808) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946164) (lf 74774038544392) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 121506840682645) (lf 7084387473004291375120) (lf 972886377069330492) (lf 121506840682645)) (node (lf 44535120453701) (lf 113255335444520) (lf 44535120453701) (lf 44535120453701)) (node (lf 942181) (lf 107764957872140) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1044909887320621064) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 115455969345548) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 1080962874132037656) (lf 9003002015344788996178) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 7896107282434980642868) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 891817741525762098) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3187075) (lf 9003001981259928535060) (lf 1187857)) (node (lf 65424767508503) (lf 1134992876326158364) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1080966172667183162) (lf 1761367) (lf 1761367)) (node (lf 16577896665) (lf 1099000917913403462) (lf 16577896665) (lf 16577896665))) (node (node (lf 963870385950048390) (lf 6641530507245635469328) (lf 1098976173398556722) (lf 963870385950048390)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 8389369947) (lf 1135026961187029076) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 7969741112153366380552) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 900799095949033488) (lf 120953527566396) (lf 1319063)) (node (lf 57730333810761) (lf 1135030259721961512) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 7248535564) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 882786895388639244) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666164743) (lf 3391829) (lf 801722101559345172) (lf 22541666164743)) (node (lf 131954281660560) (lf 1008908577555300376) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843434513) (lf 8265105214304626065460) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 1004411580903374904) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570207763) (lf 105557613084696) (lf 882796791798988838) (lf 5570207763)) (node (lf 35737953558581) (lf 7896017197248293535772) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 8855365002464456196160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760913526968) (lf 14966161488) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 84628054252200188107210760) (lf 900799095143464976) (lf 7453367412465659838520) (lf 84628054252200188107210760)) (node (lf 565315) (lf 1008905279020367912) (lf 565315) (lf 565315)) (node (lf 139103322218653) (lf 1004393985495842824) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 828737102253850632) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 8855446040869469945872) (lf 9002920942854914785348) (lf 2214830097)) (node (lf 128107668906121) (lf 8264979110216524578862) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 909832138022010900) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 107756703268876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109960827576452) (lf 3375457) (lf 81369229656084) (lf 109960827576452)) (node (lf 837769598330101906) (lf 1135017065582231576) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 63227757748243) (lf 9298023804341949300790) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 12818448444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29138736029715) (lf 138546786926627) (lf 107757508788266) (lf 29138736029715)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 927851480038883400) (lf 15101272279) (lf 15101272279)) (node (lf 16846250203) (lf 122610311331932) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 6862999522521609830416) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 1044940126038065160) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 882780299124572168) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 1134992876326060056) (lf 8560280149878373056580) (lf 319523)) (node (lf 981897982089117834) (lf 1008901980485746734) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960214593576) (lf 105014501015590) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3506479) (lf 101162317971468) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 120952453562380) (lf 286725)) (node (lf 15302295684) (lf 105557411561496) (lf 1098986069003436100) (lf 15302295684)) (node (lf 6241787979) (lf 9298167915131978907694) (lf 6241787979) (lf 6241787979)) (node (lf 132506789388489) (lf 1004413778718703654) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 3514795) (lf 7305793440084505690132) (lf 2885804043)) (node (lf 1482805) (lf 1080977167783411736) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 9298059833138968330294) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 14966161468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 98961684070435) (lf 107759387836458) (lf 46732801187861)) (node (lf 32439015923739) (lf 7896071240443822080028) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 963880277192114248) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558077) (lf 134155384815724) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537050976269) (lf 7896017190651223769104) (lf 1098979471933669432) (lf 33537050976269)) (node (lf 113812943986823) (lf 963875879145439272) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471084095471648) (lf 122605478772748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3383707) (lf 882780301003620360) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 972888576092618764) (lf 1409392645)) (node (lf 57727112241161) (lf 1080959575597105176) (lf 115455969345616) (lf 57727112241161)) (node (lf 6241689613) (lf 9297996781644673400884) (lf 6241689613) (lf 6241689613)) (node (lf 13429788193594314408036) (lf 127556167467050) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3441009) (lf 990873288056635412) (lf 5301985295)) (node (lf 12148170901) (lf 810733698323644444) (lf 12148170901) (lf 12148170901)) (node (lf 64327672078421) (lf 7896071256936496496698) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 107759388057668) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 864770297587499024) (lf 97863783120946) (lf 1677910035)) (node (lf 35738221977629) (lf 963856087936303132) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 1080977167783460942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 666607515668217864) (lf 1056891) (lf 1056891))) (node (node (lf 120956816408724) (lf 8855274904083629555728) (lf 120952453726268) (lf 120956816408724)) (node (lf 57729796874311) (lf 119852807913512) (lf 57729796874311) (lf 57729796874311)) (node (lf 942187) (lf 12818448396) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 9002956938666584981512) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 1098997064119549964) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 100061195714584) (lf 9003056061838852423768) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 927840484922605620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 972882534818578482) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 828753594928267302) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 783712102706954268) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248985321) (lf 1044946177043005514) (lf 17248985321) (lf 17248985321))) (node (node (lf 18143619751945) (lf 7600761199080276983824) (lf 990889781804892210) (lf 18143619751945)) (node (lf 1581121) (lf 927837185984806952) (lf 1581121) (lf 1581121)) (node (lf 53332555767837) (lf 9298167937122211463254) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 972852292208640008) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 927820693713305616) (lf 891820483728162884) (lf 1269903)) (node (lf 99135754527527676485877768) (lf 810743596075876398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1004393986301149204) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 81371108376588) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 8560090972305744085012) (lf 40134926082057)) (node (lf 32439284424723) (lf 105558753935384) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510223377) (lf 7084387493895012302902) (lf 6510223377) (lf 6510223377)) (node (lf 8255332403) (lf 1004418177973239864) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 909818391442309158) (lf 10134659219)) (node (lf 31339772715033) (lf 6863008536317934354460) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 1080969471202066496) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 1044950575089516626) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 1008885487810969616) (lf 8560172056890246201400) (lf 3959644179)) (node (lf 1663171) (lf 900819985864507432) (lf 1663171) (lf 1663171)) (node (lf 138553297944732) (lf 105012487749640) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 828737105475076104) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830169) (lf 810733698323546136) (lf 107759387934788) (lf 6509830169)) (node (lf 1044953874296258696) (lf 8043645202929371578414) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911047) (lf 990896931314827284) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 97861903990796) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 891820483057057804) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 117653515862040) (lf 1098987168514834502) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 7379517383576880857140) (lf 7315480645) (lf 7315480645)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227))) (node (node (lf 111061010333835) (lf 3228003) (lf 7969876226739257507860) (lf 111061010333835)) (node (lf 33538661834773) (lf 131948912214040) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 981884780365381686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724904574675183108148) (lf 1004411581708681284) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 105558753935395) (lf 115454224498730) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 9298023790048298139676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 1135017065582329928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 74770817318920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 9297969740255699828752) (lf 945863679390810172) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 1135012667535654952) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153045214564942040) (lf 14965620748) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260681) (lf 8560181037701221892104) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122437) (lf 3506497) (lf 1098989367538040844) (lf 1122437)) (node (lf 1333122667058085896) (lf 864790088797028376) (lf 1098997064119550032) (lf 1333122667058085896)) (node (lf 12249124504285802479628) (lf 7896071253637961613364) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211023) (lf 134155384815658) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3539313) (lf 7969939277134040809492) (lf 13892722831)) (node (lf 16443187381) (lf 900805692213231644) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610133) (lf 7600959380553625829434) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023607) (lf 122608834707526) (lf 2023607) (lf 2023607))) (node (node (lf 3691175955) (lf 963849490866044944) (lf 8560172053591711318066) (lf 3691175955)) (node (lf 11658630518499585720348) (lf 1134992876326518812) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555817045) (lf 9298239990318203011150) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 7969660047360073564168) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 864770298930003984) (lf 990907372917112892) (lf 270351)) (node (lf 57729259986953) (lf 1008923970718318632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 118760074313740) (lf 1990885) (lf 1990885)) (node (lf 3227925) (lf 8560280116893024223240) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 6567788569145960087572) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1135007169977434136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 8855364995867386429492) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 1098983324385181746) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 882796790993616934) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 9297942725255005323292) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 8043681241621995257920) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580601) (lf 1099000918181838922) (lf 16443580601) (lf 16443580601))) (node (node (lf 48932092846101) (lf 8855139796094808195088) (lf 101160438956088) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 1135002771930857512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369941) (lf 122606687084582) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 7231925392399170682888) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 963849490866536464) (lf 891820485607211076) (lf 1564823)) (node (lf 110514274869385) (lf 9297969756748374245422) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 860288693830090772) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 882796790993436684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110510650499207) (lf 3277145) (lf 828743700665794580) (lf 110510650499207)) (node (lf 92487031319405306755432466) (lf 1080969471201902616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 8264979114614571089974) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 1004423675531460664) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 105557613084712) (lf 9002956955159259398182) (lf 12013723795)) (node (lf 35737953443865) (lf 8855256896282189807644) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 9298122889031309770816) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 6715398548333900709904) (lf 7969885253729721565240) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 1135007169977434152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778331) (lf 891817738707189768) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 972852292208787464) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 900805692213133336) (lf 8560235113882099269700) (lf 10805813393)) (node (lf 7181295691) (lf 8855337970971087274030) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 882806686598234124) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 972885277557686284) (lf 1138823)) (node (lf 127005875298439) (lf 810743593928343576) (lf 9003056051943247773766) (lf 127005875298439)) (node (lf 7315480589) (lf 9297978767246163886132) (lf 7315480589) (lf 7315480589)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 9002893894868871446548) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 1135024762163740696) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972369429) (lf 8265105215404137693238) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662517) (lf 122608700489796) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 123151745450019) (lf 120953527566378) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 8043681221830785957916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139083) (lf 8265123239698251857992) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 972852292208394248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 8264961079325340647440) (lf 107759387836476) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 1008916274136809512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909216) (lf 122607894986764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 909801898767892488) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3195205) (lf 127550328799244) (lf 1613957)) (node (lf 10994520702000933650442) (lf 963869282075574296) (lf 134148204101712) (lf 10994520702000933650442)) (node (lf 100949364644900102929465414) (lf 9298023803242437673012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 122607492366386) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3342709) (lf 8117540251321749930004) (lf 13892706439)) (node (lf 31339772796967) (lf 981870486713860124) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8855364999165921312826) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1044943978019749958) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1134986279256260624) (lf 909824988512075826) (lf 12282159239)) (node (lf 532543) (lf 9298140883638609985564) (lf 532543) (lf 532543)) (node (lf 6241869909) (lf 1135024762163740756) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 6789149491433807593480) (lf 2105591) (lf 2105591))) (node (node (lf 516119) (lf 8855301925681393827856) (lf 118754504278076) (lf 516119)) (node (lf 57730333745221) (lf 1080983764853276712) (lf 57730333745221) (lf 57730333745221)) (node (lf 1089999768121016514) (lf 127556167467020) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375385) (lf 1098953083654602760) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7969741118750436147220) (lf 7305658333200028598407)) (node (lf 1581201) (lf 102260219002904) (lf 1581201) (lf 1581201)) (node (lf 44535523123217) (lf 1080962874132299828) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132188991568) (lf 882810542673657912) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 87970662170760) (lf 2684641304) (lf 91266713354278) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 7379508363183486566428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 927847081992372288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248755897) (lf 122610311200848) (lf 17248755897) (lf 17248755897))) (node (node (lf 84628054144109948558278664) (lf 819734300642836496) (lf 101162318004280) (lf 84628054144109948558278664)) (node (lf 12953526433) (lf 900818886352863272) (lf 12953526433) (lf 12953526433)) (node (lf 139103322218715) (lf 122604673400840) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 8560090965708674318344) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 1134986279256752144) (lf 7969903274725300846660) (lf 8191210140627507527822)) (node (lf 128107668906181) (lf 9297978763947629002798) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 882810540257738772) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 1044926379994693644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900799099506311300) (lf 3490139) (lf 828743702544842772) (lf 900799099506311300)) (node (lf 102816485367955) (lf 963880277192015896) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026200147) (lf 864791189650931766) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 107764957872188) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 5637693480) (lf 97863783039018) (lf 14161436819)) (node (lf 12953526455) (lf 837755298235498524) (lf 12953526455) (lf 12953526455)) (node (lf 12691760790363645214744) (lf 8855446067257749012544) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980598971) (lf 1098997069152944216) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 8855220860888101011472) (lf 1044936275599687736) (lf 14698111123)) (node (lf 1026930679425286276) (lf 102260219002920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 1098953083654209544) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 981870486713761816) (lf 8560262135479863541828) (lf 15100813457)) (node (lf 129206509461643) (lf 8855364992568851546158) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129453998121) (lf 1004400584578973734) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 972878680487821324) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1089541) (lf 3244349) (lf 1098986069003108364) (lf 1089541)) (node (lf 126456052375686) (lf 927837185984806936) (lf 972888577434910794) (lf 126456052375686)) (node (lf 7315628113) (lf 837768492375031860) (lf 7315628113) (lf 7315628113)) (node (lf 7584194667) (lf 107764957872170) (lf 7584194667) (lf 7584194667))) (node (node (lf 3154255887) (lf 3178861) (lf 7969903248337021779988) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 1080987063388209176) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 9298239977124063477814) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 1044942878508122180) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 783705503086870544) (lf 882803388063383602) (lf 98966046916740)) (node (lf 68723839311931) (lf 927827290783072284) (lf 68723839311931) (lf 68723839311931)) (node (lf 120410684874907) (lf 9298239987019668127816) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 1098953083653816328) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87971467575444) (lf 7379535378184181071888) (lf 1044943972181000252) (lf 87971467575444)) (node (lf 48933166964805) (lf 1008919572671741992) (lf 48933166964805) (lf 48933166964805)) (node (lf 827427) (lf 107758515421196) (lf 827427) (lf 827427)) (node (lf 3375377) (lf 74774039101448) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1098993765584617484) (lf 2617319431)) (node (lf 1433647) (lf 1135006070465789976) (lf 9003056058540317540434) (lf 1433647)) (node (lf 113813078204559) (lf 8043681235024925491252) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 3219847) (lf 9003056024455457079316) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 6641611578635998052380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1135009369000935482) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896633) (lf 122609103142986) (lf 16577896633) (lf 16577896633))) (node (node (lf 13745439023113) (lf 6715317483540607893520) (lf 945853785531105330) (lf 13745439023113)) (node (lf 1581247) (lf 810743593928343592) (lf 1581247) (lf 1581247)) (node (lf 6241869853) (lf 1080987063388209236) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 8117315064743311228936) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 8043681215233716191248) (lf 1098999263142838332) (lf 1319055)) (node (lf 48933703852041) (lf 1135039055815114792) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 14966161420) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 909808493555515404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 7231925398996240449556) (lf 13745036271621)) (node (lf 1466419) (lf 1080966172666970136) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 8855419039062914973748) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 909832140437930040) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 113254932439064) (lf 7748515307749944885286) (lf 3422740499)) (node (lf 31339772813353) (lf 8043591149838238384156) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 9298086860234290741312) (lf 1777753) (lf 1777753)) (node (lf 1153056760913395896) (lf 134153237332048) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 84628054252200188107194376) (lf 927820693310341136) (lf 882806687403638840) (lf 84628054252200188107194376)) (node (lf 581699) (lf 1080962874132037672) (lf 581699) (lf 581699)) (node (lf 138553499295962) (lf 860285394489851912) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657838145) (lf 7231952413996934955016) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 9298167898639304491024) (lf 945863679390908484) (lf 4362346525)) (node (lf 1044953874296258756) (lf 8855274920576303972398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 105013293219860) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 5369053196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3408225) (lf 972858889278554132) (lf 1138699)) (node (lf 1089973376620331187) (lf 113255335444504) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 63228026183699) (lf 7600959378354602573878) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 122609640030268) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 138546787147816) (lf 945863679390810154) (lf 46730922074131)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 8043708267617806041160) (lf 14564384969) (lf 14564384969)) (node (lf 16846250171) (lf 1098999268176199772) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 7084360451406527102992) (lf 972878681830260792) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1135009369000722472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 105012488142856) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 7748515291257270468616) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 95660598951960) (lf 990899677409542212) (lf 352291)) (node (lf 1053955576127045770) (lf 1080959575597416494) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145191) (lf 122606687060006) (lf 16175145191) (lf 16175145191)) (node (lf 3522863) (lf 107756703416332) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 127550328635404) (lf 90119)) (node (lf 1368103) (lf 109955994943512) (lf 945864778902536262) (lf 1368103)) (node (lf 7315529803) (lf 9298239972726016966702) (lf 7315529803) (lf 7315529803)) (node (lf 15638241481) (lf 122606687223846) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 3539297) (lf 7453367392674450538516) (lf 5033517067)) (node (lf 33538930286643) (lf 117653516222488) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 927841584434233398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936101522781798484) (lf 134153237332028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83417800140907063963435012) (lf 98961684193332) (lf 1098986069003108394) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 8043645193033766928412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 981894675970031688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 666607512983797768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 8043591143241168617488) (lf 891820483057057852) (lf 51129237020685)) (node (lf 127008023060679) (lf 981890277923356712) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471083827036192) (lf 105014500835340) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178761) (lf 9002893888271801679880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 990902974870536204) (lf 4630618117)) (node (lf 57728185999369) (lf 1135002771930857496) (lf 1098993765584617552) (lf 57728185999369)) (node (lf 7315431437) (lf 7379562419573154644020) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 12818677802) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3457393) (lf 1044916484390387732) (lf 9731956875)) (node (lf 16443154611) (lf 819740897712603164) (lf 16443154611) (lf 16443154611)) (node (lf 51133264076821) (lf 8265006138411358617658) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023667) (lf 122608700719172) (lf 2023667) (lf 2023667))) (node (node (lf 1677910023) (lf 900799095143333904) (lf 1098976173398392882) (lf 1677910023)) (node (lf 68723839311925) (lf 981870486714220572) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 8855401038958056620110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 7231790284410349322248) (lf 1056887) (lf 1056887))) (node (node (lf 120957017759892) (lf 9297996761853464100880) (lf 127550328799292) (lf 120957017759892)) (node (lf 44535120453641) (lf 123151745450024) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 6375997452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 8560262102494514708488) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 120953527566348) (lf 11208302727)) (node (lf 11745419407) (lf 981884780365135896) (lf 1098997064119713880) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 7896134304032744914996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1044940128856637490) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 7231952430489609371686) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 7895990175650529263644) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 9298239979323086733370) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985305) (lf 1044957722653294666) (lf 17248985305) (lf 17248985305))) (node (node (lf 31338296188949) (lf 702640712344371216) (lf 1098976173398786098) (lf 31338296188949)) (node (lf 35738222010401) (lf 95663149137960) (lf 35738222010401) (lf 35738222010401)) (node (lf 8389402717) (lf 9298239994716249522262) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 1044909887320309768) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 8265069165716397735952) (lf 7969885260326791331908) (lf 1564827)) (node (lf 99135754527527676485861384) (lf 8043591159733843034158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 105013292908564) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1098959680723648524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 9002812830075578630164) (lf 79791760533807327459983364)) (node (lf 92484965266054652776169490) (lf 963875879145439256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7583965201) (lf 7600896327959819272246) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 972882535221231672) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 98959536488483) (lf 1044926379995037734) (lf 10403094675)) (node (lf 35737953542185) (lf 7084369465202851627036) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348761) (lf 1135012667535818816) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615731) (lf 115461539594322) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107127819) (lf 1080943082922639376) (lf 882806689282687032) (lf 6107127819)) (node (lf 1728707) (lf 100061195714600) (lf 1728707) (lf 1728707)) (node (lf 138553499295900) (lf 122604673794056) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105585) (lf 882780298319200264) (lf 2105585) (lf 2105585))) (node (node (lf 4362346513) (lf 819740897712504856) (lf 1098986069003206724) (lf 4362346513)) (node (lf 1044953874296242312) (lf 8265006131814288850990) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 1044940126843371540) (lf 16040911015) (lf 16040911015)) (node (lf 3506473) (lf 97863783038988) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 909834881834975244) (lf 1106053)) (node (lf 100617059360903) (lf 123151745089560) (lf 8560262136579375169606) (lf 100617059360903)) (node (lf 5033730061) (lf 819754093865517108) (lf 5033730061) (lf 5033730061)) (node (lf 7315742795) (lf 105014501408806) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957195) (lf 3260771) (lf 8117450179329202356244) (lf 1140957195)) (node (lf 64325524299827) (lf 138546787287064) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076883) (lf 1008906378532257846) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 909834889686761540) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 105558753960000) (lf 7248412714) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 7600959364060951412764) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 8265105225299742343240) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 882780298318807048) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 6863008529720864587792) (lf 972885277557686332) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 927851479636181032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1013431976714764448) (lf 105015306240012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 891787500258377736) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 115454224498700) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 900818886352863256) (lf 120953527566416) (lf 10920940896786378440712)) (node (lf 1695823) (lf 8043645206227906461748) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 860288695843356722) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3178869) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 16443154581) (lf 927827290380107804) (lf 16443154581) (lf 16443154581)) (node (lf 64327672045637) (lf 8855337977568157040698) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1004418178912763974) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 981863889643962384) (lf 882803390747803698) (lf 5838921751)) (node (lf 11658900736126696767540) (lf 8265105201110486532124) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510321755) (lf 981902372551442516) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 8559955857719852957704) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 7896071233846752313360) (lf 115455969345596) (lf 221207)) (node (lf 48933703852101) (lf 1080981565829988392) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 122610042732556) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 990866692060708872) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 747678906030800916) (lf 11208417415)) (node (lf 1581231) (lf 864793387331960856) (lf 1581231) (lf 1581231)) (node (lf 5436465169) (lf 963869282075836468) (lf 5436465169) (lf 5436465169)) (node (lf 13577312605488510992464) (lf 1099000916571226162) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 91264834306086) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 6715425576528734748700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 8265042170506912530496) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443449529) (lf 122609640030288) (lf 16443449529) (lf 16443449529))) (node (node (lf 31338296188937) (lf 9297861653864642740240) (lf 972878680487854136) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 819754091852234792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6241820701) (lf 107764958093380) (lf 6241820701) (lf 6241820701)) (node (lf 9445859000902036996286) (lf 7305712368694143107080) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 981863889644453904) (lf 9002902928456405270596) (lf 1826967)) (node (lf 128107668906183) (lf 6863008546213539004462) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876165) (lf 1004403881905946644) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 909818389160312844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110510650499205) (lf 3293529) (lf 7748461254658811691028) (lf 110510650499205)) (node (lf 102816619602099) (lf 1135012667535654936) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192721) (lf 8855274924974350483510) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 105015709368376) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 109955994943523) (lf 972868786225610790) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 9297978754052024352796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972287513) (lf 8265123235300205346880) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599027) (lf 1004423677678944344) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 7084333429808762830864) (lf 909828287046959160) (lf 12550643867)) (node (lf 125357748953282) (lf 864793387331960872) (lf 125357748953282) (lf 125357748953282)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 990866690986704904) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329821) (lf 927827290380009496) (lf 945863681135755332) (lf 12953329821)) (node (lf 58829979607051) (lf 9298059828740921819182) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 105014500868134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 909828284765110284) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 990899676335603724) (lf 1204359)) (node (lf 100067236438150) (lf 819750793317302296) (lf 990902974870585418) (lf 100067236438150)) (node (lf 6241787973) (lf 7084387492795500675124) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 105015306240042) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3211625) (lf 891794095449096212) (lf 1171471)) (node (lf 64325255864341) (lf 1008926169741606936) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995625029) (lf 8855401025763917086774) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 945863686705791044) (lf 16980549861) (lf 16980549861))) (node (node (lf 810733704834072708) (lf 123151745450051) (lf 134148204101674) (lf 810733704834072708)) (node (lf 137451705688218) (lf 8265042150715703230492) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733373595) (lf 8855419050058031251528) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 990866690986311688) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 8855256889685120040976) (lf 1098986069003108412) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1080973869248479272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843877) (lf 12818284556) (lf 843877) (lf 843877)) (node (lf 3260685) (lf 945830694042075144) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3260741) (lf 7248412684) (lf 1105927)) (node (lf 10994736881380318601250) (lf 981883680853491736) (lf 972892975481421906) (lf 10994736881380318601250)) (node (lf 100949364644900102929465358) (lf 7600959377255090946100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3252619) (lf 972858890620960788) (lf 13892968591)) (node (lf 31339772698647) (lf 1008892084880736284) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 981886979388637242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 122608834936902) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 702640709391581200) (lf 1044932977064804402) (lf 14429642887)) (node (lf 516155) (lf 8855446047466539712540) (lf 516155) (lf 516155)) (node (lf 68725718605909) (lf 1008926169741606996) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 747672308961034248) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 9298023783451228373008) (lf 1098997064119550012) (lf 86441664369572614215221262)) (node (lf 48933166948361) (lf 1135026961187029032) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 127558314950668) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 747678904554258444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3162451) (lf 9002758786880050085908) (lf 1122313)) (node (lf 1974465) (lf 963872580610506776) (lf 1974465) (lf 1974465)) (node (lf 62128917192783) (lf 1135006070466052148) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194345) (lf 1004410481391730744) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 4496621592) (lf 1098969576328626214) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7600869292068403839004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 8043708263219759530048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 15638143161) (lf 12818677840) (lf 15638143161) (lf 15638143161))) (node (node (lf 84628054252200188107210772) (lf 837748699420753936) (lf 1098979471933276216) (lf 84628054252200188107210772)) (node (lf 17248559289) (lf 98961684070440) (lf 17248559289) (lf 17248559289)) (node (lf 123709890977949) (lf 860268901815189512) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 801715507710803976) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 8855401004873196158992) (lf 8117477227315245695044) (lf 1318945)) (node (lf 119310502109321) (lf 7084387489496965791790) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1004410478975811604) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 91266713174028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 109960357789828) (lf 3539291) (lf 9002839851673342902292) (lf 109960357789828)) (node (lf 133603213615283) (lf 1008916274136809496) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033483997203) (lf 8265006136212335362102) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 122608700391484) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 123151745089571) (lf 891820483057057834) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 7896044218846057807900) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210304249880) (lf 9298167925027583557696) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16846315739) (lf 1044956072647655516) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 9297942718657935556624) (lf 101162318168120) (lf 12550627467)) (node (lf 125357547602052) (lf 981886979388424232) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827031) (lf 1004421473286946824) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 1008892084880637976) (lf 972885278900027460) (lf 15101075617)) (node (lf 129207314768011) (lf 963865983540953134) (lf 129207314768011) (lf 129207314768011)) (node (lf 108807456308923179341512744) (lf 860288695038050342) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440943) (lf 990893079265738764) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 872488965) (lf 3277117) (lf 108857020432396) (lf 872488965)) (node (lf 1035927981531652230) (lf 95663149137944) (lf 990902975944425546) (lf 1035927981531652230)) (node (lf 6241787917) (lf 7896044232040197341236) (lf 6241787917) (lf 6241787917)) (node (lf 68727060930661) (lf 122608700391466) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 3285391) (lf 909808495837659156) (lf 5301739535)) (node (lf 12416622771) (lf 1135030259721961496) (lf 12416622771) (lf 12416622771)) (node (lf 46734814781461) (lf 7379562422871689527354) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 1044957722250641476) (lf 7986896983) (lf 7986896983))) (node (node (lf 810733704834072708) (lf 810727101253746704) (lf 97861904072754) (lf 810733704834072708)) (node (lf 33539064504349) (lf 8265069172313467502620) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855771) (lf 963883575726997582) (lf 138003407855771) (lf 138003407855771)) (node (lf 140754468946140) (lf 6124985639985762959368) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084564) (lf 7600896307069098344464) (lf 111057922768956) (lf 990879889489084564)) (node (lf 57729259987013) (lf 1080977167783411752) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 122608700391436) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 1098953083654373384) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 990910671452045324) (lf 4764803079)) (node (lf 25841409253391) (lf 837769590141796376) (lf 1098993765584830546) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 8265042163909842763828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 909832140035276850) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 3391869) (lf 1098959680724369428) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 6715398554930970476572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 8265105217603160948794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577798361) (lf 1004418179181199434) (lf 16577798361) (lf 16577798361))) (node (node (lf 31337759301653) (lf 6862891436130552741904) (lf 9002956961756329164850) (lf 31337759301653)) (node (lf 1564859) (lf 819750793317302312) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 1135030259721961556) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 882780298319052808) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 8265042144118633463824) (lf 127550597431356) (lf 1564833)) (node (lf 57729796874249) (lf 6715425586424339398702) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 134153237331980) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 81369229328396) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 801722102901522452) (lf 22541666230281)) (node (lf 32439284441139) (lf 1135009369000722456) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 8855446060660679245876) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 105015709139000) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 113254932701208) (lf 882796793678037030) (lf 3422773267)) (node (lf 31339772813337) (lf 8264952078723155656732) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 963875879145603136) (lf 53332287348821) (lf 53332287348821)) (node (lf 1108019664322756792) (lf 134155384815696) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269787) (lf 79170474672144) (lf 7748515317645549535288) (lf 1269787)) (node (lf 680003) (lf 1135006070465789992) (lf 680003) (lf 680003)) (node (lf 123160135155868) (lf 1004400582565707784) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105597) (lf 7305739390291907379208) (lf 2105597) (lf 2105597))) (node (node (lf 6509830173) (lf 9298239956233342550032) (lf 972885277557784644) (lf 6509830173)) (node (lf 972888033719779464) (lf 7379562416274619760686) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 945860935041040404) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 7248101388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3440993) (lf 990873288056471572) (lf 1006739467)) (node (lf 1089971177462849682) (lf 963883575726948376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102158438002440724053245970) (lf 900819986669961270) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 118760074313788) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004497941) (lf 837768491234181172) (lf 972885277557686314) (lf 29139004497941)) (node (lf 33539064487963) (lf 7379562406379015110684) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272265) (lf 8265069196502723313736) (lf 15101272265) (lf 15101272265)) (node (lf 16846119099) (lf 127556167499880) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 7379508356586416799760) (lf 8560280143281303289912) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 900825483422728232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537232) (lf 122604674187272) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326211) (lf 7969876220142187741192) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 98959536488472) (lf 9003002007648207601732) (lf 417827)) (node (lf 1053962173196812426) (lf 1135002771931168814) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404873) (lf 882810541465698342) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 111055640952844) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p36022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b4250849d211942b685684b523d1414e8299343140e0b8c5b2534385da4d0a86ec2ed05c2279a829ca6118e60b945bf448986ce1222828d05120a612d486e50518942127482853718a8a4d6a9b7c1dd06364db60b08190a6d712848f551ed896a12848f647cb90621f2a9adc1eb26b543460b486ed08e6142a82ac6f50625161e2b5858686eb00bc1ba4fd3a0aa43440c28fd2a6d33db478a81851e594d9e31b86350b694d962b581df0a8a160a9b1cf711e320614797502d881a109c8165361a12a47e424a91f0a47742ec8ff849f24754d7e1ad8029021a4c6c1b644898cf21222876c16d033943863b0871aa0af415c876849f21c14d766f68eed093e3aaa8d8d0832362127c8cb448981ea12229adc56b0eba160c95b8350862b0cfc18a5359805a011c03847f390461fca9abcf371e3e06147845355806a0dda9a9c0eb09154d4600b8070a69f011c10e534d8aea15dc242534b8bd6179c3a7426b83fe09aa9a4c36701d612229a3c6f506290d663b28358a68b0d9c244534394860b8453053418bae00fc99fc5f900d64cf644c878f90f21e3a99dc5e304314a4604e83390c5e1d6423792c50ca61fd694887f4a67302741224317867e0c5a99bc33f0dea0c5a99ac16f03454cce2de85f8a65f07f404182348c87190c31f85b489eb12f427a4ff583fa020c11d45958eda16527e1cfc302a2052c7dc4fc39fea05247e15027a04e4cbc80b840d208d4cbe813932f0816406a998c3b90b7a0db2997c411204f40ac8138423201d4cb60188116a6571cf439986e0a6531d4c38953278826103c8fe5325867e19ac3378312a64707f4043823a907321e441c53218b9e4c7e01a82048f6321e43d8531d8cb2195c3a7531b90761ece41187b2a633108c2128f1a8e0316bc2d887008f0b17b43c25317820a06423f6c7430e7e1cf410882d7039609323edc33d0ede07dc1ac47a38ede164a096c46f03d21d642b5862f0676027417d887b1102232445487cd0fea231c3d188a7262a091406580cd0ca2194c2ec803d0106007c30885b904761fc43f68879116e1df444687db001a169c106812d0d4206dc398815f0dca0c5a98ac62f0676027412153138ea61ba4311853b0e2a194445f88c111454c463ab834ea61f15ac3ac846f0b094c3615792faa61707f433082fd04d249d411b53098cc212b406c810d04d64c1e3ff87a8a60b4b6c3af874ea6070d8c2bc8577072d4be63b792f8a6031b04369874ea5ff052c256810c8fff22ec3ff52fd85564bee0188204a5f315cc0fb8594a5ef02b406a52f5a5ea47942e19234a5eb16fc2e091e6a5e703d424642bd86720af2978c78910694ace19a92b2a5df0d8c02680b7072d4bb626f84e7151d4bae8ef842720614ba60b8816d07f54b9e46487f4a5cb06fc0e880d4a5c715ac2c2818f25c321f496fc8c10f854b76948884aa5b71bc437785b4a5b3185432352d7a5aa479496491d0a5ab4b54207840d206d4b5690d842720454b4e30b83f90dee16d27c9cf7b1f3a10347c952d1867a0d62967c1b101954b3637985590e3d4b2e0b1850ca59310542069010a58f18bc32952c58c5e082412244438af202dc22152c38ab21c82960cf7b257f3e742138f12a57b4af48f28425206d4af6211842920214aee819922f084e478295cc56b03d64acc2c292b7905a220e4428882a56b1dac37786930e354ace0f58352a5631bb40b48308a55f0cfc37e86350e9d0dce0198372834f19e407a827e834b06940dc81a6a55b0a4425a88bd81b2043a3c4c8bd0f111b8e37a874e8dbf1b8c39a86dea2fb3fd48be842122e14aae384868e8ef71dec458868ea5531adc09c82d2a54f128406d810ea54b1adc09c84d6a547077c0db85830f9a232443d47af913e1eba090c6b90d8a1d3a08dc3db00f101ee0908013023501e603d800f00f14a862b98594a53f1afc368874ea53b178c164929b809e087294cd289022d4a5e1b083d506e94a5637e8312800b00140019294a513039c07281d48faf17e494487d68887191422147238af21914223437186c20dc2390c7210e661c8a94ac66104d51f862bc84428f031e043f0484190f22102941c0bf25054a4e3988653118e4a4646488a0907b0d841bb47738ee620f2947c0e902394a0e00e9283251b0d842e78376a51720f4944c8bb112949f61b0927c8fd322ec3f448598ef62162943c5d706f9225e2fc87778eee225a942c5f90b3e1a1a401c77b10054a0e00f8023202120fe3bb883ea5030d841ba47d9917a1f6293fc5c90b9e480293ec5cb06ed49ee074811ea4f31f6445e87eaa4ef22ec3eb48138fae22ec4095275900249ce45b87eca4e317642fc526f83ca15ac232805f0b0a49b6067926b910249a645487a2a4cf04cc09b801aa4cb04d4098801a8f0b014c10e4351866a0d423c1c62f08c61d642b6809d03d2161443d88810f0a1e0c43887a3114e143406584150ca1498e150926181d209fa92fc66f04fd49760dd81c3034545be0b6817107fd456e92e916f084e456a92ec415081e459a8c4c4272311496e0de81c5034540168029009084a46ea802c4270846401292cc73b0e660c5a92bc73b0e6605bc18a5255a2a619348aa52539a3211944e0525188ba118422489c6a49f117c231844d19fd493624884a3215d40fe81f9043084a490281fc427084640fa925c1eb069d) (ReplayFast.packedGroup 6 0x29421c542183ba152ca0a541f8dfe14a2a0ec207057d506e2b38526a8331a9409784c4a82f05842a581df10fa4b7c0498192a82b11bc9ea53d18c5a4f42a09c09f08720eb4329541186a24f04065540f8c5e4f944568650a81b1c543e5c7cb1189502e0c993a9a752032aa04c1690a19501e2f19405808e086a9d2d3a50b094b3e9678192a8071adc3a754018bc6086a9ffc12b02b54ff63ab8350a7f712848ee53f98bda0e529fbc1c501a94fd60b1853f27e71ba428653f19046230a9f7c17b0dfe149a9f6c10103214fae1c0844527d31d1426c465582aa1efc43b464f8caa1ca432753e783be16129f2c1dd27c71d6c1a853e18aae164a9efc71527bb1cb432853c18f4a20b22adc55b27814f6e3ae8350a7b300b410253d791061fea9eac75d06a24f4e95b8584a7a3027c21b53cfa4d203329e6c8a70ca522b641788aca7971dc441953c983ea164a9e3c02d26c14f16176834aa7874edc2c353c183e2164a9dfc7bd10594ef60b186e9277711cc28553b98b0a4ede44188aaa76b212c3ce53b384aa01e29d8c5f5258d4ebe3198244a75b178c9a753ab819a4c2432953a9a4d21f1a9d3c6e90a154e9638a93a3916221f29d0d30f273f49ac066539d83e24a829cdc7f30fa94e6601893618b9208129a0c12b02ad4ce63bf887aa663010c02281d4a64f1df43e9526d88de49b49875311836e224a985c0cb0ca24c263d388aca5ff170c9be52e3913e169a969c6390cb54b2e1c084d8a593027c06652bd8eaa152c2c152bb914e194295cc0f50cf20a02956c00f002e047a096c33f02594a8e2b592a2a50b16ec94247838a5e1e0a943c3ad2681492e0ff9308a1a3077c97148cf851e4c2a466d0ad26c1232e01092fe91930cd495c48c7a57a4aea2b6c56d21a1230620a9326917f008c998437786ca0dda45dc33b26710c4e1a183128f4715cc3d148b9866a4c4245bc56d259522a61ae9286910b101c964487986ca4b4a43ac0292559099e0ff826686a70cd41a942438676090a11bc1fd046d08ee0fe823a847307f411c45858ad616121bfc35d06fd0afe19c82be841b07ec106424586760912160c33905810c1e19b8306846b07f411a426d83fe09b2134c1ff04d120c619a924a869f0cd41a7434d866a0d321a5c335069511fe1af847e86fb0d741be45098ada1422286c56d0a1910de2b884368a0f15b428347cf90621f3a417c831105d204641888108ffb20c43fe47bf90621efa3d3c8310f4d06de44281b68f9322143e44853910a214a411c88510e91e9644287a48f7b22143de400d90460032410c82310411e6e411879a8f23208c3c848079046201a3bec8790ef921be43c886e8f3321e43cc48a79152229a428c8a910a1211e45488468ff322a43fc47e591521f9242ec8b910b9202645c880890cb22e4432484591722112458c8c1117d21ce460887290b7230442d48499182212240bc8c1102d223e464888e8eff23243bf4871919221c2430c8c910c1212e464884a902b232440a480b9192202a44fc89f116121b644f886c903f227c40f481d916e20723cac8b70f29222645d88888ee322ec3b848579176215a398c8cf0e61224e46687309123232c398488f918e1cc22d3c88f0b4d223644685a69117222c2d348899112169a3eac8930b4d1f4e44885a6836f1f4c0db47d18fa206da3e7c7d5036d1f363e781b68eff1f340db400d8efe00323bec77d00191de63bc800c8eeb1dd400647718ee200323e1c1df0ad6161443e88c10f8605840c888bf0dd61c4c43d88c9102a0a44184430d866e0c32184c33706110c2e19b830a8a1715b428544bf8ade12fa261c56f0985131e2b784c6898315bc26044c58ade131221ac571086910e62b8843889030d7c24045838ad6160a2bfc56b0afd16062b58580a49b12ac92652e183d64b8282ac33f20a90dd61b083748b2b15cc2ca4359867a0d629aac36126a94d1e19f9346a6a70d9c9a9530f83d24c3a959c75d25654c8e3099322a5d30d9497452f38cf24bca958c33725610dce1b08372a52f171c94b5295867e4a52126c3430499111e2bc844686df0d841b7440186ca10021fdc36507f50fe61b283f8888315e4220443f8af210fa222c57908890b461a082d085ab0d0416a42d786820b5a242c36709094e5e19f831286230cfc188448d86ce1232243c367090d0e561b1839489b715dc26d44d98aee136226bc57709ad0b3e1a082ce85a70d04169439786c60e5a1c9c36307250e3e1b1838e87230d8c1c843fd86ca0ff21ffc36507fd122e1b3848a89a715dc26944d58aee13522c8c5730b2114a62ba85288a4b15d429245238aea148a293c5750a4d45be1b2916e8b1f15cc2c7458d8ae616322c9c5730b254d0e1b19342a69b0d9c9a6530d8b9a4c32952c57725494aa61a092a8a72b00cc93e539380564d4408b539182ae4e3e43f87b991721ee29c6c02906d94e2e01480db2713043c9c3d31b06d91f8e45c87e290cf203c4428866901b22e4406538582de06729c1c1851e354e0610b8219001e4dfe2d48204a6fb1a349bdc36d26f320e4459505781b24d7a828d05120ad4dde0ce81710ab94dd63d888b2a6e717ac2f186daa687014c2f68396816702cc057801a86db0d6c1b652e18ad61d742c1525982ee49628f4c75d09da1514080936525c24dba856d0ad092612b4254908aa15b)) (q (ReplayFast.packedGroup 6 0x14c10f556386820d0c99d55618c121b62aafc04900ed55760a8806aaab70c74528529780920e52709c31b065232f2707c02f107937ee287855c9bef12b43464df38e761d2436d4def87aa370e2e3836e9b0f03d433c82828ff300cc94b47d18ff21f42638c10d26ea1a32604cc711b86361c6048743067e1cec0df81c71c1e37ec0ce8def030a5574aad8df7055a0a7c709871b1be61c2417e8afcaabb37ec7078c090e860cfc39d833d15e20bf46f982a71c261c6c3848b0caab737ec6048743067e1cecaae82e115520bf418e8df32ab62aeaaaecdfb18121d0c19f873b06822b9417e831d1be62bbcaadc2a70e3531c66048743067e1cec1a0833d055e0aac1528e131bee37cc6fd8e0f0e3637bc38482fd18e22df41708caa984b0c6c612555985fa555e3088ff4aaab0bf4136486790ce541aaa9cad315a20c745715551875a175c01f837eaa9f0e7c2eb9332aa9713249a4554189920f3ca9ec5e1072954ee075811c9bff172c1bac3d706e93026a9d833f068254dc6f98dff2a7a30246fd82fd1bdd37fea9b8df3264237fcaa7953b1c2655046e1954b096a5544330826b0ffe22bc3465551aa6e0a446f9554fa64237fc2e08e0eaa8f0f64aa3553b86820cf417c953aaa9b1984346554b867e0d0406b80d904f637caa9dd53b067a55146fb554996ae0b8461555478b8e0dd2aa2d54505c20b94516554593fe0b8c5a9554386820cf417c554180620814a9fc5c90e760d043a4833d05f21b6aa9dd5371be60d0419e953d1c260a2ca9d553daa6e37cc1a0833d261a370c144953b85f237daa9cc02d0b9a0812a9bc33f068209f413d85ad2a6b004c102553386820d0ca98c047042d54be3178650aa5b0cdc375888eaa5754ac613831d183154ae1908327193d54a64058824aa4f1d6ca08c1e7282126e6a9389b919fe116c4df49b988de115c4dc55279382340422c8d18aa4b2b546218323183119ce33b86728e2b1bac38a55238126076c0c955218c5e11b432954b9a9720f8aa31c0a528c5547e0d8850ca98f07a404f94c70b0d54760bd86ff0a494e8e3aa93a2aa371da436e546f83ca0184235946eaa33029c054801aaa2f1da4a865515a7820d4aa89c1612a231bac18447a383ee1e8aa87c7550a6216121c4c3890c020f72a86c1f10b21542e0fa92a0aa1307a42358586aa0f1a9409782beaa0b154ca0655038a962eaaa06c32328195406932801b04e20b4aa7fc53f0a7234faa7ec46908a22c82a7dc457163153e609c84daa8730794a1c54f78a6227ea90fc1e502b5475e0b5819c81e7409c46091d7084e487a077c0f301de075290ed21d2086103c8fb54f5a71e054a81fd03f23e553ce2a385490a822cb2a78c1e3064e1d5c174834ea9df1d5c374853b288d53b619f816f03a953ae0b78316a9d30184a3c54e78a8613b49ad54e58c8a02dc22254e3a6f21a1aa20c12f2881205e40b8826a7b707ac9ed54098dda5022a70c44b08ca11744dc54df82de4d1a98bc1630a724c5a95dc5530c461d4c0ef846328a24aec9d2547f83b61d4c049947ea8d71d4c0f4846f0a8651aa967c1db0f4a1f2496754db8126076c23294daa9bb076c23787590a8a51aaa6dd45129b349ac06554d7825e1a940db880f057951d6a3a80ca828307a42b580cd0f3a49a43bf88810282161a99cc56b09ce04ac99c8586a9ab1f343dc8152a9a700f410654d180c2056aa67c0ff03b20642a66c6e90e29532e3de880ea96b52d40c84073805601caa64c62d298f10dc428c8511101531612f92b0a987097c18454bd825e52f2a60c0e904f552fe09c84d8a747160c9d18712a97b15bc19b86a504be204615e88110e614e963aa93a4a8831a9415e484fa882213aa5dc7cf10a952e602b80cca96f4ed406654b58f922062a59c207117550360b086eb281a064a95dc8810e5a4aeaa58c7cb0e251f0e2a587c2a95f058c28554ad8eee222aa55c7b10fe152a63be87f0a94b17e43bb8834a4b7069492d81a3294a0352a53c4ed25c151360f8944ca94b00ac036947aa94700ac08e5461867e5182a50c02b2662006aa4fd1b720fa12d48c7549da66201c2a4dc02f06e152663dc882906a5525e0159495a5120472a49c1710aae068aa48c17b0629523e432887ea91b04040c7548b90e621f2a44c1e1290f017c066548586a2064ca41c7c91059520604f80caa8ff188ca2b455b8ec6156aa3ec3e908851fd631792c50fea1942a3dc16b02da006aa3cc12902b551de0b881a2a8eb49a43e8547390e621329d5c5f500c64eaaa38c16f266d51be2c3938f02b91e0e0b486ed0f0551b639a873d0e3d51aea27930ea8d31bd438f54678d5e1d3aa32c3eb28c718cc21b54618df20c54339c6730e9d090e3198242a8bf07bc99a545d809201caa2dc6fd062d516637985550e3d515e04e862f261551560b0831b03254ff619493fca82f0c8ca0b54538e8a0932a28c54b0eaa1612a27c881114e49a443d92e7013a18bc96388bb044a0332a10c329284151363b68592a897172c94054498eae511e1a894458e2a510e4588826a8832194262543f80c203329eac1eb27a950f69e18650a87707a403084f12873161ca1bd38f02b550d63dc87a0a86706c4a0854038aee500aa18c06109e2033ca17d26b0b0d50b6973879ca8571bb41f5850ca8530d3ca13d3bf02b5509693282d4a847) (q (ReplayFast.packedGroup 6 0x15d42bc83fb07f200442d5883cab2f118c54240a38ae615e45458a7d08ae2a32050c0a101461dc2acac5770aea5302ac9c5770aea15e41c783910b5e00542005375821a4b969ba868e95374b94ac98a970a962a6aac9c5330a7e2a7a52cc5752b2629a452c831d1535564e2b99593153e14dc54555938a6214b454755918cde1a72121c0a50485563e1e8944694ff15cc2bb857914fe2a4422b8a92ab1b077cac5d5650b09562698d8108ab0f036c32f9326ab0b36dc2138f00ab071d6c31681e708b64f369e68352aaeb1d64237930f2acb4edc32955558eb60d329e6d3cd1055510ea218712aa6715dc2ba94f6a65b03a499654fd896a127c6e08dab29f719b49a654f9833a157aa7bc0eb090d38ae33080d906da20cc41d88370ffe1ecc71554c186ce4bcaa42cda126863622a23c049072150ce2a984670126076c3a98329286652129fccb2d0a622c9a9fbc6ff02f60c5a9cdc3290646293a002c5c3115e22cc3ff8839000a0db2985c7570dd2511a983c05327f14bc6a7e94fb161d4b964fa94f713ed4aae3b386e08dc71d843715251a60e09b277ec3b50b7a088c2fc4ef783724fda775c5e31cb93b9613692752aad3b2e2f083928f2f1ebc3cb4ec58ece1b6475cc7450cb53ad627f85949d3b0a640c292a69d1f030c91a40e186be038404087709d1739ac3b3874e9ce310848554e6f8aba05c42b34e6b8d561402731c5d7075a00fc1be4e5f853235a40c288b30f624a9a72ec2c30439396637a871a9ca31764a694e4d8bae0eb42fc4e47858609fa720c08b062d38fe35b94f89c7705dc1884e2f8a1e4d4a715c89f04da21d4191868e9c330774a424e1781c6199c2404deb801609b2660ccc1198a14cc57e4de584da206e3ff881a9bbf0364014810d260e09aa3c0c781107537761918ca29bb71dc43d44dcd915e1a226d2cdb91b3610646d24d7b829235ea6e4c33f068219bc153827c9b8f0a7ca9b4dbf867e0d0415294c09af70ee49af4d6d9cde106472f4d698942197c9554d618c464c2a6aec3b11bb9355e1a1833d04b5354e034933d0bed30261f2928091530534086477386860cf4972865b04b5184e1a1833d25ca096a23dc66d268910be17e8e1c810f3024ab1808686ff19b42da4265a5e20db2119c02306da4bc40344087a4a230241198d7b2b0654ccab283410686085c10c93812af200dc00a80170b5216bc2d885d1010e35a46b08d5d1ada4bf4ac28d571b0200a4454408786860d0410c85af042e00549c082850ba216a401b9579046635ecac19565010e3a2c72a8e371c3a0d741d692fd2b0a07fc6ea8ea91cea036433082fd04ca09b474795751009021e1a18341043216bc10b80150ba216c400b8037270208cc6bd95832a6655946b68023010e11ec454842f0b4a199c3098e591c32398c72882fd06fe210c3f98ff51b25184e1a183410432085c2e885b1002e00dcab295851d7238ac7438eeb05fa0dfc42187f31fea36fa1bfc37f09764d12217c1ff06b60d0c1a082190b5e085c00a9381050a174401b95651aa60db441987730ffe222421795851bd638ac74380d92aa910be72c8e1906fa184c21783fd1cb9354e0ff835b06860d0410c82170ba216c400b80372aca354c72c8e191b9a12c424f8e6b1cc64d14245850f097639741bf86130fa721043e94d5383fe0d6c1a183410432085c2e885b1002e56146f58e2b1d0e12c424f82fd1dfa3bac132848b0a1e3b2a454c47b03fe0d6c142866126fa12d4257849d1ba237946ef848b0a1e376c6e382fd04c911ee0ff835b050a0aac9868e591c3239c4728866105fa099472e83fd07fe10bc45488430ee6201c419826d06da038c2578e630a1e39aa132c61327364c8a043c0232aca54cc6bd8d6d06b60d0c1a082190b5e085c00a85d10b6216a400b80372af208ccac18e3b1c5e385c97e958503fa372472684b506da20cc3b9837d06fe10bc25d83fd1c7e184c04388890ee211ec72042339af6560ca9995650e760d043a4834305b2391c10b8219270255e401b85d1046638ec6ae8023044e4a1c0a48e251b9108ce6b68d530046089c75a8e9d044e008c0ff835b05b20cfc39d874906860cf40a482e326662d0c5b786db112a099415787710466371a75ac2d9067e1cec1a08749067a2d845b18a010db61a640a482af16da0c746e84e9d80d61e4444d93329aa7354c2138d7c9c8f35eca998d69044e559474595831c8e4a1c00f8d9a9c8f0b6439d874902923754712d30d0db535b61cf83b91ad935ee77f95831d3a38940fe95651d6a54cc6bd83a1007e0d6c1a083430c22085c10c9579002a16bc2e88e47081a3b141fe83ff085e0df441f888b0cce108c772850f1ded560eac18e9d0b823bfaac2c34106860ab49c055838b7216f475155818a1e1212aa2d545169d415e25a9056aaff00fc035557d8f260252abdc00f002e0472abac8412aea0ff2abcc33f06820d0c10b8017050616c410c5577807e0524035421f84fa09ec2d88017043d36d62138db4aaeb10bc1be525198120d041a192510b520862ab9d4ad0bf155c63088888aadf0a1417c556d801e20f2928d251181155ae6fb9375119537de2dd82911bed55a63ae852f1191559e41f87749bef19846fb54e18cce2222720d3451c8149461a08343107a003c10b4cffa9c2494467f844f137d55961a083430bda) (ReplayFast.packedGroup 6 0x1204a4284211d6d14162bb857501ae036c2468dc4890315e42bb93431c0e3b1c70084191c21059e2bb85750cbe19846e292f3010904fe45787ff04da0bf4710413d873201da07dc0db092a22a2050c2ad2a7100e62f885d10bb2175c01c8d6f2b3633042ec85d7007235bc09f82850ba24f64a9c85ad1d760a5c1488e5b0142021201cc13f050a17442f88057007213746bd83c119824c840a580fb26060f8c53940fb8e721d1c00782050b9a1b62050ce0300770b0c13f80171cb900e62f88cc10bae176401d8ebb2a6656ac1dc8023027e165c2cf85730aea12d4148836d106620ec41b88570f66227c04295951b8a00e406d8109090205fc34387030a7e158c75940398bb2175c01d8ebb027e0a4404295951b8a54ccad583b90046165c25a836d1066215c2cf80fb090205142eb85d92a6656ac01d8ebb027e0a6425a80fb0072353409e85690baa167c1dc80230b2e0db4419885705220214aca8dc508fe131443487cf10ca20d43bb85d30b42168c0b385050ee2224402d95b70c9617ea042c5770af2276201cc3b90046165c1b688330b42168c01c8771010a386a01dc5d70bb23ac436785f11982175c2ec8e5b0292175c2ec934f1d76089ca9995ab0772008c6a685970b42168c2b985750af253ec6e2849f01b60db45458a7d151220cc41d883501421ecc3c88777021201ac2fd81630a6600ec3ac92a2aa6704fca7fc28526414d3e09f85f1052e330298fd3210aee15d424380171d870bcc10e413f827e56ac757c5cf26a938a61569320827f175c2ec8147027e368625a849f1aa338a475d413f827e175c2ec8da11d6235443678eba9aa3175c2ec85d10aee15e46a8839907720e3c6b78e031c7b00b4ad34d51828e00a42cb859f26f935362bb85791aa24d0c6a64da18e8e13742f887390db2175c2ec8da11c5353ec6e24da19c5236842e5931e9c530ab409f474b8e961ce432d4da1ab560ed46bd85d70bb2165c2cf85f11c523acc6d085970b3e15cc06d802926be0db4419883b10ae1ecc23f8481021e139c629869929fd38a62b985751b42036c014935f06da20cc41d88570f6611fc08784e702fe314c34c85609af7175c2ec8d7b1c523aea6bdc5d70bb217c424984ad1af63712714c5d70bb217c4a7d8dc5092a368620994849af754cc71449d99c7a4d0c6fa413f827e1d1c2f887390dc104fe2ec85d71cb6165c2b985771b42565409f8d6f2b82051c6e285011af656ac1e489d89af7036c24f8d7a9b8b15dc2bc8e0926863aba0a3c5f12b8a38a209fc7390e8e17c436d8da10bae57146e285d91cb617c4ae495ab2b2a175cac78eaf2b8e4d3c06d8d5109ba17542cb859f0b42168c2b48ec307320db49af88331076051c09f88570f66120423f810f098a058c43487cf01420a9c2bc8c44ab97173415393d8ab931ce43a38dff0db5571e2eb85d9093e1284ad58dff1d754d3e2ec85d70be2330401294849b4317642eb8e5b2b8a3714ae38e03039e1d1c16985d1269e17642eb8e5b2b8a3714ae387390e8e17c436d89d98bae53ec75785d91ade1d2c0e98739038217c47568da101aa56dc32d89d8ab8f17642cb85d10aee15d42bc9343071e4c0cac78df51ab60e641e4801701b20524ad5935f093e121c7044d6f8aee15e46b793431ab557162f895c381f23302ae0c5f12b7f1ce43a386daab7b39e42bb8579268637f272dc5770af2396c9a18df8a90b15dc2bc9484ab0b49dc3c34e2587520e7c74d4cc19982104c6c295852b6a3892addc3c92501389639c87471c4949b60f4926caae307f42dc957099831d0439c871f082633046d98dbd0e1a3662660ce29082600c43a08573038207242ba8db3062e36340d18d9919820bf46c895b981d20a9414085ad040956c61748157277e0d3a714c4131b09276632680c313b1104e20995b11c5156d62e692fcab27007c9434e299b6e37a471485bb2b7138a66db84131bd254cc7748e292b2656dc2ba857907f21834acc8ea7004e56d4419836d093a56e69868f04ab6b07f4ada55b78aee15e42ec85d72b5d56d61af87e911123fd4333865f05f6392ca7c8f04ab270e64ac98eb7074a3b6aad8c421084e566474a43758b9e0dd24ecc5770aea2762946c0e304d93b7e2038ede9d2300ac9a8811c8827104cad8928d084e105474855b385fa3b92946c031251927664e989d908e6275aad8cec908123b6aad7ceb726863842970c1eb0eba0d4c95b92e088fb1dc423e88888827104c6ecc1c1039206742b985750abd37162bb85790bb2175c6e293431bb13b0e2b985770a01104e7618413083e3af2a5dd4bb086d563e2bb85792b1d56b622c809f03d250bc06655ab8aee15e42ec85d72b5338049a18e8c9d6315dc2bc8e0b26863ac2ad3c04700ed3aee2bb85791c2a4d0c75d4ec39d86105477d4eb38aee15e42ec85d71c1a4d0c75955a5a76e1942a7cc66f01d20aa414053958ae607040e48575272a53e2ad1cb8305c62d9a1bec0410bb60df2953c65f25ca4a9aad0c5770aea121c9a680170b624c0aacfc0e9006204723e6c8650f9956769c88582ab37012498155858e821ce4780c5730aea1c6c2ae4ec78aee15e4763477b8ef620da763c049079a0e4274fc5ab04092a663378280952f2a6454b4a818aea15e4540847314f92a6622b8a989b6f3c04ac28e9f2b323b1c20a8db6ab33)))) (q (q (ReplayFast.packedGroup 6 0x16f4014836d10761ecc41983790ae615dc2f883e30b4253ec2d18d0509ce34222d1c4791aee3b8c0a48e690b2e0ea4042835d0ba60ab400988430cde391a2d0c479010a0de42f883e30b2e38945394147828e1416a7d8e98828f051c04284791d3612f42cb8e250aee341404283790be20f7223cc5050be233042cb84791bfe38a43a58a0b0b4235cc2b9857917362e9c22b8ba88b4317c466081d3038205247308d9501aa030c4af44798be2330423c94fb010a3a6406d85a28a0b11e4a7d83a90e8207040e485f119824c342cb85051d32036c2d08d6b044e395c15685d1033a367c71c83151cee06141468e1f05fa2b42282d30d0be233043a081cf0e7207040e487471bfe4c8471482a725a20b4c18a86990a0a068434382271ace35e452c818905ca2ba2343c5730aea394c73681890bab4fe4594447988f21a1c4548227010a0e7c2de85f11982165c01480db06da20cc41d87ff0f66219c45e95392b960a1471a85d51b2122a63438479010a0e7c2de835d0be233042cb802901b622a41b6883310761ecc45e95cb108522f66b38d5505261752454c023010a0e7c2de859704ca55da433c0db0cce0a249af82e504d51a1e367868690871ffc01c88431c6a3a1470d86672ae1210e06d80290fa6199c146826d021e0bf40c28d8c8fa736442138e4a8d0f11e4042839f0b7a1d040e485f11b2a104c012859701b60db441d87b30b9a394c0c2810f050a0a341028e31002619bc18b82808bab06140874479810a0e7c2de94fb075217c46d58413004a165c1b688330fd2175473294fb055a11e47218ee91cfa556471145d58be2104c0128085073e16f42cb836d10761e443d98687044e1752343c0252aee17566ba95392b960a1473e8e43030a22f22e9c5cd0ba9174615184798e82072433782c308630c5c13e43ef9a4a34f422c89d2875317c4660890907de38042de8597010a0e7c218935f08f238542f888a906da20d43bb83a91c16553c0e787470d9e37e416a82dd148910c62e88e090862199c6fa84791c2a165c04283ef1c020e7c2f888a90b7a0db441a87770752382c0e787470ba61b3caa78df905aa0b941538c0e8bf7552460745d388f238542cb808507de38041cf85f1115216f41b688350eee0ea470586cf2a9e0bac6fc44318b2e02141f78e01073e17c445485bd06da10c441944798b2e02141f78e01073e17c445485bd06da20dc44f85d11c12197c34682991bf910c6042835d007237c4ab88e1087df174470489090b2e0ea470580850ba637fc6ad8e070042566470283ef0b7238421f7c03f06ba00e42bb85750af210c44898d1f1a42398c23c8843107e00341f7888a8ba7174470485970752382c042835d007215e470a85bb0cbe381c1d295991c0a10c44898cfb07ae356c2e98e630c1a1f4a2e9c021010a00fc2e88e090cbe16ec484859706ba00e42ba85791226398c6908843107e0034445807d07de100470245d18b2e0ea404281cf0aee1d1c2ba85790be20d9c23892f305ae381ca7d934d090e56fc2d9801905b2100470284311a3e321c352812f10ce130a1d4c0850be20ea42e986871c0227642cb85fb0ba2356a4ecc4131b111a1e2f88cc10be222a42de85d3010a0ea42bb859706da20dc44f86871c1212f468246878aee15d434349098aee15d406d80d91c1253046fa48a980523302343c36725e653ec6fa8df71c29174e6c486871c0a02142f884130b2e22a42e98e0c915317c4209889181f23762343c08509ba0de42f8959907b9192e2be8b288bf700bc26e87390e8e17c4a2586d88ba715cc2bc8e07086215f469145b7889a2e722cbc5970be216dc2e980f90aee15d4adf864b096a4d742fd8e148c9715dc2ba8e011d3217ee243934d0026005c2d885ad1d8608122e9c5b70b2e53ec74c8ee9084e53f22dbc597010a127c25080db092a3aac74d85a38b420de42b985770be20f8428045a1ab9654e473b8e39050a199c70f8d9f2b663a9a2cbd3550b5a4d342e595990b4212842cb45a19d7e3b3c2038ee88b2f3b3476f8f048a0b15cc0e08481839215d40ce856082cf0084abb413f8e361582042c0850b7a168401a85b71079028e00c8400810b17c466084810b2e02140518da10b41028e6608e031ade1ce42b987470aea3ab43a580a31cb6052453f86db29f637142398a971501028e99082ad1d7612846e2934d0b624c7a042c5970be233042408d6f0b46174c3a58ead06c2141405181491cb639e43678ebb2642059c14c829f0d1a04fc04245d38b9e00d460445a38b2e17c466084811ade16841dc85a31d620f8c2e8c14b14e5168e1ad84811ade22fc41a8777077217c466080210e721d1c2e98ebb0db6168c142829f26fa198404245a38b460a64ade45a3a6fa24240b345978be233042408d6f0aee15e4ad08dc506be168c75d85cd0b2e17ec0078035072216841cc85d08bf717c466085a31d7617342cb95a11b8a0d7c2408d6f107a16841dc85d1917e20d43bb85d30ba1175615682048ba712046b783b900721b3c99982271cb517466b78eb102960f9c5394597ab4237142cb849f1d6217442d045a3ab4237142408d6f0be2330401085a3290a397cade45d1806a56ea2d1c5770af256ba2d0c5770af256a2282c0db01b214146e286790109165e25684951aa115a65078a0d09be282a240c4811d5a) (ReplayFast.packedGroup 6 0x56a608085510eaa13b4ad454e989da1514a7455d781fe040c57455d582022d5aae9c45714e13b5613b8ed4aba31514ad45317864a4c5aae7c2092a0d56763aa959cab9b1774305544b83ba0c941a74d559aaa512aae4d3f70abd571e2d885b30c8d4c7e07f832503b24c7c1a755c58202078c194855111724c7e414882d0f721f2498f55c18376135a40dc81b0661524613b9490ab7f0b4c1688135043556f63aa80ff0a9656a213cc73f0e8a09e4ad982d68f9715443e555bb82524e42adbc4ff2a1556760f284ed0206150cace55b383860c52ad7c16f2b5709bc18a55a983b2160c43f887d0f724b7c98fd31f02ad52d6700832302c252d24e7c641139d569e13b8314a71f15140808581233f4e3c0aa4ec7a33e3b1c8ca4efd8252079416f8efc86cf0d9c1b184d2ab430d9c33c85b4ab3709cc169539189da0794080939126c955de93384d8aae31d54ab8483183d60c9441855718a8e15faa28c4d928a2134aa39d3450a51383670694731c21553e0818ab0aa93079409494e8909f0294097884e8f971c4c3e58190909f0dec352884eaa6715341b581030d0a54cc0ab4d559aaa480c1d291ceaa7f173c2e69204aa6712e442d87b6a7a71d740f1854727a653c2a89c10103295426232844f17e553f600c8017017153a69c88580a9af09bc95454c782720b5aa5fc12f0985529ea5f94a715c152fe07f810118a9529e0818b2aa9270bd436d548583ca07844b2547f959e0404607546f9e2640d41dc9010a8cb1d542a18582909f213c21c545588e6130a604c1ed18110f1e1b583c6a8a304cc245544b9aaa479aa1dc129287150c60808ada90631524418542b8eba20c69e98830a8534efc56d54158eb2161aa09c7590afd503e2738d32a7fb4a2409d53f988a633628adc0f103a93fbe8ad8ffb1fda10347f753e18e1a1c248c153c582f605cc24553bd82720b529bec4fb0dc1443624e910ca42713c4a844fb19f6248041d09212a69f06ec26c534da2ba3d841d0916aa4434884824840f24014cf60ee832911714ce64398826a42348447d48f8f073a3e12908d211239a0eac8fb521187420edc90841ab81fe054a0cac1950352065a0aec25d288105660ae81ab02b14c7e0d781908f871d543e15303989a262c22c8c5e9bbf12d415a86611bbd25764b3895d25e7115c4b252c594222e2c1718b6aa54f078ca1452a3a5720b5a92dca11175213b45dc524b99ea112c66d522380a6086a4edccdb08a233d24e4c9c90896276a64bc12b0252325a7c8cf911f660e7c7c3520b80a2133c1ca51cb8a02122c26d51c78022005403b4fff808e011416b4f8d882a10da77ec0ff1df74e442c34ef386f61312777c10302ad3ba61d683b923993b7e99e80689d970f4c0248eca9dab05bc18a4ecf9ffe10347fe4ec7881e40226edcddb021d3b0e9029223081e412a75fc1ed03393aee01484b50cc24bfa75bc66101b209b2759c0f104fd3ac606c847893b311b44ec4ead89424a9a2b7c56f29ad3a760f293389cdb0784a184d69853235a272fc5bf1cbd3986278946e9cb71164a634e5183c253a2721c46728fd38f63ad940e9c4711aca1d47c386421f0a6f8c291249535462548df09a5f35446974d1f81e2347a489c1e912251b8e19f86e29c43176477e4e15804a3a72708c0a528c938360b4942a9c1707a4a0a4e098a724ef2703c1e12789381619d92c49a430aac6904e03844a3942700c3232a2537fe0f893e09bfb07749fe4df983e2524a6fbc1df28a122fe1ad88be90631d744184df5876e12ac1b64df18b860edc1b64dd98a1e0ffa6e2c52d294d36ce0f6925a9b571adca5f4d8d8bba177c3a748518b0a214421c49b99b1a26e26d0c1710a49365602883909b2336441d983a7238d36467c5839b1efd36366c68d9108aa11b46944d919b1a271c22989da9b1b11ac23484511391362602681d49af71174230845f13b535e66bc84eb09e224aa6bcc92709da26ea6b7cd5b1a3634fc2778a9e9ab7356c68684ed14f5356e27584f1151d35366ad8d6f1aa20eb46a64d6f9ab634bc7bd83a51f05356e6b78d511ab635326b7cd2f1eed356e6a883bf238935366a691e29aa30ecc6a84d559aaa0e7c1cd92329aab48541d8920c9aa30ee41d0920a9a9b0efc1d391ca9a5f34bc7cd839f1f1134be1d8839b1f193486986953f25f9347e0e481c7190f19cc1404c098af202b40ea4adb83c6055a54bc1dd03ce078c48c4a8195022a5c61580ff14c92a5e082810114592a064f58ad302062c0a53fc31906362b7a52cc31906362b6a4ecc62d013e20b441587a510a6229ca0980cc939f18f42da4913813a11bca6c930e91931d744644909813e116c3168438917b07dc3b785909153022c28b83fe90cf1d7c36c48438a5e4c3a343c1ef25a1141624a84ad09561414755464b83ba51522cbc887105e4aca23cc66104d5051e23c81470b2e36bc9ca8eef08523bca2cbc1470b2e17469ca85a39b663bec2108ed48b2f02142f88597091e12f429585730aee07040e485a3164a067c07c84131a6215f46d445a3891e12f42b985770b4614cc69845978a5653ec2b981c1039217c46d58413030e03e42cb819f0c963b3a2d1c5770aea12f42478d2e828f17c40a38cc0875314cc4e74147828e11e404283790be20f7471e83a88b4300b403b4147828e165c23c80851c4a)) (q (ReplayFast.packedGroup 6 0x57d4b64c5e90e9d5afea9596bead8f514c16b56c5809a0e42b61c321064e328ab60c1e706a15afe669831919615af60f3875b13b20d42b58c63328c65ac41225097a12e429ab5dc66d090942f685e920280eb01d402180490889549e22d9526ad7306f40e28ebf2c1a0454a8c403380660dc2b5bc61707f1181639f87330cb517fe2ff860525b54a8e09c8dab254a488c95156b58d321c82b59c6030bfa4b6ab58c8530ff504460a38db682171da495040038222000c08556af8bc20f4c305558d8eb25632b56c31d15515aae7378ebf0acd425e844839f212d22161b18884ad532dc4556831b16fd5a9e17682e114915a965808ca106463372b51caab171a0c8c5b75631863a2ceab03d6312c0d5a863ac875519f1586e2fa864e9beb00846fa4d698b7e35a272fc0251cbd56de0f0961aa65b0a94996559b8d62566aa48c6ff2921508e31994229aa3008c6a854bb8ed256da76ac6f91da94ef635b93bca44717b4911447d86be11f22b8c57129751fd619d87f4a75711b49d5564fac9e5052442c5e50b69100e44284029fdb5a84b51841908423fb2b51cff1084e4572b50d17722ce106c7fd569f83ca467ab4ec013002e01dab4dc5dd0b8e182a96bc22f0fc620a28ecd1d9110a4b5a8ecc40325ad40ae30a83f88807100c204841b23b1100e80d840320555a665cb846317295776aee92a4ad2f477cb4ac42520615a4e1c08daaad23233485684ab092242caa07d40f1a795a3e9a9855901d55a361cd83b1233934a622f845d089234a2b45c15b2d134efc1a55687808e45eab42c53d0a9234dab26c08b0a3a05f2587d64d161d569623195a4ad071284809523d97b22f8418d8ac4a17b48f424f90bca6f705dc18b500f8b8600a425a937b0d2116de80784630b6d32b6656844d195d2c3e587844d16315a060fa92f696ef058c0b08b76ab4b1d64ad29412ace31cfc39b96708bcf179c10c540fa81e2a34b3fc4df1525503e276940eacfb31dc1728a6aacf731e41728a6ca7731d649dc8650acf32d8418d8aa6acc7598cb23567784de4152b3ac45f177159ce2718bacace31a6438d566facb62e2ab36c5dd2cd7172430555fd96fe23245ca4f099e32088c78454e983be0404a74500f973e112c5dc4885910a108420c900ea2a743141129152a36757f48d95669acc64f8ab33c06502b55996ae98a789e233c441cf8f18a42b0ee41d09214acc722b4b22566183e60d62693c4e71a4d597e8359077093a41bab2ec0db093e4d7a7c9cf93080610647ca517b8bce086a7d2c65f25fd3cce79984b5093e45ea799d1690942457a795cfa51e4e3cac24e8f329f4b597425a849f1f4959767c384a11ef9596e5bd831b15712e3e5cb844d171d562e68784e314ed45d69278caea1cf1d64ac550c9a192089c11090e6a19345d411290c8acb345d486482251ec134062258d00acaf42441d98f2eacab59547b88f6707623daab2ad655077e0ee48c55655a3260ecc8d352d988764b62b29c49109523e9291fd23f23ee481424991eea47f594c24884a9247d594e923849d246d58ce01484b525fd03d633c80f4a89758cca2556518e7e1cdc38f564f8eb25592b1fd63f08c6117c667564d88be1124590564b8abe1c7ab24c44d1c21512eaff944aac8303bc24353f9a49e3462857d0af093a423a4edc9db199e590466849db93b611a49fc56478eb60d4ab22c75b0ca1590ea0993b7a76e193a810c3a12041590622b8cc8a87b1d64a1e563f99a2117467a548d83b25232b1ec1eb0eba161c95b93daac77052c83456398d321b6ab1bc6990db958d60dd81cb01a958ceaff81e303ba27dab18d631063a0ca457c5631998a0c6c59c562f8dd2058c29f850aac5b16b4140562b909221f2a0dc17528353ace18b8eb3272d409e2a385849183588c4db40f3a04e03cc4608429084a4762b14c9b7065625f2b13d2b91c7d5896020820ca7db15449f65623ac3e2504191899aac43188c38a489b863e0c8458647b38f66226a5f9c09f013a2fca0cbc0ff032d587e18e8329127d58762278d28ac37078c0ec8940960f14c4583561983d6161ab0bc8b10e1d585623189b490631d7441840f581ea122aaefc26f2bbe0c529a7d34f2541584eb098327065224eab09c94f064a2632b08c73f0e6e1c6aafbc32115e551feaeb947ea2e33e64afb9170ac1f09cc33d528d8cc24a32b06c1130339574eb0695d314ed583623484531505582e18f8c9eac1309bc71d56079612329c1918cf681d703ac08c5605863a2bcab01c5e5072d58062079092a453188c9d2520f8e7e1cdc367871aa413113458f4f8ba412483c1df83a51f15483e7d383a7241d48267cc9209075a48a2affc1eb03be07944f555fdabfa0ed41e08f66abfb464c1db8f70a36746cc8c783b91ed936466c88f9923be0e8490455fb8a66151468355f99f32477c1dc9228abef052485155f58bca0e3aaf9c1f50b21446e146911a995333e45858323195144668ab906905224462af8d0a9081a4222abbcb0d0a6633ca1b3c3672aed2bf618c8325064e2bf2a25ca6b03b22c220cbc3252896520c0cb524ba496118c2268cd8abdf318c1948ae0abdb2af41948bccabd70c941938b3aabd318541fe55e784be5102af2d3b72825578e4fb81051471578613793472bbf070c16955dd8272568416b55db87723c52aecc0190231) (q (ReplayFast.packedGroup 6 0x2b9c17696789da3101c7685795853e1b72bc8d7911de15e4e2e4828504095e4620c8ed0af1f16cc24554678aee519abc6c673050535863a98d60af17116cb344c718cbe036c63840cf848e086a064c0c9035a033abc4c33902521f3aacbd597153a113454155978896565a42dc5830972216c43e55278eae058c29f8e18a96f027ca935499813e52dc4844a8995125262bc3c4ff25f12a26bc58a8b2f1207dc3b58a8913e2095449581db049e287c3ed82f51416291497580632f0d5e2e12a892b08de2a244f881db2f165c9c3ac824f143e513c505578b951215244f8578984aa24ac23692f909fe29cabc3ca7309fe4a82bbad47d0859569e37c95a6acbf137497c56218a561e8aab2c7532c4108ce01e85bd077208caa4cc257151950b62d485b10d392a261278a88a7fb1dac34353b788de4edc9874a89943e2a245478a0b04aa095c4958a8d013a119c3a986230fea291496ec76b2ee92a26544825512552a2612b81ef06b2093c54482f51489384696e8e1095132a345058765143e082404e862f048a1fec44193fd259a2a229feca8d1086156c54552eb8412027431788bb285a0332924c66105fa09a28bcc2f522b71ab4370507189e2161a823c62f0eb25b5c23795649d5314442424ea39e66597a74bc5af0b660a04adf4dc79b8e412c73ad01d083240e272ac0f51c7d38de0ac8e1d83c652626eac41f083a406a6e3cdc70836109c91a4dc7a40a10848f34b419b8e106c5a04dc7a40210848f14d9ba326462c1d291869a9f4ff40ea4bd78832411a5e7c5c10b7a170c9244b41884e48c2560d16122f2127c8384663a5d6108420c9014885f36ac91193bc86930d04098915b06671ab4169427184e20b3a11fd47b0339037e5e78e371582353c043833f06660d0419e8b411caa0ad46cd842f1cea3a8c70e8c65050e55641a38349048208fc3f7880304ce09a406f80dd0cca198c9884b41979e38dc6908dd501b22d0414282ad1d5219845e78e37085e3a8c70e8ee51b352d066908dd5179e38dc19f81bf038e10bc73a819d1b360a340c28ad095832d045608dc71c6d2b065a08e751a42375419f81bf038e0d0c2178ac11b352d065a08bcf1c6e10be2178e74979f36947518e971ce92d0672a833f06820d0c19e8bcf17ae0b845a04e97867e0d046c38dc91b7e3a5c7548e5f1ba92b060ce81851581411e1b488c70836105c823484f83c6079c498426b8c66213a106c5d9056a088c2fc889524ee1ffc106800904d55e160fe80830ee15cb600a972ca27f11bc5ce506788c65c9a830d13f20ce1274830513f896a127c89f578394222ae407f8b5ca747152c0ef93a2a56f5b5c95b9646834305c40f88557034115b629b856caf0301840aa54af8a7252baa3ac09d28e9218e393872508e6130c285887310c55dfe17b92d089e707b40d144c789e613dc09584c6aefb17841c741798aae545a0bac17902e91c46bb78710aef70a9c18a5779966e11b44a5577781fe314abbac2f50d0d5d6e1c0975aaee70bc43ed577182f61bfc18a576f918a20bc1a8576d85da2eb20cbc2e9032d5dae2f09296aed31aac27e92ca9c1f0f7470783e4aecf06ec0ce576592ca119c5dc54b18aa252c49f6438b8c820e2c222576383320462bb0c5cb06dd5d7e23389c4adcf1cdc39a96e682eb05d400d575d8d56134abadc4d509a6072c3a28444aeb307b497b55c182161aacae05445a88a0d3ababd483069d5d5635584d687070e0c3208444aea71da4a855751837a042aa0fc17b283d5d3e37b86fb0b695d36379871cae9702b422255d980225762ba4c5df0d5e16d2ba3c4c90a1e37642d98484ae8b0f44aaf4dbb84a2488a6cecdbb083210847578d9cae871da42c64dbb9d5e3a9420d8dbaa51f0a9494757418ec6542ab9fc00b0129557e016955eae7b1d8c2c6573b806a0dc2b9cc03507320dc2b9bc6392e6b1d9c32d57338d561b62b98c01702315cbe150807aae5b0044038572b80920f72b94c76d25a5523e316854508ae5632262d415291e1312b93c7590b09189638485bf0c495ac605296b0ae4b4f642d49404ae4711bc22d8c4aa85707aca1557218aaa1e8ab8fc6930d2e273ab8ec3410d5a1d3ab8dc75b2d9d5c36029970cae33180c2fe85b4ae2f1aac36d57158eda18e42c981bd08895c4e87b9103075a3cfab88c95300c227fab87ca2f00be25fab86c5ed07255c2e0328063123d5c2635984d8ae0f19cc13e5705955a017c4f646718cea19c43a757038d5e1d3c33a84daae03178c10e46698cd619a43a756ff8b9a1a72b7ec6090cb55bee089811501654ebe18a80f70dfe1be42424e69814a4eba733ce691cce0752b7cc20911755bde0c896f5a5be209c1a556f38d521a9c2da56f183ce0b8ca4c8e50a77f0bb49df56ef8ed60bdc34356ed8c5a116c32853c383ce4f0ab75c6ad09f604e49de84d705ae0bcc95c56e98d565b9e1c092cb03961112b72c1e700be4f0ea8a80cca77f017c90f93bf25654b1e9e192c6a9a30784a6856e3a77e591ab6ec6012db95b8637986ef0e7a13f4433869728a20e1c96d56df8eca0bdcb1c56d78eb25b5a223c3f3088d5b7630392daadb70e04a7256d985b21f6ab6bc1e908de161ab6ac6ab09b15b4e2e188750cc24b92b68c76909fe1632b67c62f013a4eaa940c5c725015b362d785b30916005c1c956cb871e) (ReplayFast.packedGroup 6 0x34a49fc53ed83b24fb20cbc1e3032d4c7e174931eab7b0cacade456f867215ba736c46b1cd958362a7968491370c6444d416b82d6583298bc1dd262d61268979847af223f8ac22c0ad0fc113ce2ac84f2b03b1194c0e584380be0312a2cc76328b1610627692e0b07f13ec2ca547783de51daa11c85328455bf63b396fcb07b027c9e1583b8a964f524ecc1e70eb62762c1cc1e72c8d60d63b48592afbf13fca8b578b83960932b72c1e72f15562618e96c0aaff0bb4b724d6188ce3582a5ac62d08ae5912779c0ff00be0562420c4630a924f5240cc1e100be054a31fc63f04991f760f284ed0b0d18c617a93bc8bb70d84b59931c88730764700854b103252d4441814d30250fb639e87352fbe0c521bec37b1096218421c872f1de5053e32295e880d319841d085db0b86008c1ad803d03f60a2c15a96250fbe1f743ec88410f1e200c445837d2afe01a423c82690c620fb4227809f029e050c0b28570800b1984002868ca79b07ac22b862d2799510e35d86c70e9d345668d8b170a7e34527c4c0291f1148e63a287370db142b601480db1f1356241b64d91987211ac4c148cda15a2334b489238869b1d5ca21834c874736441d19835075e0e747c458378eba4f0a828c22520a13dde1b086f90dfa5c621d1d8351eee0e8c7bd583587560ef41db91c4b06714e42a885451a9160c61918c34b05f40048d2818720f560b60ef81dd03b626cac15d82b064e0c94596582b98ae0ca456c53cd8eb64f32c14c467089a24a2c13d8271ece0eb48c9582787420e7c7b858259dee06724ecc9d92c8d608e26d8500b043078cb718adab03f170c1b64f3584123cd29ebd3d70b0160762a088c8aac31d9cab045978eba165ac04c6a5301138463178e112c8907ce3b581f325a1606eb8b85010dbd58e63af9638b03306ec968510987724422ad2c6232b49605e0e18310b02b1ab416a58138eaa160ac08c1b9062d476e2a192e0a05b1bd48704ec39d8640b48ed84152039603e18e935ab01b0c6c1a8580b83c6591ac03d011300e40bac04c473297d4a2e9458e4cb00f127481c45978b2e586277dc1e51df55f6622b97d8b00b07a49cf40c78f3a031a9b6c32326d9600e188939703721ccc9685617ac2e21f2c00c2dd2b9d47ae24a91eaaf1718b4bc5448f891e422aa93c3292a4d5ffe3ab93c2affb1d6c32957fb83c2119cbfcc05f25d554a6a9482bcafef1254255918c9de3119c77857f58126244abf9c6ad0db906460ee8163032156ce37487570e25205e40b8e00a43b07243a751d58d5a0b42612c16f06212bf66128afca04b487481295b323a95fc6096846f289d40962069024ab67105480a5025884e4092167c26f05a20b3c39e95b2afdf1cf439986dcac6f1d7cb1b57ed83c60bb4b2356258bb6589291cd0b9093e48e2bf5c73d0e355a4626e9690afd30274bf3c1e9019553660f494d90b09522e0f4846f27710d962a581df0eaa137c704948b0b050d861b0836523b15f962808e6b09b55f8e93488810b095f8609584e728715f7e0dc92d0afbb07bc1ac5217881a485abedc2f70fb55f66316943ca82f505c6fb41938126064a3e5c1050d0a1f2abebc3230e295f56049926ca3f7188c32851c9a3f63e041d691c88e4702dc39157d384de0ccabe8c4dd25c14dce35682d126e656fabe7c67509095f36019819eaf97118c31193b8984b0ca45784afd95e22bf461257c985e6535abe3c6f30915146e3a7851b2c4d48b634d86dea3bf477c91684b52145489e855849f244d36d66da8efeaf8b0c7438a53a58a96077c9d256978ebe14043704b638a8e15045d5437f85d20b7c5b1436386c60e1c1bf9754882f105cb4b841f2029577635b95dcaf8719b434e5631a94e27e40828a3a998f1ab43af86e0995332a4b188afb0652331ab18c31b2c615f065cf845917715efe1fd91d8af7b1da49ce4d4389da350abddc1332ea95ee6336848aaf6f1d1439b86e0af6b1a4c34b85b4af67317c232898aa2f31dac8bc57b194de0c84527549fa93e5ec483c84a921055ec625584ad232d32ae1958caaaf5f1d9472c44a5a12a129484757adaf5a42dc25490beaf5b12ac25a9246968310847e645a5968241245a090351682106480c426d8b4a09b2bd5c50f0ac5506ea0d8562af53113c66c57a7805a01c2bd2c0ad014e0ff2b4ac66104d9105e20b969494cb2a245324deb85fa37ac11d57a388b22a12bd0d2b925515e7ea5d8070af3b18e4b01579b83be14cc2c257998ed213eca8552c78bea1d6423484f1258d4e1e233952e841b1984145820c80074e1c00154c78d6e531abcbc50f01e9557601e955caf2b172497e555d84425572bc8c42708423abc89556798c2e14541ff56278ce2122aaa9c5152d6d51e633694578a1e122a9e0d1bd096a464277ad3c101913bc60ed809328ad3b46231958c9d830c6c9f2419382c20c8c0c94e7fac4e4aa2722c5ab0b661a726f0c2e328f12bc6aa98afd11362bc26d6cdad2f224c8406f4dad9bc236b4722873b0e925e526f0cdad1c8a5e4406f833f0682172c337828300260ddc7788ed11d8136b639d87491b5a0abc15586dc9b5b378473f81bf038e36b40ce81852cf23bd473f80870e861cec1a083431de21c6c3848abb15de082456656799bc239fc6d68185037e071c0ce8087039a0cfc0e88341067a0ab473382b513ce))))) (q (q (q (ReplayFast.packedGroup 6 0x12040a382250be233040a48085004201ac3c392771c060ad410380390b72392c218c2a7086117de2b9857707325cec2808e24807305240a38225010a008401c933e890304fc2f88cc101f6051c0fd803929f61f4c0e981c11ac635ac6ba82232b325cec1af874b1ae203546b983991afe16e4326860f312e17dc153889529c2357a07dc147007253ec2b98577005216f42408d631aea03ec111849f0a020e644484481805200e404283b9044a4ccc44c878f107201ac45f8149093e399207dc0290fa6358c6ba8d771c421ecc07d413f89026264367813e890312046c287390e8e1b642e980111b051206c4c87410e7238a438d81c1080a168c2b98480827f07040e4819d027d36664d4961f138504fe20285a30e821ce42b98575027d3616c4c84050b461d0439c8573038207242ba819d0d9a04fa6c1c5750af25efa2e8c4050ba12246a52836c8fa722446c287d329f6565472747d39b06224414293210fa638e26c1cd85050a1d040e485750af20c5c6c185c926420814008801305022a642d98dc11d5610042078ecc9b071d040e483171b0a0a146e59321198200946f48db71ba662646cc8eed1c5a360c755935d06be036c0fe8083010a4f2c45f4de99ba60a1405093211d56109c7824dcb8e82072418b8d851b82366614285cd2f6936166e998990aee15d46e594c11b0a330414c8d990aea15dc6e998991b9653046c28cc105320a149908e77084e3a126e5c8911c6a0a646e54d85850a17246e98205001e62849e39899264262946c282991cfa359c73b8d991cf2511c1af80db0942170c01f836d10665e1470d4d85850a374cc4c93211bae36142138de89ba73a241428dd31ce6394c14c8dcf273233026f6d8ab0409374e74488911c6219bc1428747039e374c088820705aa09f43a081c9062d374e74485750aee224471894c11cca374c6e781c903a6073c0e086cb1cce125414287411ca64f1c7648a6506320c5c52a4dd39d122244718874103920c5ca7c48919d122244147828d1bda374c9868dce9bdb37b4c5495c29ba71b3466048919ba6101444885a2b1535e547394dd39d12394c6e9979519813a26744930d31520a241438dd2b1530a14c5485c9040a004c744874103920c5c54c930d1c6a0a4c6e558ad92420b6c4924e89850a62a47448297052a4e646e958ab801e086a744d8a9050a4e646f682931d1162a66608297052662a40888e88b153330414982971d1233041448293050a081c16c8e3508631d1c0e782d50e8207243378430a0af0a4482b58a781862462c52d8a50052008c6ac58a59bae00846b558a38b860ad400258a18aee15e4c4fc5e1072d6276c4e82eb05ce2982c4eca0705d22dfac49c1d3039e07040e49892822f00ac08b589b8bc6182ac4cd7952b85511e6b383a11cf1389671285770af23a6c74683c1288e35aa001c0290005625e2b9857926055b4e14896d2a97f52fc58d589589ce13c468958939cce35dc0a48de29df71b347648dcf02a23562764c14b029a358a75ec12b1df5021601e803f01091016c498405083a104475e44059d92101476d5893ab32624c75384291b3d624e21184251b79031e0f080c6b123151c464588f8d0a1544389588d8aaa4f22b02c7450e6e190431e98870db9388e3aa8e22a97f581457f539ba73627a418e89ea87db1a94a5f42f185e20fb4aef82d30e666062c45c76b30320ccac44c7570aa6024c0cb58878d361a542da5885a44636aac41c6610b7e1c24308868f115e1fa43ff8deab1030a5c0a48c708d5f1abc09984d4b0ff18bcbe5587d88ca61bac3dc7530c464e1ac3cc6ab0db9423e85a924d211d61de3ac8652b0eb02749d058738c46598a99ec53f2679064e0ed855303255fd62a497f4b0e310549e8586f8a8e4f52c36c5c50d3936260288d88b0d7181c30085b4a7cf1d649f3586981264b3aad5c17b0dfe56aac33c17b0dfe54742448314b0cb151c83354a1a942067ac31d47b033d618605a801ab0bf06cc0ad585d8a924b82c2dc1b906b1616633693c5268d4cf60b193a726724cf29d0c46f03d24e82979c45b25e51abe2698dab0d5e09fac2bcfa923ee0ecc91558558de61c6ac29c7530c465332c28c7450e6e1b6a063c09f025601841be80c6a853040c17484e3025650a41a557cb8a8e5f2ac27c2a72f6b54d454c56c98bca5b221b0c3612f695d3e1b0974eae930d84ba4417586c205d211fc361047d51ee1b0947aad730d84b5c56dd86c25b72b70c3612dc15ace1b096b2ade70d84b7956fb86c25beaa12c36128495c7e1b0971e8bff0d842ff571986c25c624e7c361139d36ce1b08db2aa330d84a8c550186c25402321c3610c8552861b094a0a6cf0d849b3530586c24c1296dc36125b549961b09264a4cf0d84933401b86c2006a2dac3610b69613619094c49ddf13b4777584b8aae22f286cc415084e4362bfec7610cb55f4e31c96fcad17078cb45521d838e48729c7c4ed271d56263ab9588af8b1d5cbe2577f8c5e5ff257ec34515f941c60f29070a4930a3c92452c783ca4b1a95bc1eb256d5c6e0f3971aadd313f4b7456a185e65f4ab0cc75d2c313aa633a8ea8ad0b1dacbbf484f83d6213a138c13104e1570627d95c09d271d74b504d9d9b3a3a4a6d3cd9d1b4d3b666ce8ed881670d84059553389de54ca9c7c1d9271d3e4e1b48f92a7f3) (ReplayFast.packedGroup 6 0x1ab41799638a2e71d7c3a5516992360b8c4aa516785c62db28b1c5790439453e8069019075a3c3a165c2cb0a091abe0d386aea21312c424b50b3892e12d491d50af8df216d2359d4670d6616d266fc97d123e0b8c4bc44138826299466f84e719c5104e20984ed09c633a284fc52d0a8633ca7e1c1e512493c561b098509e0f3f0c783814d1e2940f624f84b520794256338908b81de4d127e0cfbb1f8e12747e050579f863c2a820d601213d3ef67dd8fc5081a3ef27d8cfb1096212cc8b44fb1a2c612d48c14f8f895e41ca7bbc4b5096647ca7b8c4ab095a129c8ff46b58d6a1ac42da4f4188c63d027a3c6170a093d0623289c89e0b49f436f4f01ad3e41c277dd7ad23ed1af635e86c90a093bb625a84b323f904ee00c813a9dd31b0c36a85049dc7459c1d991769d374b6c7464e999d36054474c4d9b9b365a348d3839f23313b6e972810e9da73ec47748f85073e3e3a766d7131d9a44247a04ecd873e0e847a34ec99d923dc47668f6a9d933b248ce83a7234d3b267648ecd874a0efc7b44e7db04e39f48c34ec9875a4662758d0412bb64052106c5bb04193aae746873d2c713a9e37a8e8c9d373c940a68f6c9d33052483e4e959eb658ec8a74e8d8d323a2e3af871a9d130874a3d926503a93a1639e87330db51c7639f86cb0e393a0609d81d49cfb46741dc8f689cf31e141f04e778026393a6a9c03d0bb2354a260c0e9003512fe43f887b10ca21c425f84c10e5606bc2854e738b965f0a733ce671ce6247c08289189ce70404081893a9ccf24ac4c180ff128d39960e281cb01ed395e54c827d02626052200d74f08012f8e93384da966359c42ba4ac781da04ea386c70d0e1648d2559c7490e761b72445c60d1115299e53384e909ca27dc54f832914d5299e5598a6706522a54c4a8d4494cf299c5c28be319d64b1c6744ab3956627cc5978ac7258e2cc2729c4e509ce281a727c60f04fd114e22984511a95392e2298b1e8a4314842004e398cae5732200c6170801147e28f921c9c6b45cc8a6870d22ed38c6ba785269c5b1bcc0be4e29867e3ddc2824e258a9614c458a417782ee38860b9801a9c3f3db41d0919a9c3704c407b4de988d258626f1c4f11baf11ac2cb4dd3aa3203526e7d3f701e9372e02f81e105da509cc1c4075ae9601d26e0c4ed02060ba43ae83252ba136f60d7938e85e309bc1784db7a99a4fc49d34daf8ec615542c84da9816609326cfc04f009607526c6c1c525d245bc31e84449b13115c4984d858b7649c26c1c0d303a935fe9de84889aef170c9c64d7585223ac26b9c4b510ea4c6cc0f449980320472088c3430682044404344979ae6125c85984af2115125e24b8499212935ce85790ba9ae31ab4a494d6b8dd60c8c9d14d6783ba0ba40d54d63813e18b49d54d5f83de4e126acc6ab09fa1b8201cc0391b11353e01c949c99ff00e4b644cc1807252822edc0390bb5321e01c944298b700e4b83451b8072146a5f5c0392c4d29d601c8d4e94af00e4a4a4a3580724a7a448c0392f191f4e01c9496869300e41a447b3807259023c7c0392e051e1e01c8c868ce300e43384669807219a23a7c0392d951d2e01c971c8e8f00e494c47418072363239cc03926391b8e01c86e28ce700e4745460f807219ca2fbc03929d903be01c80ee8ba300e4a3045a380724cc22bcc039269515de01c93008aeb00e49824121807204822b9c039255d15a601c92888a0b00e43a741d58072075225ec1dd06365d5c9b7443183ba0c94b7a9316882729ac26f8a66855315a41548ba709ce2e8a154c4ed2ce5073eb7986dc83831da427d9732807300e40e0841b083236f20e0c0391db6109c6d4404189da316a01cc1c10072551c39c80410e8e1b641ba80388393096467f41c19d2a367c2108ea6828f16c42d6860a822332041048bea808317446cf85d1008204446eb84130ba23a6ca7d8e990af200e47658e8d097a39dc3668e570e72070436692d10e8215dc0e481cf0862051c53382a90d320c5454a831d14ad10c62b9857709da5db467441cf8e72070496887d3039e15dc3a38c4f19be2a1c15482e305a6322a088c5d100823a6ca7d8e99007215dc2bc850502223b2c74684bd0d9a395c0a68a86822300e439c874701421b82020c5d102221b2c2098025008104460418e1e808353ec2e88e9901b600e4ac78e8d0d96044402086cf1cae36dc11181fb040e0d7c3be87df2c4a0ad42188e3889032994547831d14a91016ac581d389be13b453a413f9a1234142738a72810b170c82b40398e7210142d180390e823c0201cc13f0e82074c0e785730aee07040e494fb007236dc0428e6509020abcbbd86cb1b9e394c7338ec9092a29945438a8b14aa1a6418e92ec8903021401c8db7027e074c0e781c1039212047338147261a3bea240c0390d9636da042c0391b6e1b2c240808529f604fc7718575261a624a2bac7d30aee15d45198a3708e628d2240c085027e0abc01c8db70d96624c6f18d771d0207040e981c9033a36bc06a8ed3030a629a042c4050b4615cc2ba808502a2051c34c855c828f1f4c2b98577146603ee51c84df1469021698694fb1aea15dc2b980391b6e1f4c3a081c91df6356424a8a3314ca2a1c545977b0d324bb452a831d1acd00e609f85f1198203ec20285a300724e5472b4039827e17c466080fb0bee)) (q (ReplayFast.packedGroup 6 0x5994ae98a8508a22a72c53c0ff02b15d964e7974aae67314c9708c2aae47185430b8ee8890f143c2434c4d989a119c2268980989b262c2278c4ca6075d94232846312cd426698197231302115c4c4439ba3da42441cd9098ac57317c2258c4ca71b5cccc4e962b184d34166868ccb1a0a30e453983272719629638b9884b1431d2c8b158998d2e15d26c4c9331b1224a2020c4e3008159fe03c802d26c24c84b3f58978f7220629f4c2e705d629923c7d3e90f1d349e2258d26b12b117c2248b9ea34b1cb4a2450a5a34a40cc0c290a4a3370bb41708a4c8a4f05d4293808d233521e643c8504b12757a41fe83fb0df61af2c47d5e92cf214122acc5590349459e8b38c7ab11b1ab4a80572b8b5e16ac305567fae5601c2639ccd3199e31cc53087532875350e6a1967f1539350e2718d428bdf59c42f78e9ab11733442cb8d18a6e3276c9b88e4ab10b1cf439986d8b1071364269813328f1620618e8b78a5e3280c18e8a129b7336e4b798c7505ca2992725d2f1162e392c59b4c9f8652327ac2bc4572d49614e9cd8a6eb0632bd4596831d16055f065948b2509ce27c2979c1bf033932ce237845b196544fe590894d08b22cda4aec95d2f822574979913eb04f273c22257c78e0215e29a8c01326a138a63b38e289d7b139c75e534b89424d2abe1c28f31055efe195988e818f115406350ad893e42b2777c1e51ddd38462268e10af6b1bbcbe356c98a925b227bbc4ad1eed35ce0148d72adc314ecc2956d3adba5b82adcc4b52da51be601895b884ef1be413b52bd83be4af2bd0c76331195dae17a988aa7a3116c9e854938cee524ab7bc3d32ed515e61038578ab6317ac28254b185da5bda1b1c3632da94ebe0ec94b08f970cac3e54c71894231c2951c1e32b6147e60b993ae9da3152476846b78d6e4a8a8f9c443244542ee33191f72086106c915508d82e60c5a7b8c4a3217512968468f71094942368f991f909664232837d06f20d612548af50bb895242ea837c491095641bab8ec3a5076242127ffcfff28c15c4eb89971d064e0ca456f578daef629ac61882eb1711074e27581d2aef75dec17482e7141d5dee51c82ed16b558ae1768a2eac2f33dc2a68ce2a3e349941695109ac2e15242a3844b164510ae215962b0b09126e24d910923e15db61fc83fb0b5e5d5e00a821aae6762745aa571d98620cac5845713967233dc1928c60ae13339c1958b02ae0f19e49e292b8a2b30eac8ac57038ce2135ab0fc2e3191d568e07881d49df30bb49cd961e84ef09dc9cb4db9ab46282a6d8cdb1084610946dc4db19df2109c6d856f385da0b84522483188ba20c273bce7704095b2e5568b9906522dfab56c7670db55a8eb5196ac98f731ec537561f85da587c52f5167a2ce284a53fd6cb14fe30c418f8ca694ff29fc1928c22ad972c2453f8af8ad475a8c194831b16f95ab655d96ad15555b262a785531a7d5a7e13a8310a88b0c9c3ab9444ad1b34fc65c831d19c55a2e39098550abd59ce5ad8bbb06562ada088c111172932ae4fb84e9165d305ec188c169137226c655542ba8565906a5f83292c770c6c658536b89e213ac5324bdf96fe2f7c1048c72a4775acc8704f95884e103c7ca50b3a47642cc9b58496ac4f2b54613832918852fae0778beaac3f0c6c98d56178b2e151c2a48b0cac071d54b0b8584ac03151c2a08ce68d671acc282408b81160feaafdcd9f0435576e1768596aba3044c08a801aab9b0c3c3c355c3ac6a6052accd1a92002109c8c55595896a12848c6558f883210847fe558b8c6a18dcc439850aa07081c10c8579810e15e2a7dc7670cae1b0471454f9b10a531aa14c1e3285153b6ba78738a9c3464c7b382252199431e86382251eb9100610d8015080153360fa80d4a94b068c0d2802b28f55286a818ab0a93b070c0469264a92f51ec53a549589122332a49c30f01e20a0aa39c31702e6393c9cb54678dfe51caa30c34124ca006c0ea80f105ad511e5038b9916ca2d545ca8b910252567263dcb8d05ca31eaa13d42714924e3464a544394e6332c63f942782525a2aa0dca0f17120b8c5b453fb9762284c2738bbaa7e3288c1048a48a79715a408c4e818b463a029d5c2091cd14e8e2a2854315754e562a4854115611e3e3c797090b694e36095968aa6bb0cfc0ea4e259c4a0efc1dc91e49e4b3dd47b38f251d763d2a93fc3610e35389691883b324fd345668a8e252bf62c6a814c73b0e9a196a59ac52d16693ae639a8eb8880f101c8144d53844a354a9a5c02131014cfe1fe91d8a3130d042da86b50c1e56fa767d1891d9d2e4e5ca8a0709ce2e4a042c0852385462620a9188810b46548408085224946fe86a8f73044a46fa998c55f30aa159a98ed1551fd6109c8a4531ba73627ea82bc1cb0fc13c1e7839056a62f479c9fd90889ca7283c7298a0ca60b1ad416b53018dba5fbc3a286192de54ba67188a9aa5cb1bf437c986aa55f2de43758bbaa1773dc485d529f8e8a1cdc36e4ee39dc63d92857c5e12e1115ce19f85050ae642ba94cc749039a1362944d85725123e141d78f9ca5130edc1de91e4960f152c583527d92aa0b7c48d413b802a04ea938c671268947fea53963115194676bd092a49ae31dac6b8514f9b3e085a810c73306293c468a78f11077240828ccd19907c1466ea0d801aa3330f9c27e9602a307) (q (ReplayFast.packedGroup 6 0x4e9a0d6c1ad2f950dfe1bf9040945329046058a2d05c228a2605c2ed05ca302a5efc9cf30892f5e6cf9400966b500400b8e9694871b1435c8b348a4311a4ac6445188a2148416e82eb14851356952878509a613542f5929a96cb0edc1ce8f5e966b15d4334986c94cf18bca1e47e78bc2182a290ca0705be2d92228cc0d145e0b945aa43a581da0a02118d51d034e5dc20e8c46708c6262208bd3770349044605082d9022e0d0c3a48341038e06fc39d81d10e9a0cfc3a181cd010e348417c819d1d1a0a1414f8203022236b4c5e92a1074a0964b5796d5088a08c42288e7b14ce2cd2118d8bd2a8e037c0df81c7033a0e641188e871ba23aec719423186861d241d28259317a1cec0df92a1289617c419f80572c0e53cc11843a580f2558412d4231ac0e32a4b518e9304621f9c3f2888310566312088c11706820be43a18e8d037e34840e3819d01420b64ba286d7022213fcb9d80df17ae037c043833f06820d0c59a8ddd1aaa12d46ae411183a21d345ef844504b2137419f834100ae308cb9d91d907d20e9473d8d9b022231ca1d2c5210749308e1eb80df0ace36c25efc3432052096a5ebcd97083639ea59ad64117bd14868849606871346d4210900282eb2ca4671831b1971045e1c480d301a209640ba91c70b4201242d181170b921b4c3609547028e59b428298270a42476208bc1750b420e2406985a3022e5cecb5f4117805a0e240ba85a10092045c050923900ea034c2d1973b011647620baceaf02e9149ec198543166905d61c4806d01a6045c085825101a2028401681750d5a0bcc9b0972510ce518400c94a30a4d2cc6611831d18c1149e11f98d282eb0e2403680d3022e042c06880a1005a0be414f82ab047e2cc41e99885211e4e5c5eb817503aa149c2b3852509a25932598c02d0712034c03682f9055608fc101829f022e042c06883dd0d821804598887917ae05d4ba785270c2a159cc358525090659325ebc23f0216639243cd2e5272d17be20d9194874b32a4b0383a530ae4b84a0981b329925a921d2c0572c0e615c74992e110f1045e1ba86c30daa1b5cba284dd0712094406980d1014200b416c80570bde0be4b83972517ae471cb4e85a124ca3ffc2d1962d2a564fdc2fb920f2982045c6828d9b073760acb848c2a822f5a7408b83a50736366c8d8868514f6334ca148d12873730ec6aa8299212e5c741cd4c3bb1ce334c1958afe874b5a7408b825900ae30ec6aa98db07360ec41d298df21092f5e2f7838904a25c9406880d30daa0284016806d297662fc00c811d047e5a2c5eb45ef8712034c2f785a10b464764b9188a92b9917be1c4825105e654c436197450dae080c2f782ab29762f5eb5588c690f350e4c29438980f202841c483d72a8e2f5c762825a871300b403880491bce01e4b96967f07120f7410186d30d82182412d94e510f247626f3c0790daa046c016807100925cb49c4825b29ca383a088c4dd0682015c27d944326e204426aecd5d1bcd47aeaa391d8a11f1a64c428e8c9ee30c9c69f448fa49a3dc4253848e9ee349348f5908e9c273dc42524ddd9c2660c46ee8ce6b1d32e645bf831d16e1639e193832516355d9ebb38394b1cb158446358e399f214c467858e199a6333c2988cccb1bf2a04b1885f513fe2d7cae28aa4987730ec68258dd89e228cac69c567118d622e6848d0b1996634c67d54278c46586a639c25931ba622c639963d284d6376b1f942725c2118c2a38d1ca84f509c53b56bf918e145c8ec55cda936231aa95c6d52b9a3ba299ecca7064233da61ed52b2d7e310a61dcc3d1886309c61d8ad508e64cf2b83c6ad027238fc0ea97070a3e5a1c16b58dba12e12d498b5857ac0e615c6545389b1b24762707ce0f23b137563aa95ac97af4d449c448c7918e2f5c6ea561d88ce5872709ce1330615ea6bd48465089626aabd4d7a91365405e4ee831d134537566ea91fd0842405ac6cc65b25a657a2bafc44d2ebd126e2c4849b0ac9383e1fe85ab2e46185470758d7816618fa9c4c02f07ae01c40599239008e09324e5d3891396277422d8d2a9397115c23789ca9a8b35142718a9eb1ab00ac0cd81991a9d634e22b88c8b1a31aacb38875f2da61412b26c0ef2c9a3a02c67c44d1a45633627e8daa965f2cbc27189f6b19713f4b6a4c4b88c611346255857a5c2615ac64d67923b1631ebce865aa9eb0794a7a9066b18b0d4cc2b8584a5db34fc9768d34b1871d643a98d3eaecf1c0467f567583865d9a927c45d2ce9349e220974b0c7a22a2228c451249e349c9fc57a39b1211bcbd158c185b260546dc54618d5a5182c5fc6c328c20be2b16c6ad05ae0bccb1693d8b17b1d2439d86d8850753ac14158bb8502571c3c355a38aca1e8a9c4c9df1a96116469650b380524e22076c0ed2b45134626884cd07b9126eba78504892f42cc24b84b30935456e3b4915ab1730be43b4940f8d5a1b62843c4e717ed410650082db14090dfe175837e9f7b3ef48208415084e421a6a1cd43281d62de7a383f8b16b2d4c2cb8b5a97d730fc2cb8c268a3f147c5f5535d81e203b49ae827cb1673d1c1ff4a4185d60b9c16e8a408c2b185430b8576b1631d7c36d58af985628cc1768b56b15729cc61c80ff162162a62b384890a495996016936127b2173436f55d3ab8e19a27a3c6151e8d21e6af4887888a3) (ReplayFast.packedGroup 6 0x182a1d7c3bd075e0eec7c154938682091c1648199833606640ea5475a98e4724952449980221262a33c9ad128e0c6c4d0546183da510eb5c80d4a4cf02349335413863a0d3298bc3bf07724c5a1d2c67729d50c3e0ea830f07494f865958b03128e5b9458e4f5f89923d7a9e2cad90a7a31429e0c6f32f9d4e7e595846d128d4e6e4e184671a394e26be3821aa6fb2eac558832b16ad4dde27f84fb07214dc66cf825aa6bb36a412d533d8ce24d2298dc54f0a9a2aea98cd63b19a5366678496a300ca017c6cc4cbdad86339c18c8cbca5e3151c62b4b319662331699e832706323312456c8ad2c8d4a6ea508ba694e729cc5c8805f1375483e671920f063251c465c4f719ee2338a938ca2b147a0c745164b31966230c2926cbbb31022e2233ad3f701ea4e5c1888675278941fe9e0907e96732da45078bb9171204a4c10452382e2148a599cb390a6e2cca8c4d579231148560948dcaa41f338c1928b2898b71bd462d51f388c6165a71bc05f1c6d47268e480f4a3db53ccb648adea39f513cb6b51c9a7ee4ae28c4c219229e524c2bc5169867651d28b3c9690646255a8b0c6cf25f1358604980c8982b18b46b048ad915a193a5e6d3b302212c7e5e6898d18c631849488c148e9344fc4a5845b163d1ace39e87450e921aca85ed35d04fd42c6a7287851b3d373e6e78d86a12311bc26f84ed125907460e897b287df5d7c1f74e2d843215e437a8207010e086410b914f0af2005400b8e2c88534c647c284291e1d40f65a88aa506362d4a80ec31d2c793f0685e91ed216212748484f919f2248548e783ad24053cf611182271e7914a6ba7852884eb3f0481e9683203905ee0bd977104ea519a893c551156d416e89382970516416a893d0830512449a888d2db0e35443687d910d2221366e2a292e08ba317446cd4fd581d21e1a76bc6ab26f9126e1728ae686df16ec9a541bf9fda126c1b7876d037e13ec76b84ff0eda095c8f9938c9e3362b466f4ed78732181496990290e9e3532758c66f23a929d67698f110852109c8e448919d62224478c83b51e1d22461db83c12031126e7f6836f037e182412b849b0682037c6dc836b20a5126e3b688c70b1617f436586bf0cae3b5c3018fd504a638a427d87392e9e126c0b58201112260548c494250386072c7a3808c912347644488f47316e62cc15888a9002a02c453a4ed786fe0d048ea981502623b5a842c41b244a127c8545081883240bc24f8fbe9ec741ec20c908096cb2d947b1916722c103b600b80b901d937465b48b5b05be283a1b7c36f1ba21d9c8b4981503764b4409a81c3277a0d047f698c7210a35349c64dd19fda45a412b837e8d531aa46e84f15ae6a18d431b8f14a3eb2e241938bbaa3e7562c32d519b80c207a49cf9070a3232e342cb8bbaa31f4f848c2870b23011c463ab871098cb463c17682e518c9463e52782e1147d45b64b48959063a255a8b4c36f1dbb562cb9a4ed78ece38a43c34e7ba2d225626c0c4c92be935960308a0486df18241b7916d04ae0dbc36586090c0617f47ea918f01be3fb48298c7b1aca0ecc76b8edd0e1239ea6b2cd651b021c246be518f8cae0dbc35f85fd0c061b2c7ea87670a0a5d3c2ae88c6a2db4ef42804f81884e3e028b3c3a122d941aeb099629128130ee61d96269f63256449b832912d13e3e7d8906b1f1e41da8b2c5472c05022604483fea2b3118422e8964a213072ca4e50c7a1c26154b5b5097a66e4fdc0454ffda00a3ff48ca842923214166147829920b1421632d83e100725e7282bcb8325c22e9a820c1db12613ffe0f481df12313a1e1299222837f06fc7434fd5a5b64382718d2f11409198e8ea837e837f3ffc0df8fd50bfa18241b7825304ae488c99d83a30d5a56fc9c682a72a3506fe7ea85fd0c120dbc3b682570cae4a842c6939d037606f40df981520a60e8c9448db91c620e54bbe800f002a005c3f08663023249c4b3c81212d2138c63b692a1037e17f430186ab29da38c27ffc6091b8538c63b692a1037e06f40dd86570c06182435595c11c623ffc7a387e12d993ffe85785b52e925c0a7afc6710909387e7b584191ecd2d965b291591eb9101670f918e86df1824301836f2176094c12b86090c060dbc2fe86570cb210149118fd51ebe0d0435691891b2a0b547a390569fab1824301836f1fd93d7e8298db909d613bca0d96a714d510161d1813f2daa0734718413f880a04fa718c5fd0c06195c32c8e311ebd3f266558b169c635b540e685b30bfa196435596d528a23f247a381c31c613f26355975d28a2144439c437f94520dfcaa24fa7884245527afc5b52e9219c42694f09a7364c6c537831b14bd3c1e7b0814b20d93b160498f0698f731ec8cd91669b2b5c346ca4e9796ce2e0c16d8b569d0f5edcb9a4e538a0a191e3a086469c6717841d1451f8a3e0752707c445016a50026f3c7410b6936569de838f1b2a17a416a4d9f8c8a367a6eec95b08ca2e526e8c6ab072936c6afc8db11f4e0ec47bf4db1877e0ecc8fa4d9f816e09326cdd45b0b6930366068f09044e08847ea4d5da18e45925c9cb931ca613c42748bac9aab003cb984d058d6a0b42639d5bf2675308e0e98a88981b3fe478582251f911a46746873d2c6d1a2e91183de89c31384545459b8d22166c3454c0ba3e64d0a520c5312a1e4e8443d81b110e2)))) (q (q (ReplayFast.packedGroup 6 0x310c3118c409d873b0c76382991f79582e7618fbd096a588a837cd25089634f2560d06f1581486637a87630e353e4e61d934715e5306667f839495e73064b05832515e53df62498f7c9b573e4c6d550cfa34e433c1128f6a98eb0ad45b045fb8bf60b9c16e8c74a1e7105490c4e559caa4aa25bbcb7715613eb6029801a8b973e74113923086e7172c1b94f3d9e7a3eb411090f28597092416546b38d66136a3cbc7970211470614891c0a413482459b52039632118c58b4bcf979e58ac90185bf240158ae2dc85bb24093cc67da82991e6146e68dc9092ac17582c57f55f5a52a59028dcc299240909960118264a1a70964b15408b8a2e022a7b7d1b91ede08948694ecfa60e09346cf95f49d8f3b3c763477b8b861deab15d2f71a01312e625962aac9b2c642a98d1ca49f493cb4c564184ee16d27e1c84f1f855876427961d03c226cab1dcbb90c462eeab16c9670c4625a2820c1d9208158a65a993d516b54e4ec6a93928d17501c34545ff8bfe1812b13d197223a0a4483c562385226122b0ec84f1f8629aab0bc7550b0d563e4d889b30a6226daabbc1b301892c1e58395768bdf563c2f7516983c245a2893d127200d17be2f79008ac2b40dc854818523513de68828083203536ae7c28f79082a3c3a357cdab0d5d584e61588c918a5427e298909f19c156c6b009616a3a7151c8fa4fc383d23f0a727d1d31c9d413e82782912181413614782992099449e78682251f9542e63aa926ea0a33cac8288fc0952f2a5c4f54cc3a172449c5dd4cb39966330aabcc69530d50b0609482c0a88f511c65e5515842a54028fac52f19e544de8fa8b5a9a9355e46184cbf997e138c52d45279a92149a861c1e72a2a0312710c3111c76388210cc2190bce1c04ad84f51a1863d441129136ac0f0c7452d52f1a5e227442278d22a5e3112c23289c4885707a42154c61a5e2314c2a68c60a5e3150497855f9b13e0f7aafbcf0900be2302ae9c76909fe1b82ae6d6a72cf939961268e651b5154de27f951aa9930f8491181bea9632d445af831d16a53296582831f1949511e59884ed14bd50ae53e8a8d08b624aa69dc52f0a8e34ea712c5c91c49384e1118d849a5313747094d019a5234026a4c5491a91039e0739762891f137424744f382e213caa05c2f33119031e27480c69daf1da476b527f8eb25fc2933c3452855114622894469caf19bc72b513f83b6502a780c1dd296139dea9b8e76966713c4780471d8e6e1c72002c5c300090d8e27e83628bab1d7c93f45278baa149c59948898c5218ac44446b584e61ad416a86432f152bee1c294e295f324fc57d846f15f11d260e181cb24cd062e89f874908de53220c4d069031606247dc54c9a27e53243a454039e56089c7e050a58682500a60fcc1f214941a68349151030e3faa1d2c0e924c20e9413d55c9a2120b4a7ffc4652c293ca60a681511e5109f60f28ffe81e309fc13e80f1266d57063b185552e993e960138fa4ab1716c435895be822f07bc08b46b38e6a1acaabcc1e912f901a61108068a2331524bea505ba0b64462ab0c27f211a09f2aa2c0b304b51d1e0188746a747024c4e94d498aa635224d3c4ff2f7923064609623134e0c6c4a75253a5de4d0c12651b78eb60d4cabf88290366625a0b6c62d0c5e2872046c16d01193f26a7595c89f074e8c7c18c40995713fcba887e0962732ac7e48b1309ce27b205ac443244602d26bdcd7b24a5307e8db982e94b3307c52c8c2caa63004c72ece470b623972a5fc4b3297d147e26684cb0a3d538ea768444a7474e8c4c5846b18bd4e8e23684691311474e19f827aa14f1f4c0ce4fb3837a4a827a7c76327910e7e1cf8f4e95e3538c57883b107663eca809d089214e0ee47944409a3a610248095233aebe274c2278d249a9314f46a440b9809a02e28dbc18903163efa7d0cfab093a3e828d5c00f26c1450eb7d921ca23f1cb49dc4cb588de116465a50b9a7464a6a83ed07d236e42e41469142a1d743ac91982251f3d41ee0f7823e9e833d0483d91ab0522447a929d25308ce118c4df512181262a8a83ed07d05320a44890507da0c60a3c83e5497822a525a9fcc4851199341e0088204962b2c54683853d16212c5629a854f162944ee27f98b8846b0bf411a50ab83323552680d3f908c6340210fc2c3043d306660c8c2706362b5282fcbc506322f62554c319155110fe6158ca3063e2c0a05ac441087e02d48bd4f419e82417c14c913a9e830a3414790aa938f3d044e355258736226c33a8496a97f12bc83c5083a10612c48cb47818f02380a90ec1c5037a06726d8c499023a499407482d6876b4fdc71d83fe875f36c41d7921d076a0f047bd521d875e478c1db8f9a861f0b14163830f243a075298cd525263257dc58d531986560c7c6584c9fa97e4c6464f82fb064652faa11ccd11a3a0ca458c4c1786f2242257ed42311552bc67c383bf2405297ebd88319064e297a44dcc1715e22bf444d552b9a3a346c22b8d02995732ac27884e513e5305e57e8c1715e154764ad8b9708de2e526c4c46b08d2259a4e4cd891506116c54e49c7ac3a271c22689c8887710ec1f054ed81626182579c31915e5538e91991e707723e7a8b3d167126d532622b8944a9430cf412795d2968b18bc3168b44a93b0784bfc4f8392fe11bc61f4e33b03e170ca7143bb9c66) (q (ReplayFast.packedGroup 6 0x1b4bcf82d901a201d41eb811906fe1ab41a4801b118e36042b39539316115a6139958a823301d427e83d707a201bc036979f023208fc16c8eab31a5046616c807501a603443a881190ad24c346f94751a61a044c00d80d3294a14ac0bf80f905b201d4755828509ba09440688e8530a237cc9bd84452a32525c091874b0ea21be4ac593491c9e17ba09ec13d0b6d17be2f795989c9f015c727813d26fe5a3424081e5233e15fa9bfcdc7300e44349bf849d084e48929bfd12b23ca487e3848ef49c9f0964718921f24991cd62e4989a8437001c01b8239047a086a163c735058e393a99fc76b05ea5fca96bc6992d3a3aaa79ac06503c61d6c2fa92d71e694bce3af968a8cab04ac0ec8539238a040432a528ba9664ef28e5c9bb08ca34226bbc4b51aed466625a83991aed451e6aa9400a2370edcaae50ed8d5a62c208fc2f30665035e06b811ea14f46aca0047e78b921f9a08dc0750235354e0618d52a0f7052c25583b700053fa67f49146a0ef357c0884fe9af223fa26c1c0d11b05416682c832b06522d4a82ccaa5064e2aaa7d9d2b9298d3bd6aac82fd06631fbc40f83309ba70b346e94e979dea60e26e9ceaf1fd9365682c911b20ed360624c90ec859b0b346e997dd06fd0b3602a875f0d5a1b6c1668cc78e2e4c340d242cd80aa1d7c35686db0d261a5c9668cc70682374c757855b0a0a190c4e7902b1b025a5c6ca9471059a0ccc54c801722f50b3616695c9006259d26cac341302a070c0dd81cb026a429c8cc4d8189fa39546c08d94998f01546634dd380aa3aaa5f1cb6f0b2e2de2427d67509ad08fe0f6806f00da08fa348c3a300aa219a2fdc0cb2fce58722acc84f06a50e8e39a97ea80ab172402a40f78bf63a5a02ac05500ea4f1c9a7807880ab03dc02a85e11d3503de5f19361001e004400983a301ee178496d8e8a87470e8c0e3c1c725e50e8e36697dd0d261ae40d287170e3259d42ac8eaf0a0a62cc3219401302a558494540f78ebe5facb3a85591d5e3ecc2ad80f72d3a051c8e540f78ebe1b74aa198b323b101565f1820100aa0a7c2ac805501ea59d42ad8e8d269e1a4439e982280ab01542f18e9a80ab06942959675243a15647578fb30ab6015483d947b1ba61a64b0882b10dae1b0474696d5269e1bbc9e0933f01ee538c1d1988a9ba70b6434c82b097c73ecc2ad930d00624e64bca81132fba1c840cd961126fe626c30581470bc25a3c348850117c6471c6e9935ca6ff4e649a7d6dd1d19379e38c87170cd2379a7d9c6091f6503160f380c4a67f51449fc4fb3a476370c3668761259a3ecc31c902b23b13ece12c97fd0c125acc2fe80791d1606fc35c8fb2a517198c7f7523f8b8e626a6cacd951c7d3d667ab8f4b0e123d6285ed71931090c3e18790bc807716b42d4803a9bf700b4a2e486f90de37ea6f4c4f11bd147160b193ba9f67081c04398989f4b096403c4e6187d61e7442593d09c470fac9e841418eaa388c0a08e609f1b22040d993ce9db7198406c8eda836b04a416f8eee828306cc0d781b502813cd617683529dcf04ac27494d09d974cec1728f349d0304ac27496669ca71d4c31196ec885f0bd42174dfb89f20e04b738fb30889349e316844d30e50df604f92c906fa1e725a0d663105a1e944298f8d01952ace945955090df0e0439b874509f24d3a346cd1925c23342323d5f907cd17769bf821a89eb406c1db8f1a80eb01d41c6c3d31d965bdc1c685a089270bd40884491ac0a111203ac0752a8e4a6c7f641cda1b62d0486f413d84b2565c176924a80eb0b6403a954701a6034446391d9217604f42e28493280e042c35c9883039a111469385dd0c7a124426ac2d10cde16d2248c0d301a21d340ea85a30c7a177416c8ac7310e095433141cd8d8a1ae412c955309aa13d419e81cd01be0dfc746869518f6350cc6095810c46124477344f59e8e394a26ac3410e963d1c3234493a3b2231c16c834329ca543404584d503aa554c1a185c50d721b14090988f0492190c09d866f05a104f6aa391d9118e0b6403a80d315664a7cba5808b0b4613d4015813d092513d6aa3810b118e13d40ce856689eb0b64bf78e8a8927551c8ec88c705b201d494f974b01162acc06980d10ad23a043af80d101a601d416c954723b2231c94f974b01162acc2b48e810ed6042c99f90bb1bf65d7415490bb23b2231c20982e705da124c28794f689274bd46e390bb1f4a124c8ee8427205d124e249865f0d1a22cc43784f5203e109c8e24fa5a47e489481b8fa523c93a0694f97ef156661e43a58e80a67f0b6412c85b72b2e0bac1768c4b24965bbcb30856680eb09641ed972b238e551c016966d00ea4cfab4ed6dd1d15514e308823a89ab1354a2984d2a5370954088521f83ca05543dc887f0b06604c3ac8bbca3c30bac90f4817902e37f25f1c6ab17c540fe20b903e882347948e8841123c1485e21192169673506c59c4cc399864a6aa86c0ef28f1373e2ab950c9aff35fc6e74eb785223ada0c7c1db0126063ab4cc785229e070cb6a569190e6228ab41c40f21bd59fe2139126acfb07b40d18113022a546262dc75f2c22316c74552d983da60922f2c5e525b1354e3268d528d5f1abc56356418d56219a845c4cd211558ae0c2901aa9a7380c86f5279a4f2534a76fcedf0bf1588e62a862318ad5466a8c81989d8f) (ReplayFast.packedGroup 6 0x440a1d9c7090cc240643bd83b328dd01f67878f1d0e120ab47578bcf1fea198414f8fbb050a01f42598fdb05fa18446f5881b113a189432685a289670ee43bd407d8e12008406c81851cbe3b6c77a95b9096643f4880807d082a43e203ec66103fe143c7928dad00fa12ec2438485003216cc1ff407d8bae0d74938955100fa20fc44583fe9e4b13248d84f1d9d5e0ab46e34d85844a3612787ceaf0bdd02168ca814b076e021270fc7b11166553214fcf1d1e1e012414f973b1c3d3c3e78e829f2e763eec7fa8049055a3c3c7cf8f869e1f5cec1428f0f096a5f0c20c8f429e1f198406c8f3f05fa3b947874f1d80923d2415680491f6a3eec14f973b1f0a12d42e18ff51ee60a1417e8eb70ffe22bcaa6429f9fea01247dd82ad07320a7c7da8f731e920bf475b8805107235dc7578f84853f3abc15680491e3a0e6414f82ab050a3c9278ec3991fea01247dd82851e3a1984384877b1d5e3c3c0c28ef51e7d1dee01484b50ef5494617e881a9e3b01241568f1c9f3f10647cf4f1d9e3a3abc2138f86a4873abc7954edb804a061476d4ff5853e3fd49218eaf225d490e14f8ff51d5e611a90fd6112ff93fd614f8ff52272106c7f34ff5af223fd28d8c48700325d1a8ccc4ad02960084879481b90363ada8cbc7ff1d6d442e06c956aa00744940c28fe69fb3017c53b4cb5804a442a659ccb519653ea67ec90029edb3db47d587091f51442e01080291e1d441eaca91b0a1ef3aa446650f5849a096a822c1ef0339403682389e29fc707840f2894a9fb3411438490429eef044412a80791ceb501c1ee4de59bca0cb26d6d1cd21ee487c80645a3a02206148c5451d894a3ddc69484b12485012675791d9285e00b47dd82ad0556012494d88cd1b5a0444038972d26a20d542d1851d2f1e0ffa6d6c0df095636b2024c5ef1cea3eec14f828500923f64be197911fc63fd620c8fe49fb31c247fa8fdb28da3f627fac7090b7e00940c28edb2f21012673a942f005a3eec14f8ff521ea444c8828fdf030a35cc1cc839d00ee01248854ff59cea3eec14f82851fea406c7f380d905fa5a54402883923322f327facfe1225e106c89c4fe1830a009406c866105fa49440874e75853e3eec15682851fd203648cb8e75222e412c17e8025030a043c3d487e90ffe09b47fa4e759cea441c2138fe09ceb39d406c8025030a5564a55810ea32f402c8cb8427238551b633080290ef60e645e6542f805a0a7cba28111067a2f3412a835507ae5cb49a88d4f23b236341da817d0a2e231aa03c02d0092557c7bac01b00e13d2e7ba8f671ae63d2a3bdc77b303d4de6b8289428d1f16ec3474fbb9d5e3eec1558fc505563eec809d093083642a2347c70b095e1a3a1d8d0132cae404c1df83b09f773eec21382ab1f7610647df4fbb85564de47578fbaa6f30aac7578421211137ae3f487ff0cc237aa347c68f26f222fa3e8c33b0fa238129fccd010ab62c3a2d0c5a30b414dd60d7887d25be52327decfef1b5605247de529999060bc465742458c5e091290bd6590f0a471699083e0a2370bccc0a4e478026391a879c0d90cc24dd2856c29f257109febdd92a504fd41be1db814b2159157e83785670abe1d7cc2a506f8ace1c6438b8e6b0a09101e8378421080d41be8799034a083008c88d4fc38a724712712c419242d1ac6358960e9a77150469d45cf8b9e3892223c54320dd0b1e3a282c6819f012c06742cd85b20b32058c0b1088d05ce0b9969e911b58742bd8fc28ca7077c820456b80ea01e2283c84310f64b9c98a852f122622044538759270e1e0caab92730c3a18bc23186530b7222ec0fd85d90fd61f6404e93a11c060cec2b5888311261a8420a88710a0e0d7c446527f83d249fa520c46f1481290e2e28a42966b2cd499d520fa41e3dc2842c427210942062139080a18f0cfca3947618ec2431a77cc3451df11e3e94c878e95f7003c57d4ef385d63bca7d0d6531f41482612b94a0876b4a541da417ba92205ea298c6e90a62141a839c55730cd41be0f284ed302522de04f816307d6063c3e0884b10e210dc39688b6964341bc23198ce88974824231844b164141a60ec81db03ba2492797d059171a2d7c1928aba831306248348ff7030a41ca696c01b00ed34ae419981e88a754ac2298d2d08d234aa6b3c1e3064a5a246b34f27819a4c24c3b43b19e5e0ec479353cf85ee096a9ddca77124e11bc53c45fb83d250bc2fd50bf8ece631a6c4cd892a393f1ea85813e9ce342fc7388fc6a4e300fcab395508ce718e43394a5f94be49c2767d3071b3e5b147675343a80206fa8c7d34305a11d1e3a38310a29351b4b288574a23b452488e828b232d1c1e8c7915722a21c1c8aa47d7844a1f5c7014747867e06e40e2816f0e8d4dfe152959ea6f727449ea89aca45b14bc29d8bbaa33f14acad98bb4874b05bc1d283108fa747bc90284a12125183eb15909280374a6c00d40d1867a034c06887d2861f183c1874fa797ba0824637406f8106009406c81852f0a55f200dc01b00de01d47f683d71e09393e7f58fa722991d463a8954f15491d4607f95d48037095400d423f8a9a559208cc5532ac901b6295956480370b6403a801b0dbe01b4986823e80db1d4403a801b0232423c037806d2f3e159a3a8c8c700de006c16c8075023248b441e411985b2599400dc0d300de))) (q (ReplayFast.packedGroup 6 0x43402d912f257201c40338301240a47bc32f909301b61f4c0bf81fd2402020c0128e1502121ea43d6803724ee215c3ca847f012a02ec04d97a71f0a0164060810f0ade2d3a033c7d31839016e0869105232a008417e88ff16a2465488282fd007e05fc07190932036019c0be8f8500be016c037417d81c6424c06c9195220a0bf401f817f0142044490283450cc23792033c0d92036020c01281070f521fa43ff826d047500fe033810d007d01c60108070821b038c849919500420a348dc912f00e3174c0098a98807f00fc7c280670042465488280e3001248043078ad1154a086c17e8225225e437c128821e807f019c0109195220a038c84981fd01be02840168111237209541aa807126a25cb46a7901b1ef2183c01b817d004a00fc289810880cf00848ca910501c6424c0fe80df27ee07ec050802d022248148dc810d049e5ebc12a825706aa01c46a7901b1ef2183c01b815f004a00fc56e8abd15c624ec57080670a561c149d39691270d07ee0719093232a002490080211f0a183c0fd89e513c20a348dc8225225e174c9928e4721bd07ee07191950c1e424c7c28021029647dc0fd86cf0532043456c421b93ca2a9402f893a83f71b3c902410f85660b0ca69410d8cea1f4a071c02100f6043c01092fb2a7e00c488281fd232a05fc086912f184a0bf480d8f7916a223fc3308a2b2a7647bc071928d1bca20141a281111f0a007c02d877c821b008497d85ad0062037c00492010df200ec931816f21be0acc162901b1ef20432087c02125f654fc2d68031232a037c0049201051e44bc37c803b24c6437c15982c520363de4b97816f021b02147c28d8302220d546a7408582fe007c70187df0f321de201fd1fd232a481439091b90e162b8a004c6cd001200849909795232a46e4902901b010a00fc9b0801d0026003c9e391051ef204348978fe1095a1b5c8fb410da20a07f48ca91b91f0a397486f803d239204268f787d300cf0d7c06d8dda8013021401f802126c2004c00893212f2a17249e380091afa3c6c7a48f73084a3ebc3668fb51e62170c25a8fe11eae3e5416396790c2a1ce46ec84bb27163e8a004c6d700ce0084042803f26c2007400486cd248e3a3c0034009810a12d4033800900425e54aa1835b007e4d8400e8011264204248779113236a07ec01e80830532376c81f902501b618546ec92368213170c33e907b20de0a648d78ec3053e4012033c085007e410c80486cd2096170c14c907a8013021401f802126c2003c99093c71dd6002482184f51fce35cc366904a801300849b0800f2802550c042803f003a0044990810d000e40fc8129679029e15da003c14b076e12ac0848067000e00243cb809482131e343c587af0f2a5cfc084410d80424f1c2e4932126c2003c00e803f010a10942078eeb0bc6550c1ad8011011e043c086814b09560aac7c481090b3216742e187a90ee21fa410d86cd222d0aae06c80db228a44d489e829f8c2a3762086ceeb228235cc086410fa4223a1c25d410d8d9a491a042c0212f2a021201fd795007e0084042cfc52642404a01fc6d700424d8400e93212f2a4f1c01f810d04ba043c33e82ab010a0a7a155c291030a183c27a85d6853f4e0c7b9410d821a043e36691c3030a412a086c03f00424d84009800f26425e542e493c7095a04340c2860f0532400c78d84f51aa2170c72e814b10664d7cb2e87e9001640ec0d392b90cf20b1417d8fdf27ee08ec246860d215e5772086c02126424654804841b235100fe82181852369008614282ad1f763fd406c829f1e1e3c7403e810f004206141918eb7100a1ec4465803f1bde3ea201fcf0f0042043417f82ab0c1d008608682ff00fa3c747dd829f00423fd406c8285007e3abc8e686d723ee052c4658df10f560acc3c487852036437c01e877523ca030c033403f9d5e0a7c01f835d021a0bfc7dd80211fea03640ff901b1ef21dc43c98779a3ca030c04a410f9d5e043417f8f1d1e1e3eec7fa82ab050a183c087477587325cec17f807d00921b5c944410fa4a24412086c2ff00fa172478e8f0f1f760a7c0108ff500920a141b485c3096a175c25d8259021a43cc030806512bd0436024807d0b920bfc1b482851f763fd414f80211e1e3c742eb84bb04b212d406c810f100a1ec443a810d06520184032825712b1043e7878f1d050a3eec7fa829f004212d42e180d91d6e0c8c70f810e8baf12d42e18e2a89770e6430585e10dae4842259c611086737ac6e642ff850a3eec7fa829f1e3a16fc7878709233201f475786d72175060e12c8a10825f1c24928407d9fea3c747878fbb053e0ab41428eaf179e01f40c184b3025e3f84882412f80fa0a147dd8ff5053e3c3c78e8eaf055a2f3c2599201221647dc1558eed0fa604bc8e68f2523b104be1428bcf030612cc7bc84a12402442c7528ea1030a008406c81ff06ba00fc938877d0eea1de4402883f0f5e35d475b8e63020e47941f6812f05fe10cc0a287cc8967060c0c280d9096a42cc1d9c3b90b49060e330802101b2412480d84b507721a3c859836d0966060c4198705281a465a03ec2ad1d5e2f3c7fa8f1d0cc23c3c14f80491f760a14384807d076622443bd9015221640621d9c709030a3b6c77a95b9095a43fa03ecf0f1e3a1c24757829f1fea01247dd828500fa0ecc0c28ef52b72) (q (ReplayFast.packedGroup 6 0x5ef49508ac503720ca4ad3945b17fe61ac8474c8798b62ff43d6882d110610d44b88a1f03c24c3c29596b5190d316e50f843512e233fc62d8bfb1bc62fa4be98bf1013e1164abf8b4698b71eb441487b9068a10d44b88a1f09ea316c5ff8329158a07c475a8be91dce60fc5fb4cff868a1d743ab8bfb17fe13d462dc69920591eb61a2843512e2287c0f0835325661d5c5fd8bff0ab613d456286f5064a3a345e2472380be2d1a35bc25717f913d65f08bd9247a0c742ad8bfe886b09643918c5b04a2287c5fe81e305da602c414882d0f72220c21a8be91bd23a045fd979917ed10d6128872304b22ff462d8a1f05da52ec5fd91f304a210d4a5d8bfb0e460d1427a82f90036316c50f82ed04b22ff42738bf70d6e2fc422b93cd0be2485a35bc01b2c6a5da221ac251086a488c391825918b6287c1768bfd301620b4441875b03c652ec3d698cd17f6421c2c3443589ea1c8c12c825118b6287c1768bfd301620b442988830eb6078ca5d8bfb0f5a161c46484dd09ce14ac5fb9693298e633435b92a517e20de407a862d086a33061f493ee8f5b0944a5d8bfb04b2118c5fe44f584a21eb45fd8cc10e46096462d8a1f05da2ff4c0588290f72078ca5d8be900ca3cd40ad84f5040e048c88d8bd099831374ba947ad8e4609641288c5b143e0bb45fe980b105a220c0f187ad190f61945ff47ad84a21c8c12c8c5b143e0bb45fe980b105a220c6f48be90f5a2fdc27391f298eb39542804c7395165ddc5944c5b84a22d1a60ccc19148a0b6c5194c1985d20b8c60746b38d661402604d61f15152f5e3a99504971f019417598a696830fac84e472384aa09445f041338d56191496583810e4604cc28d975c95a305841844a97a5620c240b08b268cf3048c0ea466781fe0ab20e6c19d06ea3fb41ba81cd0b4a088c2d0c5a10836109c87445a19fae10647e8408b838a022c45485b3304d07361ba81cd0446169228bc6671bc90676088825500f20f5c463811106aa0d5c03c85170092067427f86cf2661145e088807907a219e41ab972d038a110422285170e8a1eba03ec07d0b41157e03e855e952301f4604467380fa19ca52bc07d2795290e03e9148946b01f46f34a2b80fa59f247fc07d18b5232e03e8c18861f01f4187489180fa5a62445c07d2a3121d603e908a859701f4165485780fa4e4a41fc07d2bf5086603e82188a3f01f428f481b80fa4cf2402c07d21551f5e03e8f5e833301f40cc47cd80fa3f523e3c07d2ecd1f1603e8a428f6701f4c6a47af80fa62ca3d6c07d31a11eae03e97228f3301f4c5d479780fa3d1a3cac07d311d1e3603e98b68f1701f4c49478980fa62823c3c07d22c51af603e86bc8ef701f4774477980fa453a3bac07d1d1100e603e80388ee701f46a7477180fa33fa3a7c07d1981176e03e85da8e9b01f4643451b80fa146a3a1c07d14ad1d0603e8a348e7701f43d9473980fa1e1a338c07d0ce119a603e86688e1701f43a7470580fa1d02077c07d01dd15de03e85768aeb01f42ba412180fa0482282c07d0a09075603e81d48cf301f408883550cf200b46a7467980f20f5c30ac8c701164762068c2492d0d0126088804901a23a42270c13f09c213bc2748d3089c31384548461380fa4252307c46f2c7918369b09321001e4d0a2f5c25d0cfa03e419e45d7a49e165a155c4b10555167603e95c70ce103b603e98bb003203b22ccc31f055915e60f0943e8adf54746c4896508da2ee2289c0f120a913d60f18de08977488c8bd974a891b079c316809f168260e209ec259027911fe7949170881717aca8a440598f60c8c63296a287770eec1d743cd9a7648b45d94371851a0a3c73841c9839234021aec67d06790d0eb8687351a9908ee25484ab1ce10006000823a8683008401d8204867f389490d840b245d0cf601082b085ff00849ec42c7880a0b1c1d5839d1ecd0b1e8c383b71ed10b1631c94e51c1d0ab67b18eaf20f10aae2578e70853f171c2f083cb0c1507ee1a2821f03f60bb479741fb843e078c12c95ef0eb60d1412896471e5e57b4416882b1106229c0fd826d297630ea136c45f2761087e51e832913c907eeb8991ed20cd06560ed81950f8a1f1c3dc92692aee05520e3c1e12dc653420becce70c463392087c5d90fad0436c4a8b8e820f04144ff407d820e01f2071ce1d15b501f6071837100f9041e08681072051043603e802f0c25041e03e8dc301c701f43a6873b01c60f2c1e6877281c71d3403e873b01c6041c1ea8772820f038c1f286090c25038e03e83d92052006c6ab40dfa0d256dc54b40c1863e266a043c03d004616f42ec83b91dbd01f606080df1b6a038c06080df1b92021c03e9542810f041c6b684271d06389c72482fd010e0cfc1a0822318e9041e043833f0682365c6c78d8b1b260ad417e822316c1038e6d280c1020e038c6f9410781be0304213873b0e861c6c043833f067a3bfc7818d7d1d060ee411296a3038e36fc724820d1a4235b2060c107010e081c08480c10c25042612c81bf0c1201e2083c341067a008417c40e3867a044206dc0d9020d03061a1833d00ea096a042d56317ad01be38b87190af1019e2f18c7280b70a2caa6403f80424c8201bc00900424804071803f006e309480d8f791abe41dc17c8f8505660b0c04290de806f406c882919505b2008400480e3007e) (ReplayFast.packedGroup 6 0x19841489632945f2b5451789ec8bd34aa41cb85e9231d364eae6941a9b1f48ec1d198b09b1b04aca2a47198e2e1c642824d8b84ba2b421bec12b03c201841be4455ad661d021bec45506f9362624493bd034d11ee9a8807909fa11ea6c1cab9155e24dc55b81e92fb128be0808105145d2b56080810315a935f604989ea9aeb07a40ed89f6808b010c02288049ae7280c1718b609adb5794c3b4d57aeba19b4a284d4f96aa2e641938b7e820f1d444f08107141534a6107940a9a431b6c74286ad2a0533fe35b858088231414ba787ae867f0cfc2084cc78d2e1a4c321917296b303d4c2c4b5189ba542a3c1cb5b0f062d645a88c8716be151c6634c878ebe4b325a8c78316b22d6c5ae8463167a2a942a497f512a60954b1493f715511e0e5ae8b5b0a0614bc3c18b5116be1ba46434b5196b62cf455297f512a6118c3af82552c522aa437a964a8f072d6c5ae875908c614bc2bf8881114e2cf43178cc716be1d7c44b98770be20e8c72c98b116a20b643c198b504aa254a663cb5d167a18bcad24c8788c6151c3118aa5274a4f9c82c888104aa093c453895330f62cf2554d03d15522aac18f8b6e95530c945544c5b81fe0c941564a9985461a5ca9a82a30d9e1d7c54c86f50e3e542c7e440fb8b8a1c143054041808203ea44bcdd3198e1d7c96686bd2e3e40ac75791d884c3225c13047d1912e1f425ffc89722d12ff644b931097f7225c9494bf9912e5e225fbc89729a92fc644b952c836f225c0db477f912e1dfa3e7c8970f9d1cc644b87309127225c449488f912e223a5f4d71f0d79130626091f08a3b13c42cb44a5a97e420a155cd29094a147415590b497c3472c22e846113a12f6661e8c2518750a0e36d8e850d5a0a0a5e8c5c50cd216d25e2c79707f9225e6d38ed9084e3abc6ce46718ce2206c9a984cb0a2214122cfc5c3303e4bfc41a859f112d2b1627d876930f1204612793808dcf118cb27426184c21b9c4084a2986660dfa41fc83f00365cec41f801b03da501c03e8d8d23b120fe0f6883f04aa510c514483f83da2b1412894612642429c5a38bc5040a16a42d5916f107d2f1601892d8968f36ac1138406958b0b64ae14a8789e213945434a1f94f60bb4669449b9e123be424d497184b259ec12c82ed05c2292a203c407244122f67b28f6108423c2a385ccbd1856307418e8c568ce75cec6a6459587220e3c385816f0e01142e3ed825a872300e41c840c1928203044be44f5943e13d42ca850a8bb720bcb60459589ea287c3398595168e4fa41728bc517a21ab42ed91828b2b2ff433985952d0a07dc5fd875909ea0b64bee8ac5086a25c450f92d717d2024c736459589ea165450f46738ed613d416c868717fe0b6450f8ac5168e4fa41728bc517a20bc45ec87db17f610e412e976a8b2b2f141758b468a172f841768b4689eb10d44b8850b17f613d42358c8717d113d62858bfb086a25c450f859517d2018427880791f32165421a8be90a162fec4b88a1f00c205045ff84f517c213c435b96d717fa01e4838872703c239ac45e8bd1025239443da87bb101649a415e92c917e218e433986e32d662f64b6f825f178922f617a8f608d6f01840f0887f11021ee4934815b036615e22cac4f517c2165456286b70a162fec27a8be10ed610d445e8bff259a2fe42978a1f2fba0bd45e8812912e22d1c02f8759274253d4bf0809f01f22fdc5f896752ed122f62858bfb086a25c450f81e10eaa151c2c2887f11021ee49348b4700be5f8496480cd17ee2fc40d987adaed21c8e0a980f92ce9165621a89710a162fec27a8be1143e16543918d608b2b287c21a89710a920784934888120ce1ada285ca1f086a25c427a8be12f0e2fa403084610a1613ec5fb8ee70f7649a44538d61158a156c5ff825717fa509c5a3450b886a25c427a8be12f0e2fa42308a1f00c207dc2ca8bfd0f5a2ffc311850b17ee3b9c3dd88a72c362d1a3d6c8bd0a5607dc50f843512e25a142ad8daf178a2b145fc80ff1ac2058c3cf92df031d142e27a8be1117a14ac21a897108c2287c03087530c46142c5628d610f4a22ac9ee87ac8a17188c27a8be1117a14ac21a897108c2612c5fc86e90f5a208c28547ad8ea622ac461864f0e1e17c433e81c08a171aac21a897108c2287c03081e10f7a1e942bc81b10366142c0a9847101f2213a27ac43512e2287c0f084f5069620a441688270f721e9445887ad0ed2316c5f480611dce2fdc27d8d210192024c56281f10ab6373c2ca8cfe9a4310d4230897098b71eb421a8971143e078427a834b104e22c44168c5b1a4234ee29596d09a433484562843530d225c2690c4ff0ed207c42ad8dcf1d6a33fe5ff8bf92dc22ff262dc43512e2119c2278c5a990f10d44b8846f08b2316e5fe97d317e11eb650f843512e22fec6f18be90f5a2fdc3558c5b17fe1d7cb698e8b0a0a1c7cb8f852b2a12232262dc43512e213d4c3e47ad886a287c4b8812b09ce4efc5a344f5886a25c450f81e10f5a20b444184f5178a417c1928327158a2ffc0b7875f0ab6537c37a8dd328b63a2c966946917f619bc07a85d50d9e1af4295875d04fe18dc9878d430b0513d63d6882d0f4a20a43dc8345086a25c450f81e118b62ff46438bfb09ea33fc5f4806108da033474b81b302a603e40c28ac503e24e1267fcc8717f613fc1a284f50ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c62d685b11d3519ee00a83f50c8d1906353867a8c2b003c00a820f2849034e31687591cb501f61cc8d4d00f235341cc929b0c82034c30a807c8c833534ba5863d0c826144c43953897af488c1624bb793ee296c1918a9e97671b047144b9b973611ac2368a9c973724cc234893096cf1dacb8b4b6398d628fc2738c6c87b30f64b9d8dc687b30f641eb9205246a106c82543d99b8e0f6401f86de95f73a6474a4ab59ee2314a3bdc4fd0dbd1a2ea00956d0d150ea64e883a9128d1dc626e867d0dbd1c760108341001e54c2382c6eb282514d62a998688a5f5f8c6b042bf844e089415f452380be3e7228fcafb20b503be077848a826b076c0498bd6818f031c09a855b0a56148c5d3852f0a3e2e921becdd306fa1c82291c0c7026a156c29585410a6a2ecc28fc6f31ba64b0c1bed6510d7904d6063852b0e3a2d8c3b881350a9a284c4b4817103e25f7cbe68b9900f20dac23080611ef5067e27f858e826b1dec3b880c716c61c742958bab03e2163c27f8b9109f62e8c26e876917061d5c4af8a0b02e20df4b788b9b16ce51345d486231e0e1c141748645016e2d5c28f81d50a4604d41f9819e8ef758845b147718ee22eac29a8bb68ee3153429d8ba48e3b2d8c06381ed0a5660d2063c0c726362ac42a98baa818f4e5455a854f174e14ac3b193c9156a14f42a78ba52e4214ac55a854f0a7a3d5c5d286f3018e257c5c8809308c22e0c5d48b911416018474b82d905d236e45ab86ad22e6460c38e9636818f2e944af80932e7a3cd45058b910de61d8c27d8ba3018e2e6cb8a86390ee21dec7a34f578a5613fcb9e4ab5a72a14ac55b8ab10a6a2ad4b688f5700f627843a88ab1155a0dac3b193c91e6a24dc23090889eaf1a64ae04f35aec2570278bcdfd26724fd276dc46f271e06cc9d0472b9f861cac6b34e9185b21ada6eed345091247e2214c4291bb939c602f8ba69bcf3e8476d4ddd9e2e3e047d74da19f062faa6cac37120160dc414882ac918b231473882ad051e4192462c8c522460a647f448c5851a47022edc7130bb623126c6cd3d1a46560c67149bd85da26f237ec31f1d21186637e86189acf138c6c6437d89d20df2246c44d0919021e112808690eb113c43a4be185da3cd257dcd531b292a46304856a9483005c57d4a35849e488a33bd4eb02de19dc1884a2b850a511a0a0c46b028110ae232842a937b078c8db48b783d2290243ac53d116d1d3e1748d668cc7171451a465589c61952309c2d90cc515f65158ebe8a3f147c30944839bce4e6a20bcbe1137a15ec0e48f5702e2105cba5984507e607b401c852b15221d3c00980e51bb9105e2bd852b0afa26f45f08f5702e207b4be6873f1b42105c2418501207d1d3e0f6874f2eb1105e0f681c9015a2a4429597cd10ea105a7abcbe104b215ec2a4845d24052f862bd854117c13d1e94b9307037d26f622e846508c614bc4de82591a2d3d0e509896917420df45d84f3f8c463ca2798c6230a9a3ca68d296689e4f16e40874f1d8eba4d94443882f0af6156278dc54724513c3e3aa90269e171514a7493750b013c1e23680612ffe06cc0e34f038af202741278b4a9dff28444b38061172d3bee6f4970f16a91c1623684f5013a1c14a974eed9bfa0ca4a4193ec84c7006c056963527d50266a0880c90362026c04c92830616544411c826329513bae36b97529b6f05bc137831083534c2c0d48db69dd312842614ee7827a271a294c5af0f2e14a276fc1c92e9635ea5ebc62317ad26564ca8469132d3b6e7bf8f7d1f0d04b6096930e9db31bac9d74d738b5216bc1088d0498cb31946b98b6e9d8713ec8ce4eb789f6545a75acefb2f5a424c25692048e371c6c2b34e4580f6225c722463b8c7618dc31c97572bd10e5e00d92f6827722a43d78089027607521c9c39309fa0e5a752c6ad04de0b3caef825100ce4caa2cec6ad2849122e2ce848a81df53f40774ddb81b20a346ed46b789e211ac35b92129d431d5cbb795b29d230584a614445a446179c2224e8f926a01944e14e89b14a3a2a741c02f00ed062e0c581011391011602280769c1f3a0c6a848bfaa9616c47079541009a20121c7c031117d05ee26481a7298256846c3838f07e205ea741c83b0f224102736c5e11c1d22fe010953a8f031e0445f40779eea01da696c02d26b2011c6964e63a2e211fc7834e518492019a52bc1bb0396497452b4e498c9e4c246b04e47b02a0dfa715c07b1b5a28be51798aa9c4f01ec5408dac9c4b04fc8be40b18162157270fd27f2dad354e14a82931ce11bde00f85b9077e354a24dce850df61bdcc354405880a126cb514e1dac6a446a4e4d7a3139129f64958a8d14ca560c53e4e1b84025bfa70aceaf253a3fb2707c3cf241537cea538df180f60ab2382d3090af11c06380870497f71d4c5fd4de9ae165c420cfd5d1033d379e230845f13bd37961618e1a90ef1f3c43b4b6396c62eec2a68ba69bbb07b4c314b93a2b23772506c3c92e752806c148a85089e24ca3bcc02126c109ae5048a0713fa28345c9826b140108663bc81710431378651d8623147937365098623142137260f48f269b7f027406693b528c536d6194983a9b5f3efc8448427215136b68368fb9084241d26d3c6851ce105760ae833c9b4b138cc044d9d841222ec39782be9b2f1ae43cb8bd08777172401f83ba95ab) (ReplayFast.packedGroup 6 0x4d4403a807900ea551c2e482ff278e4764463808b005a0f6cb968d2d2f4e1dcc02192d7092257a49ae81ef0acd060e7f297912271055e1aa830e81ab027c3168dc8810b02144b38ba9142207840ab80d516ba060c5b5812905be56745dc81f5064e0d220fac15714222ea40c18b6b025203545ae82df2b3a2ee4042896703c207d41a4cb8b2a665e1c5cb40ab82ae28445d4818316d604a406a8b5d05be56745dc80ab27fa2ae20fac15714222ea40c18b6b025203545ae82df2b3a2ee4042896702060d143ab988925460be455c84dd2a2e14ac1a44183810a259c5d48a1102ae03545ae837b1716622455c94f110521ee41748183020607d426e84ff1dfe05620fac1830ed228440ab80d516ba0dec5c594f1104e22c40fa8ba90d0a545c6e7919e86f7060c17a87da83eb055c06a8b5d06560c9c55c92dd1715060e0ab8ba901aa2d745088bb9088e221c41794f11716060c19592dd1571060e508815701aa2d745d48447110e20bca788b8b25ba37ca06aca1103ea2dac094818301aa2ae40ab808512ce07845d496ef17164b1445c882d1106111c5dc876906f60e1e26e939c86f7055c5088ba9010a259c0f088b9105a220c2238bb90eae4a9c4d38efe8693055c5088ba9010a259c0f088b9105a220c2238bb9104e22c4414886522a2155c5da95b30cfa2b146d28bae83eb2ea40ab81f51772060c06a8ab914225bbca738b8a83eb060c0ab808512ce5dcc5c5875703ea2dec37580c706920b64356837b0cfa176a1bdc769010a259c36d95370dba046c5cb8eff08c23daa1a4c1570dd65dcc5c58757010a259c50881e11172209c45887130cfa0bcc35687690db654dc36e811b1dfe3d6a0fac0d51b6e2ae20c1c0d51572055c0c18b8b063a2dec6db815703062e2c5d492c503ea2ee492d91da83eb035455c818302ae2e2c18e8b7b02de516c76a8a1117521da40fa84dd09de138c6e78b97175e61ac35581c128a20e1cc4341f581aa2ae44d38a1116d6060c0ab8b8b0eae02144b396f1172d060e06a96ef157103560ab808512ce28440f08ba903060ca41918b8b16f602ac12782f117722d2c5b58447013a22044438bf924d2060498180d48307055c5d48551142202144b3818301562ee4223887d25be024ca89418394222ea40ab8b8b03062dec776816327ee2ed20c1c15714222ea439d8b8a82af060c5c58bbd02ae2ae450881f516ba0c946f941f583062e2c5de8157157228445d4808503ea2ee492d91e91e3a2decb3b92c483eb2ef434c8ba9010a259cae08bb503ea2b145d7847325ae16c45cb8eff00f212142308f9683eb2ef40ab8ab917521a64ae08bb50a720b640c18b8b14222ea45de815715720404042896703c248645bd966f2dea4dba0c1cbbd0306055c55c8ba901562ee42a2925b010a259c50881e105ee4b5c5cb856f0b0249ac7814183977a060c0dc8157157228445ae8df3063e4cdc5bd4183977a055c55c8ba901562ee42a2925b0eca2844080808525a20b64b4282f516ba37cc5b5831f2a922dec4ae86f517d25eba0abc08512ce28440f08ba90ab62ee492d81570eca4b345da852d0306160443f87b903ea2d740da92dd16d507d6b7781568307156c042930282af156c5dc82cd175202144b3981d171503560428967049e5fa45a540ab82fe5f6c5ae8a1101562ef41958df281575f6c0bf978314222d743ed808512ce37cca2c831f176a2dec43a86f524322fa45cf4085810a09545c54085975202ac0428bb881570d140c1875d09da055c16c82e9258a2d7406a8ab923d24d945bd887f10f6535c432887101562eba06ac18302ae0ba45ae83450bae4b1416c84ed0af6078c0f682cd177a5194443882f2d7203549ed801b063a1404a6b8b7a82af055c2a185450a5a0e9a0abd841030502ae0c1812b0eba0d146e091e90e564e445ae8b7b176a56ac96240859d5e0d1439294bb0ed20dec27d8157258a07d45cb8349038a072c05580ad07226054042807c86931c94a5d876909f6060c1bd815705d22d741a292c50d5a102455c8b9717520dac0fa8593175e0d241288569268a1c9cad5855516f62ef439dc1611dd91c9e5d48bb50aca11ccaf0965b231910265cb8ba906d607d45d78dff2d722ed4a66873b08e6471c8ee87af0811055e0fa859303062ebc0958ba9172e13740f181571572156c6ff8bbd176a0daca99847316ba5ae4757873b22bd1c96ba98bb924b6175c1bd917c8baf0d140c182d905d24b145ae86ad2c6e2ef42eb85431751175e2bd925b068a45f49ad82e9258a0c745ae8ea516f5055e09581e3020257140ab8bbd0f6a155443088710e562ed21bdc37b05b2060ca5d8bb9256620b44418ba924b6111c6cd8dc5074f2ef455c84f317690dee1bd8baf2f322e5c0c18bb909e20b642eb8bb886f70b640c1812b0e4e1c9441488690f720dec1d38b9709d22b6ca0c8b6b05e62d740818ba8874f0b641d3818286f70b640c1837b172e0e9ea5d8bb909ce031c970437b85b21c9c41487b9068a04440c181e309d20dec9ff8b9f074e165cb408bb88e4f060c095872510be21a40f1835325661c9c3ab8bb9177a52ec2ad8b9717522ae427780c706d604046b384b9176a19f4ae047258306078c41787bf06a64acc3ab8bb9177a52ec2ad8b9717522ae427794308a1b058c04995231c321f0439288710a19)) (q (ReplayFast.packedGroup 6 0xcac6f98a8c82f3093c27a4097810a098c4e980c51656076c04b8d3d02f2339417b83851a821a642c98a8d0fae342c648872108d613c4172852b19fd0e1604b8d3d04c6274c0bc8ce5018a2cac12784f5013a15c204bc08504c62a3404b97db19c903be2728dd6818b2a3432580ef1a160e1469e8a8d018a098c4e987db049e021416c84f5013a15e43d0879d101a4b9c96e877319210e16546876b070a35040778d0b04c6274c030814105b21a1a1c2c0ef04c60e7a077ca8d04c6147407783851a7a1dbc1c340ef84c6274c0f083851a7a1dbc042805f018a093c27a809d019a1e843dc87db05b207c40ac93ff01f234cc0d084f910de1aac077884e870b192c3488d250af6098c4e981e1018a021402f92c90f3a49a440a8881086a13746a183850b0a14ac9fe96ef18aa0bd4a2f837d28ee324465d8d41309a34e21c2c7551a820e1444b969c886b031413189d303c2017c96496ef18aa1e843dc91e12b5a04a421a82f51921147628e8ce48d231a443e6c17919c91a46b778c5504c6274c0f080c5049e13d4042809d00be4fa406687a124d220344408f0f1a824b743488c912b9e34ca3b1c09d290d031613189d3018a1d8c4d38d3c8ee704a46ce476384c611944e9464b99ca098c28e457184c6536c4e9417984c605e228ec097010913ce0f4846b20e23e3459944358eba1d5467297dd1a81098e12a8262872f20fc0424263886a52ec21a826303da0e5c6728a8d0a3a31541748d3d16424f4c6a084f32ad234e228ec26303da10d400d944284c715c4131851c84874f5c1214633a9966002131cb2b04c618cc69e8d4330b9098e59586331a7a1524be88b2b0c6634f42a4843504c62c844644633a97610d668584351a8215c412a8ce50c6634f40428a8d03c61d5c1a988290f723a04bcc8d328c671174c4845718f9a147612a8ce4886b2a3412a8ce50f822a34685843509ba192a21acd0b04aa339421a8d3d08ba165a21ac85f0ec61dccb388d0b04aa339428e8b2b151a078c21a833b1e9e5e842958d3902c620c46928633014a0fac7068571197604a409586f5192242946994831ae8259c4418485f8ee659c4685825508925d046928831ae962834b4081111fd91dce685825519ca14745958c55106234f43b9876316a11dce1928a8d03c60d2c41487b9171e021228eca8d0ab634f422e851c8cf301ec8ff8dac8c9713c4ba98d3c870b225cb204179810a2a3404bc9d305da025c595867902f234f423293bf312213742228d4082f319e404b8b2b13a6017c17681e70ab635043ab8353105220b43dc87a51046056c32584dd1a4a0e140d8809d09ea156c6a081f102f2163c2218d390a560fa49f9438585da274c0f380971656156c6a0875706a620b43d2805f070a430a33cc0971656274c02f82ed036604ac69986791a7a156c6a097ff08c248cc4378d0a812f274c04980968cf31194c1b438593a64e8c32583851a49192e0f3805f089e4b221c2c2ed03ce2cac2ad8d410eae0d4c41487b903e2017c6fc8d39070a0c741938cbb18aa4e140b7816b01f20454a76867910310e160f3875706a620b4411853b0dd253bc21084152a3e5ffa04bc2ed13a6079c3b9809724d220ac6fe834b1a820c6c1928cbb18aa1a6490c409793a6017c0648097018b1184685409793a6079c42f84f500be031404f8d2529ca06cc3a78c55012e1dcc1c183852da213fc295810b037622e465d831b0c96520c70348b9ad4208746cf477380be0bb469e87730eba430c0d9809d013e4efc27a8d252db6350a43bc9d31a4a0fbc964485f813a610a3ebc7d710be21dc672485f868a374cb3b8b2b19760c6c42f8825102a339418d96710ebe1a643a593730dca362a43bc7d710d30d640dd87650fb61a6496b9815267e61549118c748faf08f421a87d690bf2a340f187c106951f5e34c92d7074e460a3e6c08505da2a323e0c2ed01091efe0f284f12c9d1dce69e8de31a150a8615087cc8e7708ec8ef472785864622151c2a331091c9649b89650a9625a20fcc35503f11c4e4ed8e4b0652114a36ecb9304b2493a348c75f0d565b4c282971f2c2102fe05f88768baf0b643ed93fd0ed64b440eb85b10ea6175c2ed854b0cce4c3c237944f049e28541728bbe8ccf25e4172891e8bb728e41728c108baf27941728ace8b6328ec1728c128b273a2cb4e8e8488130cac33343d38ca63f8a1d3c39f0ebe3a2c39083d32fde37bc1d394e52aa647621d3c3a72ef90f4e5629330873f0f4c02a839f0ab6225c3af8703259a58447458721310a3a14b9d807900424bd42d8825b0b26008416c84dd2e7614ac0bf81bd0336093438e8f4108122fac65a83b08b63225c02a8e8b1d0a0084b9d872106aa164e6c098c8888b225c348440989ba584c6d083b100fa2bc41b58ead0fae47721e9c055112e487a1d3d3071b3d0e7e2ad8d7b0ab6072431c889724765ff21c8c07b1cce36b2198c6230662514a1bed6d306f90dee22d92c8869329cc1a4806500c624aa1a4c95f00c2282a187d33b0ece15a49b3874a8097085c025844483eb1dac0e740d1968e3fba045c08b073e3d52045c3a1077244c2023c5cd054e5642021c0752e5a15ac1e983db00864be403a825b29ca022c02380d123d60ff41fd86fb0ed21e22045d54723b215ac1ed804325f201d412d814f2ea20932021c075071a) (q (ReplayFast.packedGroup 6 0x1d6c414882b101a229cc3d96ed2c8a309427a8d230e5e09741378d9f191e081c160413381e2096c62980f119c604cc1928ab528e22ca2099c09701e2338c4e88a8b18a60ba4099848d1a4504ce54580f119c6314c174813302f204ac04b89d1030213746e58ba683032a2c0788ce318a60ba409981790256025c3ad89d10ab220a43f187b91b3e081c1078ba71032017c11780f901fe17c4594816f29d619d4188932b1bca39720bcca8b02f234c40d5813789fa5a4a099c179030234c427e8a8b01e2338c62982e9241e06acbb481330702070c09b86af204106ae04b80f119c61d6c4e88559105a214c1f78d8d1a465b9404f983d121216e4abf8ab283032a2c6478129012e03c4671875b13a2314c17485591052203441286a5288206045948e710e9d060612e8ce30eb60cd4a6f8d3f03024fdc69b41818dd2223c31690b11a4505e6684809701e2338c3ad89d103ce2e9cb8d8d6309ea348c6cf820717c22a2a078c179018a03c41148b290302025c0d58e431a7d06ae11e80c5045206ac1318c8f047a0bdc1a28a6525ae3aac5d3807906923b2a114c1ab05ee060407880c5068a29943b58097045205e4355846f07a618bc04e837d09ba58dc37085f12aea372402f8cc286fb027423796d7208e22042f892691ab20e1a114c1ab030203141a28a6501e20f4c04b824f09ea08a4237875915625f048e74229813a0cec237875905ee0d145328229055223d44798ba32dae3a740b0927f16e908a604e862f08de1d6402f944f1b9237dcb6b85f11d564bb20d5c181018a0d1453280f1012e08a40d5837d15b22c94be0812b2dae21fc3dc8ab100be47821bec0c501e20d1453283d3030208a40d5809700f60df407f8c4f09ce5b5c23787590ea2513c0bc437d812e11bc3ac834514ca0df416c82f51d7a322c5d1949d02f10df61a28a651b5a0df427382a927d2313a1becdad08de1d641a28a652dae21fc43d887d11021ee497392df24d20df4a448b5717460b7c095815500c2093c27a862f14ce411c79388ba86fb06c40d9815500be02f45ab818d21a20c7c295853316ea619c5d241ab80f60d140d58a64845303c403d8181018a0d14532822903572ca462980ff035636b49f48ba6835703fc16c82f5174e323c09481aa84530604062834514ca03c41e9809704522ac40bc846f0ed60df404e862f08de017c9638dc9162217c46ac437d85ea2ac4bfc8ae88453060404b824f2fea13d20c0c0f1045227541be807b1cce0604156437d8452275404b80c513a21d640788947068a2994127895f09ea18bc1be89cd09ce4af443f887b101a0e144d082f113260b94ae74385902a0c8c3758bf115a21a9412e976b13250df606289d1012e0d14532824f09ea257c96389bb0c5e1dac17b92d1037603c44a3822913aa152c1e98d592ed217c41f790e6845308a437a8e8d045203c44c1895f27d20e4417a92b50a2508a60bc80f1018a27441a28a65012e08a417b92d712be4b1c4dd426385ee21a2114c9a1128e01ec7338599130503c6062834514ca1dac04b96ef01e227444c18759049e257c96e84f527d2264c31792c7137608a422288971cb23a2c27e89a10dca52f44e6422981e203144e88097068a299412784f50c5e0794be589d481e30d14532809701e2098c114426d912e5a74744426383c21dac12784f504c661fc5d58897259a3a2c5d286e50a0d098e04e93fd05b24b74237875903c2017ca4e944f2fc24e84645852b06fa51dc649950f191908a6b7780c5068a299404b8c53049e2e9c96e84f500be4fa4647809d041238143fb87e3045103c606280f1174e03c404b80c5073e630c1a28a6517223a449fe40f1812e03141a28a6501e23424237824f25ba13d4a4e8c7e81e30d14532839f318607841c240c5812e0314078826d13aa05e427282632dde315c5d5862f013a0d1453285790f3a4b9c45d82070f421ee40f093e9293a3a0464986311a69139623689a71a1909b607892dd134e093c27a87db05b2025c3a9834909ca257c4c989bb041217d411787e3114a09b2272c24f09ea0d14532809703c2027427284670199139627a8097086b1e94455987a870f0d2406640f1afb603c2131d7871a1903c613180f12f0e2c42078c34514ca03c4733806104c64e7c1cc8ad9012e2ac403c93e90bea4be47b086d71f35098e04b834514ca031407882630ea6399c0f080ff16ae5e1c61c8385ad9e05e2131cb2d01fe315a078c7db00f603141a28a65012e0b6407882ad26fa04a413189d51032093c3da84f525ce18bcb7c4263855a04a40c081ab90321ed4973880b1b3a05e20c0c9470656260a078c2f515d2324c2048c0e818b07dc1a28a650ed6025c2ad968500f61f6c17a92b528b2093c27a8e2d01e20ab4062818115d2024c4c94181825206ac4a3898312be07640c0831f0fa2268405286f52f5e2fa44e241ab88ce024ca4e8ab081e3399c3a897fb28fd031615680c512be264c1048fb6818b119c0789055018a04a4a4e8b7717fd03165748c69063e303a04bc7cd0ed602141c3809718aa098c4e980c51656076c54693e90cf2017c17a838519223504c2a945902521bcc35e81ab2e3e1eec9348876870f03145958d3902c61f3404b8c55010a098c4e981db151a47fc9f4867900be0bd4648812906722fdc04e8178870b025c62a80c51656) (ReplayFast.packedGroup 6 0x14a4c43433f8c021b142f890472aea28743138d970fc10c1e48c900d13f108be36681c50fb6062412a830702da08bc300836101e20aa41638d42845f07141838c2282db1b140e286cd25a206f40dc81d70fb606249fe82550d7217142f885af0f2e516c18589c9045e290c6a1852b02d908be4e4822f0a564ba219ac6cd038a1f6c0c482550d8a4b440de86b90f2e0c2c4e481b928b616bc9fe85c50be204842ba974f153608ba185c63d0fc10c1e13686c5038a1b3496881bb0372075c3ed818927fa095409886b90d9617142f890af09b2135c30583cb070219b4c3589c90f2e516c6c38307067e0c2c9a78a430a5605b40428a3b05ba292a185c9c915120cd417e830b23150cfe8959133081a44e219ad0fb0617128c1174307947e280c52e892325222862136c6c5038a1b3496881bb03721f6c0c493fd04aa04c499d86b90d9619f48be826d0d3203c416095790f2e516c18384d907963fba184ca9f00be2772183c2a91a860b1c5978cbf1a8a05843a983230dd643149d793f0858f137c276892d152a51ac51042c18d96171430590af03a509b636586cd22fa1b140e292d103761f6c12a85c504da182c85780f103a7074c270426d8c021b2c366917d038a1f6c9fe82550be201ec07887c5072219e46d68627094e55d4131d5e30202040c56f422f84fa05b449989f91542505c52e416d82da439a0e2c5c526aa062412d822f0cd607142e286c50c021cfc6cb8bdf2e9e5b74a5d82631dce157419f42638d9a3fba117c22f038a098c990818904b60714117812100ea1b3436583df0bca3fba131c6cd0d721b142e295790f2e4d547f7422f838a04c435c86c50b8a0dfcabc879726aa47620e2c1c50312096c03a81310d8a1b2c2e28e390c1603ecb9585e104c61bcc117905318f65d841639211080a188c1cb422f8d8a03ec098818904b607142e28e390c165cac13186f30bc21b2c03a86b90d9a22f48be822f04da14442698fc684db45f4af98edf1c6a35ba131c5e100ea1ae436286cd0d961c0433186992be6355c6e1837f04972d94712422f8d961b348be83ab077a45aa0e2c18904b601d40e28ef7062107162e281c50d8a38e4098826c838b04c4972908d272e0a9c92f413183121ae436286cd0d9617140e286012b7e19bcc358797045e092c12d8bdf0262516c0e1868b302904c63cc8b3502620b52125c6b90d9a1b14125981905a9092e35c86c50d9a2cd496881b928b508be35c86cd038a062430082a72b7d071636686b903121b142e2856b31360b540dd81c50d9a1714c4d860b23aa1b1407d8e570dea50b20e2d2d11c3a096a0c4c6b90d9a17140c4822f038a626c12882d5049e072c87a422f8c86092475841f9816e1f820e2c1890c0207140fc85c50cde61ac3218619309d07e63668601038a171435c81f90d8a0b441998249221219a470d41c58d721b1436685c51b2e1e5c12484d483131b1436686cb0b8a4c34128824f045e092cb36989b0c1603ecb9590f50bc207140de81cb243a1e3c13683110312414c72382010d324a0420282c683131b1436686cb117a062433182630a2a1c02136c2a71ced06268be858f03122c4a131cd991fd6452c20a915484971b2c128822f049e4c3435c86c50d9a171430081f904da098c0e281cb243a092c2e882c11b5a45f445e814b1e12393a160c6010b8a0484ba786c51b2e19a435c86cb0d9a391c15382011cca12146ab83cb23b109b6128822f2e021e14007826c85233c8c79082fd055909b636585c5107a0f7a131c6cd0d9617142f88d9f049a18fc32195790cda19bc99086131b5a45f456088bd029629f2117c0791a5a54e4016935131ae55e2114c6cd037e094c03341f98d26190c2ba41abac4a56140b34193813e11642fd418d8a1e51e400c83fa83031ab499d417984a20e9a0baca6514aa0c6c4f84169ad660482099c58b03f1026670a82d280db03c404b89d119c605d4036839f0132314c5458dd3112e0bcc390826d174e323c26e9214813304cc65c80991a6e05a4376817500da0e7c1cc889702fe025c0788ce30eb627440f3831927c6209440a8309298a09746478a8b059a2e9c02f8eaf1ba6111424984dd1e9638da04cc06d190e05d2036c1331972025c0788ce313a234fcac4882d0f4a2a2c0bc8133197234fc078968d19c62744ac48825102a544412e809910521ee40ba8097031a03e40368a8b24ba047c6478c0902520602036ccb92b12209c458806c831b338c4e89589104a2054a88825d104e22c43758097034a14ac1ae932881332a2c62980f119c627440998cb91a7e5a3448a89170132025a0c0c819174d0266ac4882b114e209c4588825102a20b43d2882910ca1bac3ad81e708ce5b84311987b0c9e1c44b3486830d021cbc314862b111202642d387d510d6225404788590fe608e41858307036206bc1488e17019a15e4a4492a31c9a131a0bcc1b108ce52245d34175812e2744078813319722ca40ba81790126314c6718ec1105a1f240b089d103ce063407f8a8a82f303c46718097026632e44e88b291d8220b43e48179032634fa0bcc0f119c6025c0998cb913a22ca4760882d0f9205840ba875f0d32548c295974d2c1904ce078813302f206047538d3e83032744671809728662ca20bcc133151603c44e88ce3012e3a9c69f81792fda2e9a0bcc62308ce)))) (q (q (ReplayFast.packedGroup 6 0x9ec8ae826d044e021409782fb2a6a0a02097c0830661009614890890b46404401290fb23164794146955905fa04bc06c8ef50fe21fbc8f38ee50e061ec4401881f0b9a197434e80db04ce0cb401082e322b90a468f290fb0c22462c018930d23ce4bd4384829126c20a1415282d085234c348f3803123ca43ec8c5901123c60a448ae802125fa16b406b912b0682498c37c90db05660becaab87eb0fb2380c7bd88c72536215a06bc709051e0bf43308ef51dca05fc06b4291a3ca462c98691e70e124bd487d861104da0a44168d12b058f19842194291a61a0b6401882a50df23a14a75927a84f7192480891e5231643ec308827b22ba09b414891e70c4a22743f48deb2aae44ac17d86f921120b0672f841523ba4744bcb88c6852309ec06a91d92e6a3b7431d9539037d09ee8c58257004209ec8f380a10b9a1b3436797350c0a0ebc1f386370c6a4d9c2ea9325187909ee8f290fb0c22462c80886490c4a22743f495592aae44ac17d86f9215a422472f91dc84db0a5414991e7261a4222122c9591aca2dfa01bc037246242a491a85cf048a43a438e8ad5227109166bb88350eee3612117c44f290108a61148421083e4602114cffb083a3fda04cc09905a107d6509832713fd07166c397bb04f506f60818da6831362bc9f48a0b05d22e0a0b6d1df0e76479c25690888157093c12b81bd0ed64b440dd816d302a02ac39a416d837a095c99d80d503121dac0b687db03e602ac2b581c5056206f43ed80ab0ed64b4406a966b0bc25cac2e481cf037635fc35941c5838a147c2e4966d1ced071677d8f83258102ae0de93fd03e61f6c0c480d502da17c43048593038a0cf428f976b049e07d426e80ab01e22c7c2eb91d91d465eac7c741f5837a07cc304876b01aa06249fe87db02da5fbc38d81f4838b07140de80d50c121dac9fe81f30fb606240b6822901e24cc424b42299b0e4cfc27e8488838b06f43b592d103724b9418b41bd84aa03540de86070c121b0436b818902da1dac127877905fe004c0e291d90a3617941ef41b7ac4e0dc40db41f5855603c20e2c8cd01e106f612a82f705ea1b5c0c480d502da06f40d388cd04ae03c20dec2550ad60bdc36b818901aa05b41a2825701e23ad4a4f81bd1df607140fa8fab04763e1a0fac5bf0e12198434488b510420cbc14882fd095a3d120e2cf5304763d320ded49f20fa0dc411d81b79fd20a6482e418981aa05b4bca87db27fa0624b4e98d283135e5412b876b25a206ec9fe87db0062172406a966b2e5617840fa80eb0d6505b60b682f7264105b699080d50ed608042e3928106ee0f5498040ab81562cf44a9904716b5051e0a38ad313ca0b8c5674147828e27ac16d89e6828f0ba416f8ae6826306dc3fd82448213188c2a393b681f70054008807681ab035430497610d720354304856b0b8a1b1432b85fd0ae61b341298bd1021208a41538b3481ab1b340c48131038a09549fe87db04da035407d8a0f149227dc4988a9d14460b742ed86991c862a7a07dc0d504da1b140e286cd25a206e43ed93fd04aa04c433e80fb028e0b941758c9915d6304434c9579193603c4a2d875318da05841918ed8828f1b1436692d103721f6c9fe82550cfa02146e88ab70d3255e45dd80f128b61d4c5bc92af02c20c8c9d740fb81aa09b436281c50d9a4b440dd87db03124ff412a81310d9617142f8860b01f642bc3728147010a37445b48b49175a15bc34c83390c5e1a945fd8bba828f15ac1728c8115d6325403284e906b903562e286cb0d9a071412a87db0d8a4b440de80d502da15ac0a3860b04da4c3411789b908fd08be2f0982682db071412a80f102da180406a826d0d8a071436692d1037a06e40eb87db03124ff412a81310d721b2c33e85f109da08bc160986b2af22f44335866f00f6189c18a964f08de399c156906322ce0a1c33342c189da17c43cb945b06160b044ae8b452c9d0b0627682e505822bbc49e946b157d0b06a478c891ad6319a117c67d010a0b941758aed193a16c46b5957928b631ba0b6c60101aa09b436281c50d9a4b440eb87db27fa095409886b90d9617142f8934f0d26290c2ba83612dba3914078852b0c4e273cab084ed02da021417585b082db55d4b278e6721320ab4143906281ab09b436281c50d9a4b440de81bb0fb6062412a81310d9617142f880d500ae01e4b5783870c02632c11780f1058205b41b082c6858307140c486cd04aa17c42e286c527fa1f6c96881d7037206f406a807901e21b2c098826d00ae5abc1c381bb319608bc19f8306845f24cc52582dd14761a642488aa11a86375454240d584da1b140e286cd25a206ec3ed818927fa0954098933b0d721b2c2f8822f06fa0e1c06a89f91496289416e820914763cdc34c8aa11a860c8c26b867514b903562f881890d9a071412a93fd01aa246448e862f1da103562f881890d9a071412a822f070e04c49fe826d06fa1b1496881bb0fb61b2c2e2846f01aa0e1450e8a1705ba285434c960501e20cd41608363058d0e1e04289fd12360e16317809d08de37221bec5f1060e0d76365930d26d108be13686cd031207149fe825502624cec2f8822f060e0d7404289fd208e246a1aec6cb04424c347e9433f8a8a180435c86c50b8a17c43ac948f0b0621fc432833f1242246c49682dd07da602448f8471125e) (ReplayFast.packedGroup 6 0x368c0028f13008a40c436590390046601c2579033117e407c01e8fd100d23f941528d88807b4e641528023083e3fc402290310d9640e4257903306d2601c36886bf1ca219c2011cff1008a40c43659039083e00147898023007a4e6414282a51fca016c4598839303e0e641d087351d0e407a02dc41f0b86553201ec41f1fe20014789802301d20da47e881bf044200f40a6883b0f22016c035414d9fe2001420f8369037e011481886cb20723c4c011981f00b70e641d087e7203d0116022930d207101160028f13083e170c6a884a9106e227c9cc805b054a3f92002c41f261a4f1c1c6811b20720a14152901f20623f941ce84a9000a628c15993ad1fa100ae015804481d3053481880e90d9e05460a6903101d21b2c81a8151083e0da47f88d2d079a3f442ec8223266622543ff8d2d1fa254e4ae5930d050a40047f28fbf1fba036415a82fd04cd03a60a8814d2062046c0a8814d206203a420f836905fe2f3400385ad022213f49a88257268a601c07840e9a06a107c81c815106d23fc46968fd1079a384c10688991fca20e46bb8fbf01d20a94a5143cd8732557c03e4151883e3c4c011836902a240e41e6903708fe40d4a3784851f7e0e3c81798070cbe10cc7194485883e35dc56a88351fca1ddc6c2871d1fa111fe1e6814d0dae40c2222c29920010f360a6903102a23c4c7f881491f7e0f3420f90390b864e6414282a520023f9433090371fba1c2425943cd883e0da4a378307079a00c420f83691722601ca9d80eb04da0a9475596ef24ae63a480043cda0723fc481a841f06d251bc2228fd1060e00c41f085ed00a61e1487686ad09fa13fc1c984c118160fcc2ae83cd20651116018820d251e3f920a8cf1302a23fc40a483b682a305343679030829b054481c814d1fe20284789814b2b6a3efa0a6c151207205341dbd30d1f7d05461db8ff102a23c4c0a68fbf1a5a3f447f8841f0952501c80f9001073a0a54c518fe5054a4e643b843b7883e19f426e8369206e0edc2228f1300be052c7df979507ce001cc428e8b20021c247474445883e0da45e68021278e39d21dbc4dd083e0da401083b71e264f1c7bb43b7a06e107c254814b1aa20edc7df8837106a5e5444f8777206a4a14219c7092001107e7579010845f024c117441d83ba603215bc09d0e622ff43fe82b711750c1e1839034880b009424f91a087f32e6c9dd43bb932a11ac2368c9887671d34ba1404ba9ca012a093c019002236a2092c125024e1df214fc9a912b60bb4493426babb213020c1c4b5093a42820a2c07506e241840db4075a20e0ab2021ca910085001e12c800700ea015cb1a825504a2051406a83b3080a0eec39a966b2cda60542ef85e12e9609ac3b497990a0a5cec754802503064d341fc426b84b2021429580570be258d4135802507f20edc5a28d6d172a2d245ce8b8907422bf4bbf4183a0a636e41d0818284d748fcc0a8369066a5a6c14f826b0da21d0494097e500261444245426b9cc65b5413543bb80ea015c12c8405076614ac003814504aa0b6436b97532bfa1b5c1dd440587660964003807500ae051406a82551dee1cd4b3585e1080a5e5436b86d31d7e5d4c998440586160da402b9635302a0fe41d0934d0442438a1fcc36920a63fb21d9c007028a370c4634145800e5cec2f7807500ae00941d9825104aa3bdc00382590b4a231c8ec823307f2109c202932d1b5e58545568ac313da2bfc58c85cb0c5e0514b31440586223e4c64f80211d5508ceb1a8ef704664b621fcc07500ae095477b800707f25aa499b96ca87f3015c11283070b42008438e8f9287670ecc012407580ea0094003973a80eb4afc1b48007005b00b4696807504aa2f34a0391c71fda01f42ce90528307481c24e920c800f0c2c00d825104aa58d477b8369000e231c8ec85ef1b5e107498681850622060c17e823300f600847f68c6507f20b4c1d196a2846700c40cc857d1d3e5e920c2c031265a03a4445400784a203e41b4801b0732231c8ec85ef083a001c81b8185106e227c11980d520720a646b48ebb205e5e5c0c14233a06e006c1b492c123b2231c05d83e707c240d49118f250b4242041128232830b40dc1b492c123b2231c01480f9080a0e641b68d771bea42046e3841f2061001e00d836925824764463802901f210141cc80bb084e06140418007012a48ac3cd883b06da35dc8428dc7083f3c9406a83e0883b443c2138fdc880b0da497a85c10b7a035491843fb81aa40e21fcc02106160da400d8fed2582089c11085a5228e16821f7c1112d010f56b3f94e08797447cb0143bd945e0ab21d5c89b055907ee12c95eb03f50e9e1fc83fb0b56341a1cbc07b1b5a0e1e1318c72870b13b4537437d844a36aa1bbcc7b063a31921b1cd1909da1a321aed15b0d5a0354a8d4341a85a1b6a059c0b328f6075219fc06109e50cd6019802486630fac28643158c4648ba168c2d122990c2e7578024860f3fc41138f1285a33dac11391a685834324b2c8f3904463e6a148d4fb10f2626a13dc76731b109b6c2897171035009680891e523160a448448025225609b416091e684db009489590fb23ca404406a82a723c654e47bd826d0ba61c74038801321b60bec92f85d9044a555c159927884db009489582a72a723dec06a91e30cde173414890890b46404487d918b23ca)) (q (ReplayFast.packedGroup 6 0x29e40bdc2eb010905c603993fd14f205763e08cd080e7057468e81710ab62c64a2c8d1702c6025c29c8a79020201ccbed86991d16334404286f51e020c6c657417182ba347453c807305b2025c17b86990305059e6688363082e165a0aeca7900e60b6404b815d1a3213b42a182f70d190576039815d2fb633420aeca7902960b640f1875706a620a440687b92f7a29e403982f3190604a416c84dd0d9e13ec56d8d1101f20572039c07314f21b3c0b38cd102f62c640b88c4082cf01cc26e817b1632310416c809704aa270453c8103073e347436792dd0156320c04281292b3a206468c87b51bf207044308d1730123442039c17b1632310453c816700e633440b8c18d02e234720c6c2d9012e156c0c1c7210a560d8a0b8c1e3012e1a1419394e7031a3462039c167012e310453c817b163209544e081712af601cc055988524721dac042850500be1a9c355973b2692379a0b8c097037a0e7c68e416794f206ac668825500f227040bd8b1903de025c620810303a641148eb967502e25ee40c181671e59074e0bd8b1914f206ac66881d304aa0e7c620817b1632347419092dd074a32ba0e9ca79012e3104081930d055906ae620817b163206ac19388971a3906ae0f1867d012e05ec58c82d9069620b4441818d1a3213b43ae83890fb9063604b8df90ab6345c68e85371d4105ee620817b064a33440428355049e2fb412a89c1065634743b28097020a05fc0c687272e5e29e49d9805f1e3e082417a8c82831b31040bd832b1a3a0c7c82a8cae8307025c27197551a2105ee04b8c41020a05fc6f8416780be02120abc1dd2a4e3c5c19484152615052e58c814b03c61d5c381834528460d4441680070a6a27020a5c1e30eae1c0c1a2942306a220b43e48b190296025c0a6c5512a25052e58c814b1a2e058c77680968297078c3ab8703068a508c1a8882711621084b26871527ee32ba09fc00704b2392c00d81f3023e460cb5089db04ba1c4c2298ec9102e45d208dc2eb1b5903a618b8311054e3a1206dcffb0c9a3fe206cc1290d42223c33282bc805b006c6dd95c28037006c016801b2935028669082c080e3401c75791930836469a037c14b055901ae1bf932b0e9500a68b6802880d313840e98a87027d016e0e48004802f016caa3801680b71db47d282592e5a476430498d8807b060c913403784a60c3a00bceb906ea4aaa002c001002e3abc0024017806e005c129923122ee095c8d4803d0b963e7476e9321004a53241dc8f151a9d00f600b80371d7200f4a9c96ac807b00dc00b8edc806f095c088801700b648c401f80251f3a0ee48d4860500d2438412b802123b2231c03582050b5600dc454803d113630f40cd83e107ce00e427e90be80d700fc8ec8017002209ea034c017007e174c00891d90d92636202dc03f004a01162138000805325649ea8964802f172454882530c12005c306973b037e2f5c2f1830f0802476200bc001001200fc002c4270049000601190371fba184480080071fe2107c00b805b000a3efc98690392f861c2414a859b1fca22bc45986f90fd220e417d8001303d0016003805b002e40047ee90371fe2107c00290350b7a03a4014829306da59749af8003106620dc817800b0fd2227c022945320720c8c2cd405b800a107c1b4839928de37ec03e4045a0023fc49868fbf05263f74003841f000a40d42de80e906d219d40348fe505fa036460e8b7526be0804183839928ba01f200bd0011fba40dc7f8841f008a19d402d930d1f7e12c425590332062005c7f28069854e472200bc6c720024c347df82930cda40dc30882fd01b201a43f487ff046e4c8c133823d20460acc15a850f28ae3f4400b938900de0872034c41f005240dc07487a901b605fc33685cd083e1034811850f2b0215940c684cb139e1c6202dc6111fe2107c00290350b7a40e425a8709052a3efc37c82c71fc9008e20f8023008a016c81c84b5071e3efa02dc41f261a1b3c7df84ab2061011620f8369205e601c24f83b6804700840029035083e3f748008023008a408c1da803d0e3a16ac2d986171fa20bfc7598f1305661e02022d037081a107a01ed3f7000e00841da871d074e0ffc0448d9f24b23904969873f02ae096a011c41f000a40d42de80e906d2008c81c80a1261a01c4a378fbf1fca0364146935e804740dc30881fd0042107c00290350b7a0d6cbe18fe50e3a4ae437c8fd1205e3efc2ec865f25c635a2002c0050d9a40e4bca8fbf088a107c00297951f7e1b3481c84b5004203a451940058046178c00280452809001678980d5207200f48178ff1000a3efc14b841f096a170c01185e30b9203a41b480cf008a4cec85392230ad2407cc1383a10006307c8ec850f2ed901167f880051f7e035481c82970046107c129903720021cd43848399201d008e1fd8fd1000a3efc7f8841f00b60acc022811b1e26008c80f8e6d3029011602d93bd083e03a47f880051f7e3f440228fe5052e170c01490311c1e3c4c63893c7205e09c4139934480b7107c7f880051f7e3f4414b805b1e260e3480f9001023640c41ce900f0e1240da02dc41f01d23fc40028fbf008a3f942e482211c1e00f4818902f00b6407c2f083cf02f5016e25a85c3074209940b34045852e377a01ecff1000a3efc20f85c32695008e11083a1035500167f8841f06d2) (q (ReplayFast.packedGroup 6 0x1c4984251800e24b2125c007124108de00389688467001c4cc4229800e2642110c00712810876003894c842b001c49f41fd800e24620fdc007127907ce003894a83db001c4a141dd800e265a0e7c00713bd0616003897482e3001c4924167800e26ba09fc007136504f60038948821b001c4a240bb800e253a05ac007136d021e003898680e7001c4b1402d800e24ba00dc9b1000f00b404381ed000e006c0b3807321a500b6043802d003636cc01f823323b101ce043855b03da00b400d876929765d4cbcc86d71bfe01cc2ca867281531ab46d84087805a00fc04380a931a502b68e190d50b76043a043c75f015a09540168007027a0be405a8a9905864ae439096111d1614ac1508739002600fc3bc988509ba02ec038810d0c9a021a05dc0a9005a0b6400d8aa914fe4144970843e816b006c0168255027a0be435682512c6a02a412c82d71b7602d405d969d0e6902ee016803f017502d6016801b0d9a1b3ca7c83e500e601a47c540ad80363bdc01680ad268d02a600d80b52e8202a46f78a0d297619cc03940a9816a5d0401680a90dae02ea054c01b299a02a4b4080b526ee5d0205dc01b00fa0f8403940b584aa02ea039c02d04b202d4039410d84b247fc6f840bb805a02ec12c810d297601ca086c0bb005a043409f8171004207ea0b8c00701760964224802d07de336a05dc00708be02ea09fc007003606ac1df8070821b3bac01640bba97602d608680bb016a00b412a800707de05c2086c13f021a02d40168255000e11343b497531bfe13741f7802d05b2001c12c8a7119f65714587413f800e02ec09f81710c46043401682d904b211345388cfd03c614ec3748157288a2c3c0c28c3682e31134681413f83e602d2086c02d016a0954003844d07de332205dc0b5005a09541f78007089a02d412c800727f25e842ad8b152e821374016825505b233ec67e8a7119920404218875b304212f461b8129195a59dc63e40b5800e072405a801b2eb22c5c53b8d09020200b412a944b05b2333cb2388290f7205c468788090eb63bdc128813d0176043209ec0210059043653b8101005a095466782d9187e0be42a7931f09ba53e412e829a817700b412a8c3b1f2602b457940b588c6001a056c6f515323a2a053c071044e06aa016c255005a02b405a80070036096422f80a708ba2a741cc86dd00ca3d7420c8ee2816b0954b9c802c815b09640038255005a117c053845d153a0e64086963e805b02ec056813f003658d477b8251005a4c847f6402d814e001c1bf813d1452391cbb486ad005a059c05a84bb2e96005439b873f31521eba0d1ce2725c20e5a09fc13f015a061405380070ace08a20c2c01b28c1059e00d9758827f02ec0c281a3027e059c01681ce827f029c09f41cfaeca5d2c34d98508347029c09e8006830b029c003813d027e059c303802d2ec9059e1288568827f001c12c8d9308c625c496240ad817604fc96b8dd30ebe029c003837f027a1ab40ee80ad070602d43cb83612d1504fe05d92d71ba6029c0038259072e118c33c410d85da493a05dc01b1dee58d405382590176414c9c698152b3600b42be82030e6a5d9409f40bb80363bdc12c80a702ce001c05d810d0ebe374c99b81850b920354b958501039d061692a8eab15e5043600d8ef72c6a09640538167000e061492a810d193e03a461d418581760964b3585e12e76029c00d8501049502ee0538007030a02ec8aa84211fd50616355801b1dee58d412c80a702ce001c6e99337030a0354b35966d215e157c3904185a4aa58e457940bb80363bdcb1a80bb021b07b496c857d034606145ec40bb80363bdc00382590e26327c61d80ad0716516c13b82030b69029ea5d973b014d021e00d80bb00e206ac86a80872329029ea5d87db0036533405480a71fda0434829938d0402502a086cfed003652ecb1a81f30fb6001c12c8343302a043422f897083e7006cb4041dd803658d416a415d82ba2b120e9c2af023901e600d8078830345542138fea80cf060403341ab9ee606ac7b541c187320dcc8d941ab88423c320c6cccf08ca26a2045c08b225a44a41d68f4c83070784530417b80f60ef20b8c4e32681052e53c8073029631040bd8cd127fa05c20bdc17b1a3a025c0a58c410d0a29e40b3807305d20c9ca148d1122ae057606a8ed6829705ec68e807302ce1f6c6688a79012e15340a581f1030619f434a869b02ba1c14657816f28b616d40c68c83059e582410a95d12709063653c81e302f634743ab8353105221940b380972f7a137427d8d1120e6602468b415d94f201cc0b387db02b9060e53c807302ce1f6c668817b1a3a1d5c04b8ac51a22138c09587c101c603e419e973b09123cca0bdca7902ce01cc04b855b163204040bd8cd103061a645628d110256138cae08d17162a058c43187c101c5060e0bd8cd102ce156c53c807318820ba433c417b94f2059c2ad80732fb631040b8c17b0cf1059e0b88d1900e6025c53c84ed22fa39ac0b381830cf2063468e80ab2c71063603981711a3229e40b381830cf22c6404b87552b524e4419181292531060e03993fc82cf05c404b8d1914f213b40b3417194f2057468c8a7900e61dac0b88d1d02f6310434c80ab303505c653c809702e22c64080854503ca111c43e92df26da32bc0c18c4105e2320c17280848307) (ReplayFast.packedGroup 6 0x5a4b9493c506623112077c699112e2b640b183a9185612a404b93e5105a1f24a91809907521a6429596d10c265c7c1d9409987521a6444b87170dea026456c84a9183a30ac18d80ef18a6135c03d8a33012e0ab43ad841d105a1f243d280ff030e5b4461c846d00c2032207fc31b02c2548a077c3a90d320264615889715b21bd460e831b0de63144254873f0a66382c04b96fd01dd026604c8815104a1bd41d48699112e135c06f85cf012e14f49f140998d2e4b6c37886f30dea1c5c372873d07521a6444b875f069e15ac03d85cf0a7a0ab407f8529152e097414484d70bbe124c36680988927124c36785910376183498245dfabae2912249c73d2ba65cec7fe43a984ae03c21a7c6f30dea1b9434c889700f6173c29e82ad09a603fc54b8289069e453423784d7012d0d3e44b86f50d32173c29e875d2bfe01ec15686e50de603fc54b8289069e20b444184d30af61a5c96d87170e7e1b34bfe8097075211bc249860d219e041a2e7c07b0bbd03fe52a80ff15e915ae6718b2900f6316c54543a9868a512c1d4853d86320c9457a43a98eb201c41d485850c9a46ea1d4c759075211bc29e8529191a14cc574453d95ea5e6c65b45298dfa531459344d7ad661812263c319064a27a2077c699112e2b642638c3901de307418d98dd2c7903be34c8c3901de025cc6e86f50d32241c48284a90d26387c27a8cc70a2503be37a869909521a4c34b83450ebe4d9c371874b0d56313c07b80ee883b2b6420e8c1c87b34d246ee42bb89da0aea1d8d1210891074e01881d282af14f40ab422f83b608ba0c1c1e703050e3e002825a865f155ca3b432d87b23ed20ffc1ff1bb5098635082608577077c78542b58d6a3412155c4631e350a2e16c8a2884d343dc155424185da38da11ad37f0e8d05060308140841b16ac29440cf95e20ec414c965480cf4b845ca404980023e7400f8049261a48d4010803f25fa00948d485ad0b9e498489c8661051e4bfc24e838f2449012698680310566019c874820d22ee1de401f92fd24622f3c0248f9d0b9e043a033cd2d261a48d40188f9d00ce45dc3bc92fd00420b24161803f246216a489c80252352033c330828f0d1e48bc0cc807a80cf4dfc000910f01060acc9869235000a44e4145866100ce35c412d823d2352492493a823480cf44e400082d9000a1cd403391a9015608f4887887905fa4cbc3f7880304d20acc632420da46a000416c8005040e0ad49bf9139051646a410685f123aa443c92482fd100249cc40e932f047a090412d850b068a600c197832d16c23e9c636870d2b19083691a9231041a0e64185807907723e7215ac2b526fe44e215cd27f261d04c619d82b9057604c2234c56b08d2135a30cc4d30559059e23981668c2f119c1ad46139872025c2548c452d7a30aa252c4a520fd1836108825a8c1742c4680460988de6014b6b45d5a1a206c4a6c44d788d60872025c78500950b7e26b85d505d20b7c11446078c86096a26dd67509b517ee9e3860c8b6f53942db403d807a00922f7c33b013a1f3a29cca7b099b2e6402f834a82eb143c71794f70b6613346ec80890332576203ac17500ea3f04795931715e505d62f78dab15e605d4030853882f730ec0bd45ed8492096a165c2cb0f0d177e540843f0559175e230845f0519001e0039370831b001c0c64029800e00a21fcc00707f1062e003818a853f001c14f4193800e064a122c00704890c2600383088bab001c78c40b9800e02e22e8c0071df5031600380c481e3001c07843d3800e0f4a036c00700d904ce00381328b97001c3924391800e0e421cfc007073d0ea600383a88b8f001caa243bb800e0eea2e2c0071e85142e003850a8b87001c6f445bf800e50aa23dc00708f516f60038d828183001c06045b1800e28021a4c007069103b600380ec81bf001c06f45a7800e43d210dc0070435168e00393788b43001c9bd459d800e4f3a2cdc00726b9156600385588b33001c4464595800e563a2c9c0070ca5163e00395f68afb001cb164575800e2be22b9c0071a9115c600392f08adf001c7ff456b800e5de22b4c00727c1157e0038d7a83a3001c0e84483800e120a2a7c007212114e6003946684fb001c13e451d800e39ea28dc0071f611446003916c8a1b001c8354507800e405a27cc0070f6513ce00388c089d3001c4e544e5800e271a270c0071899136600397a889af001c66f44d5800e49f2269c0071ccd132e003982c898f001c6c844bd800e4c0a25dc007290912d60038d7884b7001c12d44b3800e24aa258c007126512be00388d2895b001c46844a9800e260a253c00712f5128e003898c892f001c4be4491800e25fa245c00713091216003898888ff001c48f4453800e2582224c00712a1111600389528867001c4aa4431800e24da20fc00712b1105e00389a487f7001c4c743ef800e268a1e6c00713350efe003899c877b001c4ab43b7800e248a1dac00712710e86003896c873b001c4b5438d800e25da1c5c00712dd0e2600389728707001c4cf4373800e24a21b1c00713550d86003893486b7001c4d4434b800e270a1a1c00712b50c3e0038926860f001c4df42cf800e251a163c00712bd0b0600389ac8543001c4eb429b800e26d214ac00713010a36003898a84e3001c4b24267800e246a132c00712390966003893a84ab))))) (q (q (q (ReplayFast.packedGroup 6 0x387c542409983b61a4c34b804126ce273cacb80450a56026454e8581110249a4117409983b6021c18f8017020a0c94349869700824d9c4e79597008a1a6444b807b0c86189c29580ff0132288c3ac89fd2b5a03dcaba40998a561a4c34b80410c86021c19281db26ce273cacb831f01fe01143138717002e026452d8a0f01964bac52482f530220d62065c0170a56010431380450d261a5c9b389cf2b2e026404381db141e027c082867d0126032c3d0879d0f4a2174973884b115612e47348437081a089432740f7844a089c6d686cf05ea179c7e94099813e076c07b4087808a1a4c34b804126ce190c4e786270a56005c34c8897010e279423f8a3b142a28c40ed809d08b6026451c80f78eb255d4c3a891329ba50f442885b92b25026623f8555146e08bc9da9648810f1a4c34b804126ce190c4e78699112e021c12c8ae1157a2b5c0f0845b01322b7c2aa8add07d6086c6df40998d32225c12c852b0131021e0228699112e01ec349869700824d9c32189cf0c4e14ac00b867d0202076407b828d052a0e740528087189612142c0875910f6216c42583692be210da043c2950aaa40ac04384e107d6426a07bc1d9002e0404349869700824d9c32189cf0a561a6407b8555028e02741318c4902c6138404993a9031d098e34c80170202155438b852b10ea08bc3cf92df031e057c0b08317184103de0ec80450d261a5c02093670c86273c2958699189603dc62f8bcb0b0202744409269032f521c04240f780821a5c34989cf0d324d9c62580170202190c313852b032e2d6c07b89bd1861065e08081698eb2024c2ea40f797922fcc5ad949d291230443ce82f525ce0d6445d81bb040e6052022c6930d2e01049b38643139e005c34c889709ba011407b8c4b02d213b4242826318be2f245ad89bd293a30c46088187815645e20b4c0450d2e1a4c020869926ce03dc3218017112e279423f8a3b14722854a6e89fe81ef0114349869700824d9c4e78699112e155407b89e508fe28ec5188289146d03de26e92f901ed051e5e38875178503de02284dd0d261a5c0209367139e1a6444b814702d209645708ad701ee12320b4c01709c6051c349869700824d9c02286990aaa13743a281010636065c0b4848b030e129a0cbc6970d26273c3a28699188e306c0c3d45116b2221413f929482d308bc43a879d18b231744258c1728a1051e2aa80450d2e1a4c02089cf0d32225c5408c2f18522b4c43a84968243298c0b8887514d103fe53581711436236446d8a4f0eb205a2022c04500d71a4c34b806b008103de16c835d028d01ae9b38606808b1374349869700824d9c3218745002e225c022965f01fe01ac2f2988280d71a4c34b804126ce01144e788972cbe112c96a830a808b137497c8699112e01ec00b810500821a4c34b9367139e139485480450615010638b80170d32225c3af85050d7a1d34355806b0fb601ec07b917d1b5a010408280fe81ef1c5c35e806b0fb61d7c28286ab0e96005c34c889701ee010407f831f030e0aa416e8b6281ef1a6444b806b00f61d7c38b86bd04ae1f6c3a6874b002e1a4c07b812113ca2b3c12782e50f0503de149828701ed048635e87db0e9a074409081012145048623f8a3b1472093cbfa8a1481ff2cbc26f84ed13e503deab090628133086cc3a406b8e2e1d7c34c818701321c5c3af85050d5604843a686bd002e1a6444b8a5901ee29fc26f806b22f903de34c87170ebe14143558099112e296407b81210e9a1af400b85552d7601ac8be8dad0722138c24a89e501263fca07bc699112e01ea04cc7170ebe1414355874d0d7a1d2c00b8699112e026418c8325030e2bdc57282db22fa138c26340998e2e1d7c28286ab0e9a1af43a580170d261a6444b81872ac2329403d8e2715020a1c0a39063063e138c527401781ee1a6404c80ff0ebe048435e874b002e225c0cb8c1907225ff48a68467012d065e0c3853c81ef02643af80ff0d7a1d2c1d48699112e03dc71340ff81321d7c07f852b0e3d03fe1d486930d2e190c9b3809709ea273c07f82cf032e2c8403697f50b41065e16780ff07521a4c34b864326ce025c27a89cf032e0b0466a81db013a116c1a780cb227e1e740b081631096328c67093d10aaa33021a7c3a9032e0b0404982ce832f03fc34c8897032e0cc603d8618832f0b3c07f86930d2e4d9c04b93e5105a1d6c4e7801701264b3c0cb85be859f03fc1d486930d2e4d9c04b89cf112e0b3c5818b1d0ad2079c3ad8351296e20b4429841527a103fe349869726ce025c4e780170752225c07f82cf16062c7424682e913e105a693f858481ff0ea434986970c864d9c04b84f50d32273c00b8897064a243421f890f0582335422d816901fe01b20b4c2c128b20a24670401781320ea434986970d32225c3af8ad9095230ac00b831b183a061c4e79367188a025c38f852b02d2516462882899cc208ba0c3c74b218d05a66298907120a12a44e7864326ce312c27a809701ff49fc9f3401787521a64615889715b2005c62980ff1082025a07fc6930d2e03be9b381692ff9005e34c889715b20ea40778c510aaa005c615809727ca20b43d28a330952119c6b080612da230e200bc6991466225c03d84a915b20264349869726ce1af43a680171d8903be1d48699185612a444b8ad90d261a5c28180ef26ce) (ReplayFast.packedGroup 6 0xde54882530bf617247578253037e178c2008036824b152429741218136033208dc2cb0499043617c8603176609e49b341079f664a9207fc76d0cb503de51e84a300be2d7a079c079117903c60d5807122a246f4156836f235903be7f688bd06ea22f401795471e09034e51a83e0819713bcbc040a58f421e7440692e71b3902665fc877f1c0604943ef407586f2526201ac099092e00d4619807508b628b404f8b5329121e94455862d0ea647ea03ac0351866125c2338c2900ea029443784ff134e30b45168c2b150201ec27190a2814b02642b98c310a8e00d46198623079619f424b93b70b7617c4c32888124d221fc43287b92f9618ac314872f145a1d6403a890112062d4c02f926f2912023c04881b30136029461684fd0ef65a4c17c40a589ce0554ac384c28133008c61a4075984e00d461980750bea2d4a03ac497184e28b401a8c33004630d43a98075108e229ca908bc1092e0184a728379185613bc1e24075892e309c03080351866008c61a87531102484c6188075006a30cc24b8023186a188c3b48e490c9e2b4c4528dcf108a30ac26e83c6806b125c04c8035184d026624b97d31852113c00240878126000203acc33186a125c2338a2d00ea2f0404e987b11561e94a448b5280eb01d46198c350c46125c61984671b3e2d4c5168d2d0a4501d624b8c33185e30a4711884b114201d47298c3480eb125c6178c331852388c425887b108630c442a87a70ab608bc569406b8c4614ec2164049813e3052022c221161211ac22c846f15fe2c04be98b0a8083025c307806c806b118400240238026008c01a8d8f25ae3aac055817904b500ee1a481aa806b0084011ceaf007600d40098e8b2d3a3a141aa8d712da60e8c37887210ebe615409d80410076095c01a80f100263a2cb4e96d327820e8c43384ff0e42008c02281d1007a13e46d540238082004c01a969d007635c447f825701e23a2cb6993c10746219c27f8e8503a200f4abd84ff03a2015c0788d7109ba093c3c182170062008c8868049219e43ac06b8f50808300d4009969d007635c447f825701e23a2cb6993c10e42051424c98c8807700d40098e8b0bfe004c01a8e8b2d3a3a141d1886702220be427f96d327821c84b0880451d5e01ac1f085a904b60b6426e852b25de169c01d949300ea3d040db841b008101d6b9981d1007901ae009825b006a3a2cb4e8e8505f21bd4b08875f22221fb4a9a8738808b004c01a969d0746219c27f92f2808306dc6ca84191fcd00d601a8013073e4bca01ac0130e423a2c37880790dde1bd4b08839f00f600d4bf79885217a02ac6e1825b05f21cd4b75812704d259e41a48daa806b004cb08803508aa5ff201ac4fb00263a2c9e0872100f25cec37a839f006a1b5c022804104b5011627d80131d164f0439080350dae5704378858b00f25cec1cf807b07461d7c0628d711e5623fc09d960b0ba1010603d824f1d9e01d4a729552806b004c7458e8502f2142a00bd5970896312c62d924a80271a5c34c82050ebe01040088013006a00c400b86bb0e3e1bcc3d780f2802f010400b875f0e3e5ed4247903e80831a4c34b80ef0082005c34c889700f60ab4b188107008a0c2c1b484ab01aa10148d1847b0d9e0b42022c07b055a119c2694041808a1a5c349804126ce190c07b825a808b021c04c80450d32225c03d8041014a01ac349869726ce273c44b83d3002e040c295867d01962adc55780850b7a034c3ac840d10b5032e00b81030d2e0bac02f8dad0d9e0bfc796406b80d6029404386930d2e01049b389cf063e03fc0658cb281ff021c18f804100d6029404c889707a60114295810d01fe02940208045010e0264035831f021a027408d80cb16f1043634986970c86273c0868bf31692046ea4494351de5043600b81030d261a5c9b386430a56032c0b48bdc81ff02742c0888124d2024cbf340a58132021c02286930d2e01049b38643139e189c29580170d32225c33e80ff014a088422581f301830ba446440a587a6040c192813f0536492c060838b06c61d642c08efd014a21fc43d822910a221744258379096e10dc23883e9283e38fc082c167003503fe04386930d2e01044e7889701fe043418f80cb070503fe04c889707a6021c00b8103008a1a6403d86930d2e01049b38643139e189c29580cb020a0cdc18f844b043a0ed40f980ff0b0202943ac8301110e214474e8bf906f204f40fd82f51cfd04161f78215082e1d6422b8efd07f60bd408d83bc81ff0f4c22583b5048607ca065c6930d32144c99b82f530b5026604380450d261a5c02093670c86273c313852b002e1a6444b867d0132134c0fe826506e612c4192831f014a05c41db80cb2b2e09542c985810eb250f443d885b1096103421b40cb86e61a6444b84d300f615543ed9097005a1b3c5a04099810e1a4c34b804126ce273c00b80990aaa16c40658325020a048407bd1610fb5032e349869726ce190c4e787450a56005c34c889713f2278c4f789f51c1a59241f589e9109a5ac45ac8873040e144c99b815f0386142416a84730d9e4a944f94099808a1a4c34b804126ce190c4e786270a56225cacb809913ee27e44f189ef03d216043ac98751226411c04e8851289e007c94385b92879026604380450d261a5c02093670c86273c18f80991506237446f8a1d14a6)) (q (ReplayFast.packedGroup 6 0x216c21382bb291a089c6de43a3850203dcbfa81d081ef0e8c011824f006a0a040ef81d103ee1514b938887105e05fc1ed8e0b1bfa087c07b8eda87b700d46fe84a287af017c76d43a3873a2cf41d1805f14290e8e0e882810a8a0e7476d8a148243016409042d5888e13b4a1b41d183a20e8c01a828d07ae027412782d487af0a0401182570eaa0a2414681e9032e49a444087dd012d0f4609480a487470a24140809709da576c042439789da025a1c1c05700f10d2e23984be865b11f4419836d08ee11d499342b78bf2239c47494ac85030cb414082d9056d0cb61408b5b0bb6008c055976b008e35c2140c281090a2d6c19681f706160e5c01a83a3050207dc2428b5b07060d2c7ce43a39472017c2138e96872f0a0424281f71472093c1d14383865a0a040fb848516b60e0c51c839707472f24a4e82f518210e5e127838382220cb21a5c05f14710ade01a82b714710cb651c839727fa00d415bc48516b65dec02f80ee83ef119c25481f70046128a0fbc1f703a213fc4d3847f09a601ec1c1862310de42dc271848a83ef001424840c5818a1f6a0e6c5d10656168a062d7872e764be4361802305ee1b3c3d180c503ee1dbc0e6832f04eb47646c087ae839b01ec2b291d90a1e07320a7c14f00f1073613a9085004a10843e9419d8aae48ba098c62f013a0cec09882b6829f501c02b8eaf00860f7202bc05707b6053a02bc34b033a0f6c02b814f9a5a073202bc32d00560f4402b838f29ca0f5c0128001004e0f6c1cc84fd01f647642d29679029e028c3a6908502ce167c6e3432d87ae231a02bc3d707320e8c46387030002009402b802b084e36bc009832d02ce403a234c7652fba1f6cb4543a387ae231c01587db0ace39bc822434b89fe0dba17dd4e5071d028e2879581090e16cc05141af888605a20c5c18b0ae1056611e816881e729ec079846908ba346cb6c80f38a7211ac17d82f31886117468d87690696052c0ac8cd3307220b43e480f309ba4e74ba18b1b187614ac3a781af299d0bee1a5814b02b2334cc1c882d0f4a078429c837b1a062e6441292e71052203464281291b3a42c45f7415981e6137422e92f91a3503ce26680f302b232c426683a305ee2f3417d845d1a3607dc6af9335006636046d5967929d50bee26683a305ee310c1a5814b1636629c3da92e7049e2fbc5cc809d1c0a0bd4642415988d60e8c17b8bcd1a1a310c23583a3099a040c0ac87b510160bd462182fb099a117468d8c8504be579c68984fb038a3d4a1d1c4cd0696052c669875b07460d4a235c4cd01e5117629c845d14f6052c1a5846f03d2356ca0a860910fe06cc3dc81551a1a04040818b1b2dde310a22ec45d08d3287c5cc445d8696052c2378cd31ab6165a22cc7590d6d0d4e0f1835310521ee4c2f93c288af53940b44005800a175a00bc005002d065e002819688ab00142f64041800a0102227c0050b6d112e002860a829700140a54007800a001a1fcc00507f1062e002818a887f00146f040c5800a031204bc005012d01b6002806c886f001433c4085800a021220ec0050b8d0eee00283ba883700142854419800a47fa20bc0051d8d10560028dcc882300142d8417d800a05f2076c00501d9103600285a688170014b354405800a1cd2201c0052c451006002859c87fb00142cd43ef800a58ea1f5c0050af90f4e0028574878f00142b743c5800a11a21dac0050abd074600281d087670014acb43a7800a2ce21d1c00509050e4e00298e287230014274438b800a13921c1c00509c10dd600295ea86df001425e4359800a3a4a1a8c0052cd90d3e0028d42863f0014654431b800a325a18cc00509610bfe0028ae085b7001420b42d7800a297216ac00517950b3e0028a248597001466d42c5800a2a12159c00517e90aa60028b368543001454e429b800a300214bc00505410a56002829a851b0014146421d800a0872149c00516150a260028a3a850f001463c4281800a317a13fc00519e909ee0028a9284f300145254269800a27e2131c00519e1077600281dc839f00140e74185800a061212dc00518dd095e0028c6284a700146014243800a2b2a117c00515d9086e0028910842f00145364215800a33aa102c0051675076e0028aa083b3001467c41bf800a351a0c7c0051a9506360028c9c82f300146034169800a096a0b3cdc71b5e0a5c7f64147800a59b42bb413b800a02ac12d4127a19645fc7fb86f72301043e1008203081616d2086cfd9060d041e5c48a050282107a02dd0d92d06439201bc66900465bfa00ccfcf1fae10347e64005800a00647578402803300dcbe980790032041c02d8e87020e0b1401b4107ae6e00da00cc0370c720064b9a40ff883e01940b8401984ae00dc32c825317ae008401b86392fa60be408685fd0d821b5c30181070822004400a80192a7a538a056c18d08ba118409f405b9b8606fa01bc0370042016c12980ad07fa004400a85dc815b16bc2d58dec80b7095c01b8021074e016c00883fd0df657a417c87670aee1e2c3d5940e80b700dc010805b074e00fc2e99361040a2f3c2d485ab0b5a0ff400a801904ae4fdc3b082f905021d9c15986ad281e0b5c1c984992cea226c0d580711cfa02b40878fcb084e433202dc2ff0b5603ec1fe40379d5e049c01b81bf0c763a1c1f080ff00b5049e01b80fb04f5) (q (ReplayFast.packedGroup 6 0x4b94151416b940a008c5c686e916fe091403c84ef0caa2e1427d8f98820f02140b58b7f083e008c5c68379010a11bc3ac857b140a091403c810709e2484c19f82d910fe03e442283c31cc613247cb849f170505ae5bf841f08de1d64502919b013a53945a1415787020bea0a6c46f05b22324295872129e5052616082212b7608a2035c51f00d504666b882a72ed501ae19e80048027004c2b340398292175201ac5351156230c9ef402da8fa01aa00ac035002a095408c802c802b00e400a802306c2568c016c039005a00540fe815702e1050e1fc93d4823300e401684b300460d8437483190ea600540fe816304fa0d943e58251000a093c18c82650c5e046400a81fd01561dac20082671ab20c3c2fa8520823300e4016801503fa14fc01a40398232031401c831908c6095208cc14d00460d8400a81fd02e237f441388b10652046418c40398632008c1b0803904ca00540fe814304aa03140b883290c4638f20a1c31900460d8400a81fd04fa053406ccdf710fa22c496f887b102a152c37583230f8638049b693290bd6001201cc03501b200e412a8143029b4fdc1db4143802a07f419184b3063203140b880df1e61036618c80d908be0c3a06cc03904aa00540fe83190822188c2a986451482093c0b880df065251243b486e50f12367a01cc31908c600540fe8db5049e05c200ac03901b2050c0118361002a00140b8832702d500e601183610286036401c414380460d8418c80d904aa1d6412792dd04ca099c125862f0c46118c0d687f481b30314259802306c200540028171064e03640a1814d0d0a06a40168537069a0b6476182de8353155c01183611d6e053206cc02306c21bac1db86e9005a0cbc06c416b82d612ca00ac015006b008c1b04015adde005412a85470632188c0b8803510fa22c4be283b701b3050c25940158632008c1b086232dde1da4259814d0a9a00540a186ab09f60edc6e7823f005a230c06c882308e25024baa884f07d204543a4414d8632188c1288143076e00540a683190a9a08fc46188230ada0674016416b863209542a181a8828700540b8831902d64fdc0168537028609540d4d3d526b60ecc1fc96db0a9d050e0b783170dca013c002868502860d320b5c01502e20c64132862f0072188c2a693f7005a384498980d906e6117c239830f10de09420a6c31908be269c18740398632099431782550b325f2a00ac17106320c9c18e8005076e005412a85990a8600e41d98373119218b416c90e70be203de0b780e8807305c418e83b7064e00140b48db7216100560b8831d076e0c9c002831903e2188c0278265002a4e146fc816b022a00b4a768e1106e500561938005063a0edc027826503e20c741db83190c4605bca2d8327000a37e40168e1106e603dc00a803907fe110207bc1f1270a57441528e3a809f07c40b793f706220c5c6db80f50e7a1cfc8a185f7049a013c3c28ac7054a136a06cc3190ea606a40b84035863209542cc9864800b001401a80c501b10016002814d0eb603dc0e881c7068a008cb6097ed1e5d001641687a5068a008c0e3814d01ee07dc0e880051e5e017c17680ef1ac2044457181df8c463e72002c82d01ee05340fb81c7000a036401181df15c634ecc3441df800a036427f876901ee05340fb81e70c463ca4295858c829b07440e380f70046095c17f832903be20b43e48093029a025a0efc02304ae071c17f83290eae5b0407b41d1804628f414481c701ee50cc4f241c781b2269c002c00500462d7c0e3800501ee0744a198aa483a300145ab81c703a203dc0fb80050046079c1a289ff09de3cc47838143296107460028b54838f0214002c0f70046071c12b814b0eae018c002828905da0d4c2778096838f07440fb80f70eb617449e181b30046077c21f8417080613bc0e341df80f217440fb8f9c83a30bb40fb80230ba201e421f8f9c81ef0364062803508fe0a3422282ed01ee07dc01184a30c4645da07bc0f701b207444d3825883a312a406c80c5006a11fc0f1828d03ee008c25183291e6103de16c80d90046128c062803508fe12440f1828d03ee11142fa86231159036606c84a901ee05a406c83a881ef03dc0118c6081ef0744140930f110e20bc12780353072382c01180d901ee050cc154131a6560354bf740f78e16036607b80d9006a04c40e881f70502008c0ef84a311924f5418e8143094d077e098828103a207dc06c803503d65c9c443882f3072382c07b8023028652c41768a5e82870b64a75837f0e661cfc01b82351d0a59d49728405302903de098828103a207dc06c803503d65c9c443882f01ee09647058023043e5fb455240d981b203dc0a1824f1579050e127813101b20744140839d142a4c3c276888124d22cf414081d10eb207dc02f948903664ff416c94388263150414040d98502150411e80d902d104beb93887b25ce221c31793b921ce1d644899875289e4c5445d812f06020c0c2f7813102860bbc4098e0281b3074431780f70502008c06c84a308fe0794be540d983a218bc19d82810eb207dc0f4930f30ea513c43f887b2aea4ee440692e70b724c5445d86110bb22a949fe92dd05b227fc2e182b701b22d3a07bc0230502151407b81d10c5e077c0fb97271102229c43e92df02fe1d641d184a300f611fc269844530ee194427682ad0e12) (ReplayFast.packedGroup 6 0x20542f982c10cfe22243ea8793100e0254005807f0102020c5fc84790619003611e801f06b207a402f8059018602f42c3887b110220544538a6f042e236446d93f7149e0cdc37586232f96023c32791650c5218ac2f98a650cfe1f543f9800d047205943bf80dd061901de03a8359002202fc05b80fd03d256b40b480770216041c0ec82cb078e55c443f88810f7249a406681b308860fcc1f8821723c205540ad800501f20b641729675050e446cacd810e820f01d407e846f2dae220493480c900ee0c2c213810682170a4c022810b161903f605a80bf002201d407e8295078e042e3118107a456015c7ce40fd852a02b41ad85f50c46151cb2140b7816e03d605a829502fe01d495d93f709e502de03a83c700ea0d6406f4075802202fc03a813f016e333c13f802319ee17d403180fc816f004405b802319ed02de008827f017e01d408384d9027e336404f810b099629ac02f948929321e843cf83790f724b7c0368551016e04049b68ce9194e632cbae93f7038603d4188410b899604fc27e8a6b00da33a402f9489286a02da083c07502fe004413f813f020e008c67b9713006b1d4c23386230aa600d2083c011027e02fc083805f14d5041e0088075099604fc05f806d14d604040838c771b2604a40a987b525ce202c6ce90b117cd041e0118cf7020e04dc67441078202154426580b70f6a1edc430887125be1cac9b68cef2b56329a07ec467032901d6008813f017e29ac02f807509ba041c09280fd01de042c6c940fd804203f2092c0111612041c03a827f027e29ac0f080bf00be136466c92c929321e841bc87b908266334c658d9302461c8a07ec10700ea004413f813f14d6078405f805f2f1a03bc17c80fd09b23364a4c8379319a104a07ec01114d604fc05f805f2f1a03bc17c81111612008c07e816882175a4c209410780ea00445358ccf09de01b207ec1ab166205bc07e4075802204fc53580bf00be01d403bc01100f202b475792c080eb00445848023027e02fc535805f00ea5e34077811105f206ac598816f00ee05a407ec3110586367a03bc13f03c209fc26c8cd9259252643d083790f7263349ff8ce880eb004409f8a6b03c202fc02f827f00ea01dc26c8cd9259252643d083790f720554091812b319633a203bc011161203f408a810700ae044403b96051481041e07e8011004633dc09f80bf14d6017c083930d1ed9041e008813f017e29ac02f81ab1612044c0118cf704fe03fc01081d3054a03bc7428f591b2656bc65382fd0c463d2207fc3cf08ad03f60088a6b027e02fc02f806d01fa042c01080ee81fb01d4008802319ee09fc27e8623216d01d60088b0914d604fc05f805f00da078413f80f901fa59d4bb498cb09b201d466c40fd81f200446748107118622ac4078a6b02560a14011813f03c202fc02f80fd02164ffc07787b502220bcc43081ab18ee03fca20851707d9042e0088b09027e02fc535805f1b2659d408f8489029e0a9c921410780222c240118cf7027e29ac0f080bf00be09fc3de87a510464ffc1bd82d91b263364b3a96a12236566c653806d0ada33bc0b4844307e60fc408740ff99ee1bac13f8753027e56c423386230ca21c3c3978ee881bf07a4092401181be004405f80ff06b6017c53040ff817e018c07f40df8046004405f80df026a17d407986230216041a09ac01101be042c09a802302e20d6c07981830c46067c3278aff11561e944118ccb019203342a6840f03624fcc0ce8ccc82e304d41b5801101be042c0118171008605f47ce4171802201e40088170833f042c0cac6231c9105c606f810b1f3504d606f80110616042e22f861681bf025c008814b052a11841b5830a810f4fd41f481ae8093010c1ef40118022269c01185652da10046024886f010e00443b486ab1d5e2f148ec40878092057401087790ba644ea024c10b004602fc0248295042e0a4c0ec821500be024c2a980970202138c0ca93f7063d01260858023009202d45868467010d02de095810109c60552024c1710ed2042c06f84ff017e05a4024813506c602dc322858d148232ac28a8789081904d611085530c461d4c226862d0ca2228c45897d727ee0f32024c62300be119c0248b052456138c581404988ce188c3a98093026a154c6b080490f3e1e9442488ab085a19441f4862719564fdc65041718ed2042c06f8023002a29bc4f58093026a05a40248a4f14c61bfc3228d9f14821e22085c1f10aae067a05fc41f010a008c5c684670c4605c420f8a0503c2021406380bf1712008c5c68623276e119c1e585bb2f9618ac31488eb11da0e64ab9867f170502fe0428023171a107c05f8b6f026a042a0b8c245020f01e47ce40bfa7ee281420f8085170e2e0c05f8b890eb213b40118b8d02e2091445b95ad08e62e040838b8482e3008c5c680bf0e062814042841f171211bc5c187590fba21fc4328b870a5a13b40f097cb0c46157439792411ace13f45c240bf817e042e55589a70216008c5c68085048a05ae03c81de8217107c042846d134e2dfa05fcb8700462e3437480850ea62e0c20f8a0503c2058c3e5800502d611b422d8b7f170213fc437810b170a06e40dd812b09c6382423986552b4e0f6477080be82d72e1c042841f00462e3450281e10ea61ba45c181630f9600140b584ff021606e418b83110262)))) (q (q (ReplayFast.packedGroup 6 0xce00a809700da2a3ca1089f08057113c1d9818b05da36b2010cdfd105a208c3e483290aa21ba47508191094252ba009c015149a292413c942113cd002e019802105b213fc005802b059a004c234402b801600cc01082d909fe01ea005c033004213fc29584dd0016008c2ae93f70056019c6c9402b8066008416c84ff004e008c2b3819b1cde05a4b7d81d5022a1574932808d261a4dfc101817507ee14543588d730b6900860158033004213fc1b780850a56137401185670aba4ff49fb800b0b32415c8c8807517c500ae010852b004e137407c802b05ee0bcc00592e1074d00ae27f80328043009c0108033005614ac01384dd01f213fc45e80230ace15749fe816900164fdcb7d92e11d5e066418481230eae038c52d831d2639022e0c68c9304662f54a6e8c9a80cf3194c078c7a809b1b5c055803309fe013406a802702d2092496b874109361572026c03309fe013401984ff26fe009c01880d50ff24b5c27e80ab01fe159c08983fd0e7e190405191d8809b00c40738033004e4b5c27e80ab0da21afcc35934902d218fc10696fb0ac100ce019804d02d2019c36883510816021c33885e103965f92043c351080a0932033c04d02d2019c019802b004e021cb7d81990a0204e42678d2f08960cd2043c0330046159a026c0330046013403d4067809a00cc033802300f74ff42b34067809a00cc295802709ba03e42808067054a4aa2033c00b20a6019c0a5800b0eb6414c9708a7704820c1a019c033009b00840134033809a03140b494e50b12162c013803300f6414c356808b0c2a021a045c033018a01ec82986ad004e57646aa808a806700cc026807d012a576435f804d018a05a4a7285890f2a476204ac04d0b1200cc03e86bf018a05a4a7285570f1a4762045c2010981021e08981150aae02cc3c6910880f700cc7f64027804e013404f807b0336021c0188742810f027c03d84990a560254013800509ba072c05480b9049e091c005823500624c349bf808b05164b8404340a9887a476204fc8c7012b2834013408b81520be2044d3fd2719009e018932125f654ec2d58095004e01ec0cd811d0e860394bf285891bfe02248ec4027a61a1c8404a93212732053c002808b1ffa29d407983270642009ca2f800c804f0efc528802716e1022e0a7939926424c3404a872100624ab49968e2101164c647fe408b9e223e44769808b1d9a035c73e4095829e4e648e240879ba633140c0911c81031dac0b440518656029a026c4fb09fe1da40408087009a0abc04a404d9aaa014402681f1100a60d204ad53d1d0a232a043c4ff0ed2008cabd953d072a1aa41a0408189fe4c1c06280812af6001c9bb40819d9e100203fc2af000901de1278b4c80c7018c032801480eb0c74798404596f2296c02f8506805b4acc006401b802a139c14b4011812e12d42bd8069004635bc2a3846f001a232470582d9031236e418e94d716ea0bb452a400d80ea002c0068075003611bc011800b002258040168567062a0112016c0750046002c0168045870a339a016c023002201d4b00801b08de07a400584dd0c465f2c9db83cb0e5a17c433e82ab0dbe6214a758a2b00b1006e005801b00e9007e19c86a51125006e16084ed0029003604b84ed042d002e011800b005a0032005c07506b2004400f944b00162c1c2c1887d11624b7c43d8871017e02d400d82212c5e058c37482c12f7e0414002801527da13ccbe4814905ca08a2016c07506b2004400f944b00162c1c2c1887b10e21364022802d08de02d4043801a805b004426c801f008a01d41ac944b00162c1c2c1887b10e207640438262803f01d41e3807506b20044005800d0b2a15fc44088a710fa22c443d8871016a006c374807f0c461944b21870f02d2189c31685f10cfa0d8c0fc83e928124fcc6cf83cd02be53ac188871d1d090036005801f19e601fc03a96d7001a02fc8fa802d19ba0bec0ab8ce706f20d2c676402dadae2204934809f291229ba00fc00b00ea427c05f807f00ea002c008801f03d20d64b6b944f17ca220445397cb1ca6188c3138cd706b207e41f4842b06d2053c534855d004f017c214401f817e01fc03a96d71102229c00f81e924d204841ac800d07325f2c72986230c4e18a431583cb02d200b4485830b0002009c03b402d8c465b5c43e884910f621c41cc802d011e02440fc83e90a6210ac1af832d093a243203fc00d001601d41ac81d904c60e4c03a8295043602fc03f926f042d01fe05f807503d2543c440926902420e64048830b00ef543c43d88710dd2103c213853127e64594070849d1a550036005807506b2004405f80ad001a474c185857f10f622044389269114e01fc14a81d904c607a40318077019a103c0d893f280ff586c3118427016a01de03180c8801b00440058075001a117200fc5f30c3e193a006d8e1029602b4311855d245d002e03a80110016003400f829502d216641e3854720ce188c43e97d910925dd41b140598042001200fc16900ee02fc02f8075001a002c1ac80110326085c53196d708de21f442485470c465dd2006c077017e02d402f8a6e801705a40058077017e003407a8220801b017c6be400b80ee007c03a8011017e00342cc8015016a4fdc1e686eb052a12b4257817f078e55c431185472f960aac43d88872c864594314862b0642) (q (ReplayFast.packedGroup 6 0x55ca05cc0850c460dbc5d0987102a102de8a18645016d01ae1b7807b001a078c056817f018e008c05993d501520214014812f0062001416c82e3016a000c8a190671102229ca4594b50e5e189c0358ba1016e02c61b7807b001a078c056817f018e008c05993d501520214014812f0062001416c82e3016a000c35686152286475495482d31ae62ec49fd81230376497410084c50eea0de4058406b818e02149db85f12916189c0f190671102229ca5a86ad228601341e58b730cfa1b7c05b806b05a6002c92e40b784e61ab430a824d029e080c75782010df20844a058fbd07ea16d205ac0c7010a3b540b78db729d60c445b681730dca1ccc31181092c0617c433e8282805301ec006802303c602b405980c7015200141b780291b6e1472059c085018e419c443882f2c8e0032056c0a9000a0dbc03d800d03c6008c04283ef177609c406394331e522adc926816f1b6e0c446c98b6904ba598cc1c81290e5e54a2054c36f00f600340f18023010a0a1406380a907de2eec89b8f288153030400640a3813a026e127803080f701ec04d40a1849e49fc018409f849e61fc018409b813e281c006809b141e005446b88d5010a008c509942113c2010cb6b860f110238c40fa88a71c3e00c46db90b11ca6282204fc09f001a008c0fa8e310136283c0428015142650844f08ed502de516cc35846f00921054063989107960b6433e8e8529d5027e011809f0019026e04d807b849e01ea04dc023001a027c71881f51426021400a94330135027e00a81e71426021420a80c708ce3ca204dc9e1012b013c0b4408d80f229dc1838b9500be0bb445e408b8656073458b987503d9007e1d480230fb64ff4127876b25a206e4074809b006204640a7801f013e022c00a83f90766023404a804b26ae088c9b1409f829e0abc13686df1a423a14005852530663cf409388bc803f027c1e983c5003e017c45e82e515d611bc117401f83e608740fd80bb03da111c3aa862f0dd63564441801f0279026e3b592d103ae00c408c83a90136027c05080a3088e21fc440880d24d21d8c10e81fb258e0824172950703da356409e40a3855207cca4e8aea814302ec577949d0409027e13489f713f651ac00a409b87521dac0188119029e027c04d8bb705a1027e0a7808b055e0282045c101055a36b4172808b064615441fd8c6d07ae096a04dc01529ba076ca0b82d6812b030c6068091849e488c047ceaf07c10236000814f117a0234042805f08ca0a82046c8bd0186036a03dc023010a03145078049006218bcbe58a12806b35d400a4031806a00c203ac5450202175202bc3c1077212e2026c31d1c1500f6237901c806b05a402b80c5004600d40bc804d180a289c3ac846f22322b349fe82d905ea2f5401e943a806b05a4062813b00ae00d41678a2308ce188c02481092f9661942a3872f10fe0f2c406867d1ae2285c03a89e32232536c0d982be80eb04ec0b48035059e015c2338623018a288c0248547079619f46b897cb0e5a0aacb77800500a60c8450c403582d2008c062876b0276015c02f807b011a188c047803503de4ff4b7782f5000a014c5ed82190642053c8df4053874a357a01ac08f02d2031402b805f00f602340118ac9006a014c03a800505e210045e982e501dd023e02b805f00f60234311846703c204ec0b497cb30ca151c88c926d27421cbc396887f0796024404781b301360aac406867d1ae202544708abf05ca0af416a81ff29e902569fe96ef05b2001414c94f4811b07840b480c504a61d5423280df1e1e090c43f888127fa1ee493482d9032e4b24bf081b305661eb414d407b80ae017c0b480c500f20ed41858f9d0846188c21390b904a5015e0b48015018a0e24024805702d2008c1c680c50712061423186232f9661942a383cb0e5e1cb443f867d055620340558d71074204a417282bd01de0a3c17b800480af05a401180c50712012400a818508c6013431197cb0e5e61942a383cb015621fc440867d101a229c6b8864f074204a415f405382fe30140298034805f015c07d8381005e3a0c1b38745148101d65ed83231591019e01f83e680a730141958ac8809b0e3402f8a26809307a40f28014808713ac008403d89da13d2018c169006203145a4403182d213d44fe8449010a11bc3ac80311546151408083b10ba900c627a803100462d32018c9fd088e21fc3dc89fd2dde4b7400281b5167d009675780488003010c757802507be0004757804d118d009601889a7004900c606a83cf253e02ac0008601006205a402986ad0c2a00f2029c03102d21e1485883fd24a603acbdd403d8d5a09aa012c0d5079e4a7c05581690046000401293990062044c6d4878500a63eb435695c9023e17a41f9855d24b9009609894eb0df1000e0068d9306ee61bc63d400181aa01ac0558169007a019c142804307323abc03a815d2db60e2c73192f502da009400080150126000c6d7407581aa01ac0558169007a3abc02183df253e019c100860125de494c3f0840d216209cc694867b30d500f675785f109ba0f3c27f84fd29ca12241c5803d004a231c000809700da14ac213964280cf019c1e784ff000a035475780ab02d2539403a406780ce035494f96e901aa01ac7579495015606247f64067800a0354757806702ba01d61c5816680cf3abc02191ab0c8d) (ReplayFast.packedGroup 6 0x8c17b86cf05ea001401380490636025c0de8eef037e18cc0c6401f80064ff402780ef00c6052c000801f086d013e00d83830156000c053804f05d600ba027d3fd0046000c0ed8269065600be00f80048037000c0b4801b009e00bc00282dd030e09e2017c2d9005e000a027c169004a15ec027800505ee0d3c8be404f803605a401181db0ed600940188003009203bc9fe806304d2052c195800122f24caca8191528093008c0ed827b0af60bd413c9801101e220c1a7804928ca025a00dc169004a015c00d82970046013c09581cf22fa0bdc029800480af05a401880490006017c011804f01de0bd42328064809f000c16c82eb00970014017c0ab003d0096001804f004a00bc00683972bb500be0178025009e00c40248003004610bc025806100ba0bdc002805700cb1d8c934888107a23c3c0c64061809e00bc025842f004600c400180790296019427880ef06aa224479d820903ba05040c6404b8ed61aac16c80ab0dc100be012804f0062012400184dd09fa025c0a580652bb60034011802f00960b940ee818d013a1d548cd404b804600c400180ef05ee1b3c0028027037a073c0c683d10ec500be0018049009e009427e814b005e019401182f5039e4aa49de80ef27fa097491182eb043a10e472a80052b560b6a017c4dd00621d8c04e95db23361e74006872925ce0bd494540258af6009427e83b4804b013c018857b0006009403c81c9029601942788169085e0eec02582091e7500962bd838b2ed20e04bad802509a200bc1f24057839e015c0ee405d8d56000404086e080af04a4029d59d012d013e00a8465071e014c0a5804f058a13f401880490006008c21781db04f24eac3fd88831e1d014e0188015013a01240018063019a49a44408169068a008c0ed936b2c2d013e3558031000613f4bb483812eb65a4c09181bb04f205a400a809d0092008c3b580ab25a21b6416c82f7014a39cca5c400380a6017403d804f0976000c04f808480a7021402e875300c201ec02780570006008c55b81ef2dde1dac12793fd01564b74002803105b22da419d862f025209840298085006218bc5b4800511ee23e43a9839916f24abc10c832104be52f40388bad09fa071489290c10c36187c105957280bb01ec0118003009e2eec0308abb018e01d411b8085261e21ec973888708de23ec47e84bb00e62df419b806b006218bc04e891330ea4c5445d90e70106017404c4075810a08dc47d88fd00e62df404d815f261e2204453887b25ce11bc3ac8913262a54bc18290450df25e42039c12d013501860118061009e08dc0428bbb00065fd403b406b849e000a030c0850ea6188c001804f00f612ec0308ef101350186042809f04e1015e00180c500f612ec03580030046015c36e8085172a0d0c0798aad11de23c46fb80d901422dc202bc023010a015c5dd875900e9015e03d805700c201ac03c8003004602143a9807500e60bdc049407380d602143a98075156e01ec02b806100061dac25d8079012a093c0d592d100620c8c0dd809d16f25a840398b690f420ea409487b90202032a04ac07b00ae018403580790046024eb3981aa80eb015c36e800300f6028c8cd405780061dac36e807b097601ac03c8023010a08dc13884310b961d4c278907101b221fc1de886510ba093c01880ab0c5e1efc03a809300ae0014195840909aa009c0e0940e80af13c4178843302520ea4080938f075a015ca0c867d16ce114a049c07b0006008c11b84f12b7a00141788433025253a41d4407585b20bdcade800480d7000c011807b010a013c36e806b046e09c41a1875320e221fc3dc96ef25ba001421981b5075101ae001804f004601ec042824f2dde4ff496e803105b201ac03a8459177501d604e8085086a01ca035c04f00461142027c0c5000701ec00681e3009e01d4049806b0006269c0068075064e001418e800300d602a404a8b70815301d4027807b00c20214236816a80eb000c035804f0ed20034011807b02d201d416c82e918f60574002835d0d5a36dc6fc84dd09fe18545cc87c729ca171203ac08508ce2eac3ad8075134e03ca03ac06109de0d4a035c04f00f600340f18023010a01d49f1882d015201ac55d40a9801a01ec0f18075009e024e04280c708ce3cfa03ac169009e01ec00681e30046021479796a3007201d41948aa708ce188c17181292cc6591c693872f10522abc406941d1b3d01d60118f2f2d4605a401c804f001a021463d848d21622e82039c46d0af101ae04280c708ce61a2027c023046e01ec00681e3010a0b1c02793e3104e22c4035823f077901ae11b93f707d653bc039404f80460034001806b02d208dc193804f0a2101ae03d800d004608dc21881e3058e3bb4010816100d5013e027800480d701cc9fb83bc807309bcc0b96a0805303dc0b98169040210740434003815a02a4002836f00f600340f180850eb6008c06380b305c64f5400196a30a364fdc0b48563047a00a401c8abb154e188cbe583cb04de18a446791448073024c01c91188053031c1b78085222a188c55d8bab012601d2001c0a9000a008c03d800d03c602b4059836f05b20b8c06393d5005205fc042812f006202d400186ad20ce21ec425875b00d6188c310861d11fa23ec05c8645016e4aa416980b117624fecb3a872f0d3e1a8c07c86e7067e))) (q (ReplayFast.packedGroup 6 0x5cec043807c8017000c00b814f00c6002c0d54017800e012a004c14f0006018c0d58023000e0004006815905c20bb400483f9000a02741bb8017040e0064021961910fe1f8c11685f5003d0066b038a9e802f01ac0038083013d004e0f88c2526fe4e12007ca5100be0efa005c00d068e000c17682e100463c249fb8039148e31ec86e80212de500260118f090072004a003c001004a3abc36b80ab01aa0564088979500b2051c2058087004655bc2f0807503964874b6a949500de00ea000c0070002002a003c0070156002a003c11100165e540058eaf0732005c02a80590b925e4c90e956f001e1b5c30081590012001c04195dd0c8d002602c86d72f26007400180090b921b3416c8eaf0be2081c38e8291045641f40db87e50b8208ec1b6882b106e00b443684f7197a013a00bc00b1d5e003402c86d72f260024007801d2ade005c38e80070132191a00bc6d70d9a3abc1cc907d036e21e42e0823b06da14f404b8837009e02fc436814d09ed002e005802f004e005c015400b829e00bc00b800b00060064a7f80310b9a00a43b58037241210ec06840318006005c60694ff006203bc6d68d5d22a60a6421391848063354c053402f802e002c017800280330244005c02500160064013802ba61a1b7a00cc00b0046009401580190cee53ac0408e848033002c020802b003213fc26e81a50a56008c012800d007e011200cd675243a053c01180250dbe5edc1f1804706660062015c00b029e008c012803309ba13fc015867527ee158429380b900624c9404040338082002c0a78023004a1b7cbdb8081006e19b49928769012602dc0158afb00f65fdc0194041a9fe002a018cd5301e100ae04980b7017e01ec05a860f0159002e0a7802500ba00ac03f80710dbe61440058a57066600c403383fd0f0a023a018c159005601c4012807f1d0a01dc36f800d0006053c01180490062029c020402b801a000c012814f004600ac06081a52cea14ac757805709ba13f427f804505da029c1bb848100b61ab403982d280b7022c2449402808b03bc98e92e1008900ae0ac800d000601740358025029e008c0158031010a028c01c80a91cf20ff2018c049014e4c72015c159001a000c02e806b004a053c01180310092021405e80a3007202c4054817707fa1e1403280a100e61b7c27f802a8063053c053805a805700ac0184029850a01b2002c0290009021e0438030804f0a14013403980720012044c2850111030607b8004817f0a141984037850a00da05ec0e9000902ee1428e2a81730a140d140b7850a0eaa05ac285070d02ce30a8030816342c401840af847a106a056c285083102a63218030814b3b3c01840a382e60012050d5f50009027e01882b5000902760189143000902661429474812b367c0184093850a226a045c2b10009021613b8004810718fc0184081850a5bfa03dc285150101e6a80800480ef0c4c01840758fda00c2039c2a7000901c6152800480d7080c0024069815e00c2033c11300090196109803080bb0804002404580060c2418e80448083009427f8169001a0da41e4804129ca00aa02dc0251c9d015e0a783e6808300940b4800b29ca4c34383872107220c2a01fc00d05ce000a015c36900560c2a012c017179a009401f805900821b3c1d74041850a0ebc01380ce803701ac127801a804b008c02c8285002e00940208357018a0bd44088057004e045a02bc0c501e6015c986811680af031400186d90d560ea403486851eda491411290f08083008c012824f0062016414282f51022031400b80f3007e052c020852b01160192020c025049e00c402c828505ea204400180c5002e03cc01f814b00b64c64195823111c623940f68b171a2a0ae2012c059050a00940138041007e1b3c067404180b20a14012802709ba010400b82d9007e0694006800300461b54361852b25c203cc19381ab021a0a1401381f1034209d2012c025007e0eba012c041002e016416c814b073e03cc00683272aaa06ac41488092f7a0d24342829d01f2040c0d2852b0049010602c828505b2008c00680030082014c0d5850d064a0c9c1ba89fb13b22f845918207000d0106011801700b20a140bd40198f0a103200bc14f00ce1b3c02b801700b20a140338027008241141aa8d5f007e0d5c001805d1a3e093c076843b0031015e02b804080db008c34e404180b20a14033802709ba005c16c803f243a59d40d284fd001a05a417c852b25c213fc36780030daa01b402096c709124142020c169007e115438e820f0f123aa40a2401780ce1b3c001803f002e01641428067004e010402e82f50752069c828401780b20a14033802709ba010416c800d02d213fc6cf80170046165c0389713055901c61c384d308324adc540406f850a0e6a035c18f06560aa200cc40706fa0062032c00307aa46fa030ca9f065627da02ec8c500ba0dc47f48299209a0894791405d8356089482790d680b73dbc893842529c1010602c804100ce015c099828508aa05a417c824709fe0b2410781d500461b542b08519023501060208057807e034a020c03f00b20a14033802709ba003427f86cf0046549425280410661014e03180028093163c024404f80de06aa024c1ab1df222f2012ca61028629da00cc05b0031007e16b831d03b5006e0b4801b004a00c4001801f05b2) (q (ReplayFast.packedGroup 3 0xff404e852b0392028c93340058002053c0038009117a014c0018017001a023401180f302961d4c2ac882d1106002c2d180052e760d2498e84472ab5002e19492551bed00260a780070002000c004800b313a0bac0448023015627b402880f280170004004800b004603ca005c05d0012000c0a780070002002c3ed80af001a414c17686ad00722944059831d00f2029c03480868017002400180070002005c0a58003001a0a7c82982ed011a00e4528803d009a150c00840098006053c0038063004606ac004803f05d64ff4062809b0036005403080350eb25b3a004c003000e000400b815900120574052800b013a) (ReplayFast.packedGroup 2 0x53c0038009117a00040298023000603cc00293fd01750016a7f800d064e4c72001c14f000e002445e805300060004011801701e600340028e4f00a6000c194831d0b46004c00740058006005c0ac800d0002053c0038009117a014c01180f300ba023400280d506a210140438707012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36022 : (runProg 6 (evenMask 217) (s36022,get4 s36022 0) p36022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R (R (R Z6985 u70 70) u94 94) u104 104),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R (R Z4924 u76 76) u84 84),(R Z7766 u118 118),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u124 Z2681 124),Z6256,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,(R (R Z7126 u94 94) u118 118),(R u1 Z199 1)⟩,⟨(R Z1286 u81 81),(R Z5031 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2108,Z5613,Z2108,Z2108⟩,⟨Z2972,(R Z6516 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z472,Z4377,(R Z7449 u85 85),Z472⟩,⟨Z1455,Z5140,Z1455,Z1455⟩,⟨(R (R Z2290 u76 76) u106 106),Z5765,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3175,(R Z6704 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z679,Z4818,(R Z7683 u118 118),Z679⟩,⟨Z1796,(R Z5260 u84 84),Z1796,Z1796⟩,⟨Z2476,Z6026,Z2476,Z2476⟩,⟨Z3328,Z6844,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,(R Z7006 u70 70),(R u1 Z37 1)⟩,⟨Z978,(R Z4960 u76 76),(R Z7815 u118 118),Z978⟩,⟨(R u38 Z1940 38),Z5527,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2765 38),(R Z6316 u85 85),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R Z7152 u104 104),(R u15 Z315 15)⟩,⟨Z1317,(R Z5055 u76 76),Z1317,Z1317⟩,⟨Z2146,Z5655,Z2146,Z2146⟩,⟨(R u63 Z3031 63),(R Z6561 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4738 u76 76),(R Z7583 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1507,Z5169,Z1507,Z1507⟩,⟨Z2341,(R Z5818 u106 106),Z2341,Z2341⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6733 u85 85),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4842 u106 106),(R (R Z7712 u94 94) u104 104),(R Z720 u94 94)⟩,⟨Z1822,(R Z5291 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2516 49),(R Z6068 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3394,Z6869,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7028 u70 70),(R u1 Z104 1)⟩,⟨Z1142,(R Z4980 u76 76),(R Z7844 u118 118),Z1142⟩,⟨(R Z2025 u104 104),Z5548,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3875,(R Z7321 u94 94),Z364⟩,⟨Z1367,Z5090,Z1367,Z1367⟩,⟨Z2211,Z5701,Z2211,Z2211⟩,⟨(R u124 Z3106 124),Z6610,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z569,Z4757,(R Z7625 u118 118),Z569⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5210 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2359 38),(R Z5851 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3255 127),(R Z6784 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4865,(R Z7731 u94 94),(R u79 Z746 79)⟩,⟨Z1838,Z5420,Z1838,Z1838⟩,⟨(R u49 Z2547 49),(R Z6100 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z6895 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7101,Z159⟩,⟨Z1239,(R Z5002 u76 76),Z1239,Z1239⟩,⟨(R u38 Z2043 38),Z5583,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2921 49),(R Z6468 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4131,Z7361,(R u1 Z424 1)⟩,⟨Z1399,Z5112,Z1399,Z1399⟩,⟨Z2244,(R Z5733 u106 106),Z2244,Z2244⟩,⟨(R u124 Z3122 124),Z6653,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4778 u84 84),Z7647,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5235 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2397 u106 106),Z5982,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3292 127),(R Z6822 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4904 u76 76) u84 84),(R Z7750 u104 104),(R u15 Z763 15)⟩,⟨(R Z1867 u104 104),(R Z5457 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2623 113),Z6150,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R (R Z6945 u70 70) u85 85),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R (R (R Z6990 u70 70) u94 94) u118 118),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4929 u76 76) u84 84),(R Z7777 u104 104),Z922⟩,⟨(R u38 Z1928 38),Z5509,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z2690 124),Z6272,(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7130 u104 104),(R u65 Z233 65)⟩,⟨Z1291,(R (R Z5037 u76 76) u106 106),Z1291,Z1291⟩,⟨(R Z2133 u106 106),Z5631,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u60 60),(R Z6532 u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z481,(R Z4396 u106 106),(R Z7458 u85 85),Z481⟩,⟨Z1470,Z5144,Z1470,Z1470⟩,⟨Z2317,(R Z5770 u106 106),Z2317,Z2317⟩,⟨Z3195,(R Z6715 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4822,(R Z7689 u94 94),Z690⟩,⟨Z1801,(R Z5264 u84 84),Z1801,Z1801⟩,⟨Z2492,(R Z6040 u70 70),Z2492,Z2492⟩,⟨Z3352,(R Z6849 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7013 u70 70),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4966 u76 76),(R Z7824 u104 104),(R (R Z991 u18 18) u24 24)⟩,⟨(R u38 Z1944 38),Z5534,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2808 63),(R (R Z6344 u85 85) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R (R Z7156 u104 104) u118 118),(R u79 Z331 79)⟩,⟨Z1324,(R Z5061 u84 84),Z1324,Z1324⟩,⟨Z2150,Z5660,Z2150,Z2150⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6566,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4743 u76 76),Z7588,(R u15 Z518 15)⟩,⟨Z1516,(R Z5174 u106 106),Z1516,Z1516⟩,⟨Z2347,Z5832,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6741 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4849,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u15 Z726 15)⟩,⟨Z1826,(R (R Z5295 u84 84) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2525 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R Z6876 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R (R Z7034 u70 70) u118 118),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z4987 u76 76),(R Z7852 u118 118),(R u88 Z1162 88)⟩,⟨(R u38 Z2031 38),Z5561,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2859,(R Z6442 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),Z3881,(R Z7336 u104 104),(R Z376 u24 24)⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨Z2217,Z5709,Z2217,Z2217⟩,⟨(R u124 Z3110 124),(R Z6624 u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z579,Z4762,(R Z7633 u94 94),Z579⟩,⟨Z1619,(R Z5218 u84 84),Z1619,Z1619⟩,⟨(R u38 Z2363 38),Z5865,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4880,Z7737,(R u79 Z750 79)⟩,⟨Z1846,Z5427,Z1846,Z1846⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6118,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3456,(R Z6920 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z164,Z3724,(R Z7107 u94 94),Z164⟩,⟨Z1257,(R Z5007 u76 76),Z1257,Z1257⟩,⟨Z2047,(R Z5591 u106 106),Z2047,Z2047⟩,⟨(R u113 Z2940 113),Z6476,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4199 u84 84),(R (R Z7381 u104 104) u118 118),(R u65 Z440 65)⟩,⟨Z1406,(R Z5120 u106 106),Z1406,Z1406⟩,⟨Z2251,Z5739,Z2251,Z2251⟩,⟨(R u63 Z3127 63),(R Z6668 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4783 u84 84),Z7651,(R u15 Z634 15)⟩,⟨Z1712,(R Z5243 u84 84),Z1712,Z1712⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6830 u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4909 u76 76),Z7754,(R u15 Z767 15)⟩,⟨Z1871,(R Z5466 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R Z6164 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z6970 u70 70),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z6994 u70 70) u104 104),(R u65 Z20 65)⟩,⟨Z961,(R (R Z4934 u76 76) u84 84),(R Z7789 u118 118),Z961⟩,⟨(R u38 Z1932 38),Z5517,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2707 49),(R Z6288 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3773,Z7134,(R u38 Z260 38)⟩,⟨Z1298,(R Z5043 u76 76),Z1298,Z1298⟩,⟨Z2138,(R Z5635 u106 106),Z2138,Z2138⟩,⟨(R Z2991 u60 60),Z6540,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z485,Z4541,(R (R Z7473 u85 85) u104 104),Z485⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5150 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2327,Z5776,Z2327,Z2327⟩,⟨Z3199,(R Z6722 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z694,Z4827,(R Z7693 u94 94),Z694⟩,⟨Z1813,(R (R Z5270 u84 84) u106 106),Z1813,Z1813⟩,⟨Z2503,(R Z6052 u70 70),Z2503,Z2503⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3620,(R (R Z7017 u70 70) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4971 u76 76),(R (R Z7830 u104 104) u118 118),(R (R Z996 u18 18) u24 24)⟩,⟨Z1978,Z5538,Z1978,Z1978⟩,⟨(R u63 Z2820 63),Z6404,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7160,(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2154,Z5671,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6584,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4747 u76 76),Z7602,(R u79 Z550 79)⟩,⟨(R Z1525 u22 22),Z5180,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2351,(R Z5839 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6746 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4854,(R Z7722 u94 94),(R u15 Z732 15)⟩,⟨Z1830,(R Z5302 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2531 113),(R Z6086 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z6881 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7058,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4992 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2035,(R Z5567 u106 106),Z2035,Z2035⟩,⟨(R Z2883 u24 24),(R Z6450 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u88 Z385 88),Z4005,(R Z7348 u94 94),(R u88 Z385 88)⟩,⟨Z1389,Z5103,Z1389,Z1389⟩,⟨Z2230,Z5714,Z2230,Z2230⟩,⟨(R u124 Z3114 124),(R Z6634 u104 104),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z585,(R Z4769 u84 84),(R Z7639 u94 94),Z585⟩,⟨(R Z1630 u24 24),(R Z5223 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2367,Z5918,Z2367,Z2367⟩,⟨Z3264,(R Z6811 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R Z4885 u106 106),(R Z7741 u104 104),(R u79 Z754 79)⟩,⟨Z1853,(R Z5436 u106 106),Z1853,Z1853⟩,⟨Z2594,(R Z6126 u94 94),Z2594,Z2594⟩,⟨Z3464,(R (R Z6925 u70 70) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3733,Z7113,(R (R Z188 u76 76) u84 84)⟩,⟨Z1264,(R Z5013 u76 76),Z1264,Z1264⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6490,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4215 u84 84),Z7391,(R u65 Z449 65)⟩,⟨Z1421,Z5127,Z1421,Z1421⟩,⟨Z2260,Z5744,Z2260,Z2260⟩,⟨(R u127 Z3152 127),(R Z6682 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4806 u106 106),(R Z7668 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5248 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6000,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z6836 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4914 u76 76) u106 106),Z7758,(R u79 Z788 79)⟩,⟨Z1911,(R Z5481 u106 106),Z1911,Z1911⟩,⟨Z2647,(R Z6236 u85 85),Z2647,Z2647⟩,⟨Z3524,(R (R Z6975 u70 70) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z6998 u70 70),(R u65 Z28 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4954 u76 76),(R Z7800 u104 104),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1936 38),Z5522,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6302 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3799,Z7142,(R u15 Z302 15)⟩,⟨Z1307,(R Z5048 u76 76),Z1307,Z1307⟩,⟨Z2142,Z5647,Z2142,Z2142⟩,⟨(R u124 Z3004 124),Z6548,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4733 u76 76),(R Z7567 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1501,Z5154,Z1501,Z1501⟩,⟨Z2331,Z5783,Z2331,Z2331⟩,⟨Z3215,(R Z6728 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z704,Z4837,(R (R Z7698 u94 94) u104 104),Z704⟩,⟨Z1818,(R Z5276 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2510 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z6864 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R (R Z7021 u70 70) u104 104),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R Z4975 u76 76),Z7836,(R Z1046 u22 22)⟩,⟨Z2002,(R Z5544 u106 106),Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3861,Z7166,Z349⟩,⟨Z1350,(R Z5070 u84 84),Z1350,Z1350⟩,⟨Z2162,(R Z5689 u106 106),Z2162,Z2162⟩,⟨(R u124 Z3099 124),Z6598,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4753,(R (R Z7616 u104 104) u118 118),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2355,(R Z5844 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R Z6772 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4860,(R Z7727 u94 94),(R u79 Z742 79)⟩,⟨Z1834,(R Z5307 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2542 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z6889 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z147,Z3703,Z7095,Z147⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4997 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2039,Z5572,Z2039,Z2039⟩,⟨(R u88 Z2903 88),Z6458,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4077 u76 76),Z7354,(R u1 Z414 1)⟩,⟨Z1394,(R Z5108 u106 106),Z1394,Z1394⟩,⟨Z2240,Z5728,Z2240,Z2240⟩,⟨(R u124 Z3118 124),(R (R Z6647 u104 104) u118 118),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z589,(R Z4773 u84 84),Z7643,Z589⟩,⟨(R Z1655 u94 94),(R Z5230 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z6817,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4895,(R Z7746 u118 118),(R u15 Z759 15)⟩,⟨Z1860,(R Z5447 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2598 49),Z6136,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z6933 u70 70) u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R Z7118 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1274,(R Z5018 u76 76),Z1274,Z1274⟩,⟨Z2095,Z5605,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6500 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4239 u84 84),(R Z7445 u85 85),Z459⟩,⟨(R (R Z1441 u76 76) u84 84),Z5134,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2273,Z5751,Z2273,Z2273⟩,⟨(R u127 Z3163 127),(R Z6694 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4813,Z7673,(R u79 Z659 79)⟩,⟨Z1765,(R Z5254 u84 84),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6016,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,Z6840,Z3323,Z3323⟩⟩,⟨⟨(R Z810 u76 76),(R Z4918 u76 76),Z7762,(R Z810 u76 76)⟩,⟨(R Z1918 u102 102),(R Z5489 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2671 u60 60),Z6248,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3540,(R Z6979 u70 70),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R (R Z6987 u70 70) u94 94),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z908 82) 86),(R (R Z4925 u76 76) u84 84),Z7767,(R u86 (R u82 Z908 82) 86)⟩,⟨(R u38 Z1925 38),Z5503,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z2684 124),Z6260,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7127 u94 94),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R Z5032 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2121,Z5614,Z2121,Z2121⟩,⟨Z2983,(R (R Z6526 u94 94) u118 118),Z2983,Z2983⟩⟩,⟨⟨Z475,Z4379,(R Z7450 u85 85),Z475⟩,⟨Z1456,(R Z5141 u106 106),Z1456,Z1456⟩,⟨Z2295,Z5767,Z2295,Z2295⟩,⟨Z3177,(R Z6710 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z683,(R Z4819 u106 106),Z7684,Z683⟩,⟨Z1797,(R (R Z5261 u84 84) u106 106),Z1797,Z1797⟩,⟨Z2477,Z6028,Z2477,Z2477⟩,⟨Z3335,Z6845,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7009 u70 70) u104 104),(R u1 Z39 1)⟩,⟨Z979,(R Z4962 u76 76),(R Z7817 u118 118),Z979⟩,⟨(R u38 Z1941 38),Z5528,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),(R Z6328 u85 85),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,(R Z7153 u104 104),(R u15 Z318 15)⟩,⟨Z1318,(R Z5058 u84 84),Z1318,Z1318⟩,⟨Z2147,(R Z5656 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3035 63),(R Z6562 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R Z4739 u76 76),(R Z7585 u94 94),Z512⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨Z2343,(R Z5819 u106 106),Z2343,Z2343⟩,⟨(R (R Z3229 u94 94) u118 118),Z6735,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4845,(R (R Z7713 u94 94) u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨Z1823,(R (R Z5292 u84 84) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2517 49),(R (R Z6073 u70 70) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3395,(R Z6872 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R (R Z7029 u70 70) u118 118),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R Z4981 u76 76),Z7845,(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5550,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3878,(R Z7325 u104 104),Z366⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨Z2212,Z5702,Z2212,Z2212⟩,⟨(R u124 Z3107 124),Z6616,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z573,Z4758,Z7626,Z573⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,Z5857,Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4867,(R (R Z7732 u94 94) u118 118),(R u79 Z747 79)⟩,⟨Z1840,Z5423,Z1840,Z1840⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z6896 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3718,Z7102,Z160⟩,⟨Z1241,(R Z5004 u76 76),Z1241,Z1241⟩,⟨(R u38 Z2044 38),Z5585,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2927 49),Z6470,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4149,(R Z7363 u104 104),(R u1 Z426 1)⟩,⟨Z1400,Z5114,Z1400,Z1400⟩,⟨Z2246,(R Z5734 u106 106),Z2246,Z2246⟩,⟨(R u124 Z3123 124),Z6656,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4779 u84 84),Z7648,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2398 u102 102),Z5984,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),Z6824,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4906 u76 76),(R Z7751 u104 104),(R u15 Z764 15)⟩,⟨Z1868,Z5458,Z1868,Z1868⟩,⟨(R u113 Z2624 113),Z6152,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R Z6961 u70 70),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z6991 u70 70) u94 94),(R u1 Z12 1)⟩,⟨Z935,(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z7779 u104 104),Z935⟩,⟨(R u38 Z1929 38),Z5510,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2696 u84 84),Z6276,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7131,(R u65 Z238 65)⟩,⟨Z1292,(R (R Z5038 u76 76) u106 106),Z1292,Z1292⟩,⟨(R Z2134 u106 106),(R Z5632 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2988 u60 60),Z6534,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z482,Z4521,(R (R Z7459 u85 85) u118 118),Z482⟩,⟨Z1471,Z5145,Z1471,Z1471⟩,⟨Z2318,(R Z5771 u106 106),Z2318,Z2318⟩,⟨Z3196,(R Z6719 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z691,Z4823,(R (R Z7690 u94 94) u104 104),Z691⟩,⟨Z1808,(R Z5265 u84 84),Z1808,Z1808⟩,⟨Z2493,(R (R Z6042 u70 70) u85 85),Z2493,Z2493⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R (R Z7014 u70 70) u118 118),(R u65 Z63 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4967 u76 76),(R (R Z7825 u104 104) u118 118),(R (R Z992 u18 18) u24 24)⟩,⟨(R u38 Z1945 38),(R Z5535 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2811 63),(R Z6346 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R Z7157 u104 104),(R u79 Z334 79)⟩,⟨(R u82 Z1328 82),(R Z5062 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6568,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4744 u76 76) u106 106),(R Z7590 u104 104),(R u15 Z519 15)⟩,⟨Z1519,(R Z5175 u106 106),Z1519,Z1519⟩,⟨Z2348,Z5834,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4851,(R (R Z7717 u94 94) u104 104),(R u15 Z727 15)⟩,⟨Z1827,(R (R Z5297 u84 84) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2526 113),(R Z6080 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,Z6877,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R Z7036 u70 70) u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R Z4988 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u38 Z2032 38),Z5562,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2870,(R Z6444 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R Z377 u24 24),Z3883,Z7339,(R Z377 u24 24)⟩,⟨Z1376,Z5099,Z1376,Z1376⟩,⟨Z2218,(R Z5710 u106 106),Z2218,Z2218⟩,⟨(R u124 Z3111 124),Z6626,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z580,Z4764,(R Z7635 u94 94),Z580⟩,⟨(R Z1627 u24 24),(R Z5219 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2364,Z5870,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z6807 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4882,Z7738,(R u79 Z751 79)⟩,⟨Z1847,Z5428,Z1847,Z1847⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z6921 u70 70) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z165,Z3725,Z7108,Z165⟩,⟨Z1259,(R Z5008 u76 76),Z1259,Z1259⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,⟨(R u113 Z2943 113),Z6478,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4209 u84 84),(R Z7382 u104 104),(R u65 Z441 65)⟩,⟨Z1408,Z5123,Z1408,Z1408⟩,⟨Z2253,Z5740,Z2253,Z2253⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4799,(R Z7653 u104 104),(R u79 Z645 79)⟩,⟨(R u38 Z1723 38),(R Z5244 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5992,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6832 u94 94) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4910 u76 76),Z7755,(R u15 Z768 15)⟩,⟨(R u38 Z1873 38),Z5469,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R (R Z6971 u70 70) u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R Z6995 u70 70),(R u65 Z21 65)⟩,⟨Z962,(R (R Z4936 u76 76) u84 84),(R Z7794 u118 118),Z962⟩,⟨(R u38 Z1933 38),Z5518,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),Z6290,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3774,(R Z7135 u118 118),(R u38 Z262 38)⟩,⟨Z1300,(R Z5044 u76 76),Z1300,Z1300⟩,⟨Z2139,(R Z5637 u106 106),Z2139,Z2139⟩,⟨(R u124 Z2992 124),(R Z6543 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z491,(R Z4621 u106 106),(R (R Z7481 u85 85) u118 118),Z491⟩,⟨(R (R Z1495 u85 85) u94 94),Z5151,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2328,Z5778,Z2328,Z2328⟩,⟨Z3200,(R (R Z6724 u70 70) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4831 u106 106),(R Z7694 u94 94),Z695⟩,⟨Z1814,(R Z5271 u84 84),Z1814,Z1814⟩,⟨(R Z2504 u104 104),(R Z6054 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3372,(R Z6856 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R (R Z7018 u70 70) u104 104),(R u65 Z70 65)⟩,⟨Z1037,(R (R Z4972 u76 76) u106 106),(R Z7831 u104 104),Z1037⟩,⟨Z1984,Z5539,Z1984,Z1984⟩,⟨(R u63 Z2826 63),(R Z6406 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,Z7162,(R u79 Z343 79)⟩,⟨Z1341,(R Z5067 u84 84),Z1341,Z1341⟩,⟨Z2155,Z5683,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u76 76),(R Z7605 u104 104),(R u79 Z551 79)⟩,⟨Z1553,Z5183,Z1553,Z1553⟩,⟨Z2352,(R Z5840 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6747,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4855,(R Z7724 u94 94),(R u15 Z735 15)⟩,⟨Z1831,(R Z5303 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2534 113),(R Z6088 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z6882,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7062,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4994 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2036,(R Z5568 u106 106),Z2036,Z2036⟩,⟨(R Z2884 u24 24),(R Z6452 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),Z4007,(R Z7349 u94 94),(R u88 Z396 88)⟩,⟨Z1390,Z5104,Z1390,Z1390⟩,⟨Z2236,Z5716,Z2236,Z2236⟩,⟨(R u124 Z3115 124),(R Z6636 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z586,(R Z4770 u84 84),(R Z7640 u94 94),Z586⟩,⟨(R Z1631 u24 24),(R Z5224 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2368 38),(R Z5954 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),Z6813,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4886 u106 106),Z7742,(R u79 Z755 79)⟩,⟨Z1854,Z5439,Z1854,Z1854⟩,⟨(R u49 Z2595 49),(R Z6128 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z6927 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3735,Z7114,(R Z189 u76 76)⟩,⟨Z1265,(R (R Z5014 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2084,Z5598,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6492,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4225 u84 84) u106 106),Z7392,(R u65 Z450 65)⟩,⟨(R u124 Z1424 124),Z5128,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2263 u60 60),Z5746,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3153 127),(R Z6684 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4809,(R Z7669 u104 104),(R u79 Z656 79)⟩,⟨(R Z1761 u102 102),(R Z5250 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R Z6837 u94 94) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z792 79),(R Z4915 u76 76),Z7759,(R u79 Z792 79)⟩,⟨Z1912,Z5484,Z1912,Z1912⟩,⟨Z2660,Z6242,Z2660,Z2660⟩,⟨Z3525,(R Z6976 u70 70),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3598,(R (R Z6999 u70 70) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4955 u76 76),(R (R Z7801 u104 104) u118 118),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1937 38),Z5524,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2755,(R (R Z6308 u85 85) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3800,(R Z7145 u104 104),(R u15 Z305 15)⟩,⟨(R Z1309 u18 18),(R Z5050 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2143,Z5649,Z2143,Z2143⟩,⟨(R u124 Z3006 124),Z6552,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4734 u76 76) u84 84),Z7577,(R (R Z508 u76 76) u106 106)⟩,⟨Z1503,Z5156,Z1503,Z1503⟩,⟨Z2338,Z5785,Z2338,Z2338⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6729 u70 70) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z710,Z4838,(R Z7700 u94 94),Z710⟩,⟨Z1819,(R (R Z5285 u84 84) u106 106),Z1819,Z1819⟩,⟨(R u49 Z2511 49),(R Z6062 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z6866 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R (R Z7025 u70 70) u118 118),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R Z4976 u76 76),Z7839,(R Z1048 u22 22)⟩,⟨Z2015,Z5545,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6414,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3866,Z7169,Z353⟩,⟨Z1351,(R Z5072 u84 84),Z1351,Z1351⟩,⟨Z2189,(R Z5690 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3100 124),Z6600,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4754,(R Z7617 u104 104),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2356 38),(R Z5846 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),Z6774,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4861 u106 106),(R (R Z7728 u94 94) u118 118),(R u79 Z743 79)⟩,⟨Z1835,(R Z5309 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2543 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,(R Z6891 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z149,Z3708,(R Z7096 u94 94),Z149⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4998 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2040,Z5573,Z2040,Z2040⟩,⟨(R (R Z2906 u104 104) u118 118),Z6460,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4079 u76 76),(R Z7355 u104 104),(R u1 Z415 1)⟩,⟨Z1395,Z5109,Z1395,Z1395⟩,⟨Z2241,Z5729,Z2241,Z2241⟩,⟨(R u124 Z3119 124),(R (R Z6648 u104 104) u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z590,(R Z4774 u84 84),Z7644,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2390,Z5968,Z2390,Z2390⟩,⟨(R u63 Z3273 63),(R Z6818 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4898,Z7747,(R u15 Z760 15)⟩,⟨Z1864,Z5450,Z1864,Z1864⟩,⟨(R u49 Z2610 49),Z6138,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R (R Z6936 u70 70) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R Z7121 u94 94) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1282 u81 81),(R Z5020 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2099,Z5607,Z2099,Z2099⟩,⟨Z2961,(R (R Z6506 u94 94) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z462,(R Z4249 u84 84),(R (R Z7446 u85 85) u104 104),Z462⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R u124 Z2274 124),(R Z5761 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3164 127),(R Z6696 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4814,Z7677,(R u79 Z660 79)⟩,⟨Z1770,(R Z5255 u84 84),Z1770,Z1770⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3324,(R Z6841 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),Z7763,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5490 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2673 u60 60),(R Z6250 u94 94),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3542,(R (R Z6980 u70 70) u118 118),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R (R Z6988 u70 70) u94 94),(R u1 Z6 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4926 u76 76) u84 84),(R Z7768 u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u38 Z1926 38),Z5505,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2685,Z6264,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z206 1),Z3763,Z7128,(R u1 Z206 1)⟩,⟨Z1288,(R Z5033 u76 76),Z1288,Z1288⟩,⟨(R Z2130 u106 106),Z5616,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,(R (R Z6528 u94 94) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z478,(R Z4393 u106 106),(R (R Z7451 u85 85) u118 118),Z478⟩,⟨Z1464,Z5142,Z1464,Z1464⟩,⟨Z2314,(R Z5768 u106 106),Z2314,Z2314⟩,⟨Z3190,(R Z6712 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z688,Z4820,(R Z7687 u118 118),Z688⟩,⟨Z1798,(R Z5262 u84 84),Z1798,Z1798⟩,⟨Z2478,(R Z6032 u70 70),Z2478,Z2478⟩,⟨Z3341,(R Z6846 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7011 u70 70),(R u1 Z40 1)⟩,⟨Z980,(R Z4963 u76 76),(R (R Z7821 u104 104) u118 118),Z980⟩,⟨(R u38 Z1942 38),Z5531,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2775 u22 22),(R Z6338 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z7154 u104 104),(R u15 Z320 15)⟩,⟨(R u82 Z1322 82),(R Z5059 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2148,Z5657,Z2148,Z2148⟩,⟨(R u63 Z3037 63),(R Z6563 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4740 u76 76),(R (R Z7586 u94 94) u118 118),(R u15 Z513 15)⟩,⟨Z1512,(R Z5172 u106 106),Z1512,Z1512⟩,⟨Z2344,(R Z5820 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z6737 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4846,(R (R Z7714 u94 94) u104 104),(R (R Z722 u70 70) u94 94)⟩,⟨Z1824,(R (R Z5293 u84 84) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2518 49),(R (R Z6074 u70 70) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z6873,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R Z7030 u70 70),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R (R Z4984 u76 76) u106 106),Z7847,(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5559 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),Z6430,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,(R Z7332 u94 94),(R Z374 u24 24)⟩,⟨Z1370,(R Z5095 u106 106),Z1370,Z1370⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R u124 Z3108 124),Z6618,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z576,Z4760,(R Z7628 u118 118),Z576⟩,⟨Z1606,(R Z5214 u84 84),Z1606,Z1606⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z6788 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4876 u106 106),(R Z7734 u104 104),(R u79 Z748 79)⟩,⟨Z1843,(R Z5424 u106 106),Z1843,Z1843⟩,⟨(R u113 Z2569 113),Z6108,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R (R Z6899 u70 70) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3719,Z7104,Z161⟩,⟨Z1247,(R (R Z5005 u76 76) u106 106),Z1247,Z1247⟩,⟨(R u38 Z2045 38),Z5587,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2930 49),Z6472,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R Z7375 u118 118),(R u65 Z434 65)⟩,⟨Z1402,Z5115,Z1402,Z1402⟩,⟨Z2247,(R Z5735 u106 106),Z2247,Z2247⟩,⟨Z3124,Z6662,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4780 u84 84),Z7649,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5986 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),(R Z6827 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4907 u76 76),(R (R Z7752 u104 104) u118 118),(R u15 Z765 15)⟩,⟨(R Z1869 u104 104),Z5459,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2632 113),Z6154,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3512,(R (R Z6964 u70 70) u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z6992 u70 70),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4931 u76 76) u84 84),(R Z7781 u104 104),Z941⟩,⟨(R u38 Z1930 38),Z5511,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2700,Z6280,Z2700,Z2700⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3769,Z7132,(R (R Z244 u70 70) u85 85)⟩,⟨Z1294,(R (R Z5039 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2135,(R Z5633 u106 106),Z2135,Z2135⟩,⟨(R Z2989 u60 60),Z6536,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z483,(R Z4525 u106 106),(R (R Z7468 u85 85) u104 104),Z483⟩,⟨Z1473,Z5147,Z1473,Z1473⟩,⟨Z2319,(R Z5773 u106 106),Z2319,Z2319⟩,⟨Z3197,(R (R Z6720 u70 70) u94 94),Z3197,Z3197⟩⟩,⟨⟨Z692,Z4825,(R Z7691 u94 94),Z692⟩,⟨Z1809,(R Z5267 u84 84),Z1809,Z1809⟩,⟨(R Z2501 u104 104),(R (R Z6044 u70 70) u85 85),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3355,Z6853,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3618,(R Z7015 u70 70),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4968 u76 76),(R Z7826 u104 104),(R (R Z993 u18 18) u24 24)⟩,⟨(R u38 Z1948 38),Z5536,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2814 63),(R Z6348 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,Z7158,(R u79 Z335 79)⟩,⟨(R u82 Z1329 82),(R Z5063 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2152,Z5664,Z2152,Z2152⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6576 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4745 u76 76),Z7594,(R u15 Z524 15)⟩,⟨(R Z1521 u22 22),(R Z5177 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2349,Z5836,Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z6743,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4852 u106 106),(R Z7719 u94 94),(R u15 Z728 15)⟩,⟨Z1828,(R Z5299 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2527 113),(R Z6082 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3415,Z6878,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z7055,(R u65 Z127 65)⟩,⟨(R Z1181 u85 85),(R Z4990 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u38 Z2033 38),Z5563,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2871,Z6446,Z2871,Z2871⟩⟩,⟨⟨(R Z378 u24 24),Z3885,(R Z7343 u94 94),(R Z378 u24 24)⟩,⟨Z1381,Z5101,Z1381,Z1381⟩,⟨Z2219,Z5712,Z2219,Z2219⟩,⟨(R u124 Z3112 124),Z6628,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z581,Z4765,(R (R Z7636 u94 94) u104 104),Z581⟩,⟨(R Z1628 u24 24),(R Z5221 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2365 38),Z5890,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3261 127),Z6808,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),(R Z7739 u118 118),(R u79 Z752 79)⟩,⟨Z1848,Z5430,Z1848,Z1848⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6122,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3460,(R Z6922 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z174,Z3729,(R Z7111 u104 104),Z174⟩,⟨Z1260,(R Z5009 u76 76),Z1260,Z1260⟩,⟨Z2049,Z5594,Z2049,Z2049⟩,⟨(R u113 Z2946 113),Z6480,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4211 u84 84),Z7387,(R u65 Z446 65)⟩,⟨Z1411,Z5124,Z1411,Z1411⟩,⟨Z2255,Z5742,Z2255,Z2255⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4800,Z7655,(R u79 Z646 79)⟩,⟨Z1736,(R Z5246 u84 84),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6834 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4911 u76 76),Z7756,(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),Z5470,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z6972 u70 70),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6996 u70 70),(R u65 Z24 65)⟩,⟨Z963,(R Z4952 u76 76),Z7795,Z963⟩,⟨(R u38 Z1934 38),Z5520,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3793,Z7136,(R Z268 u22 22)⟩,⟨Z1301,(R Z5046 u76 76),Z1301,Z1301⟩,⟨Z2140,Z5639,Z2140,Z2140⟩,⟨(R u124 Z2995 124),(R Z6544 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z502,(R Z4657 u106 106),(R (R Z7484 u85 85) u118 118),Z502⟩,⟨(R Z1496 u94 94),Z5152,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨Z3201,(R Z6726 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z696,Z4834,(R (R Z7695 u94 94) u118 118),Z696⟩,⟨Z1815,(R Z5273 u84 84),Z1815,Z1815⟩,⟨(R Z2505 u104 104),(R Z6056 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z6861 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3633,(R (R Z7019 u70 70) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1044 u22 22),(R Z4973 u76 76),(R (R Z7832 u104 104) u118 118),(R Z1044 u22 22)⟩,⟨Z1998,Z5541,Z1998,Z1998⟩,⟨(R u127 Z2834 127),(R Z6408 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,Z7163,(R u79 Z344 79)⟩,⟨Z1343,(R Z5068 u84 84),Z1343,Z1343⟩,⟨Z2156,Z5684,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6590,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4750 u76 76),(R Z7610 u118 118),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5186,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2353 38),(R Z5842 u106 106),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3249 127),Z6767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4856,(R (R Z7725 u94 94) u118 118),(R u15 Z736 15)⟩,⟨Z1832,(R Z5304 u84 84),Z1832,Z1832⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6090 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3432,(R Z6883 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7063,Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4995 u76 76) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2037,(R Z5569 u106 106),Z2037,Z2037⟩,⟨(R Z2885 u24 24),Z6454,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4053 u76 76) u84 84),(R (R Z7351 u94 94) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1392,Z5105,Z1392,Z1392⟩,⟨Z2237,(R Z5725 u106 106),Z2237,Z2237⟩,⟨(R u124 Z3116 124),(R Z6640 u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z587,(R Z4771 u84 84),(R (R Z7641 u94 94) u118 118),Z587⟩,⟨(R u88 Z1649 88),(R Z5225 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2377,(R Z5956 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3267 63),Z6815,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4888 u106 106),Z7743,(R u79 Z757 79)⟩,⟨Z1858,Z5442,Z1858,Z1858⟩,⟨(R u49 Z2596 49),Z6130,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R Z6929 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3739,(R Z7116 u118 118),(R Z190 u84 84)⟩,⟨Z1267,(R Z5015 u76 76),Z1267,Z1267⟩,⟨Z2089,(R Z5601 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R Z6494 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4227 u84 84) u106 106),(R (R Z7421 u85 85) u118 118),(R u65 Z452 65)⟩,⟨(R u124 Z1427 124),(R Z5131 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2266 u60 60),Z5747,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u127 Z3154 127),Z6686,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4810,(R Z7670 u104 104),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),(R (R Z5251 u84 84) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z6838 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z793 79),(R Z4916 u76 76),Z7760,(R u79 Z793 79)⟩,⟨Z1913,Z5485,Z1913,Z1913⟩,⟨Z2666,Z6244,Z2666,Z2666⟩,⟨Z3536,(R Z6977 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3601,(R Z7000 u70 70),Z35⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4958 u76 76),(R Z7810 u118 118),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1938 38),(R Z5525 u106 106),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2756 38),(R Z6310 u85 85),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7147,(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),(R Z5051 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2144,Z5651,Z2144,Z2144⟩,⟨(R Z3016 u106 106),Z6558,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4736 u76 76),(R Z7578 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1504,(R Z5165 u106 106),Z1504,Z1504⟩,⟨Z2339,Z5787,Z2339,Z2339⟩,⟨(R Z3226 u94 94),(R Z6730 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4839,(R Z7702 u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1820,(R Z5288 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2513 49),(R Z6063 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3392,(R (R Z6867 u104 104) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7026 u70 70),(R u1 Z91 1)⟩,⟨Z1129,(R Z4978 u76 76),Z7841,Z1129⟩,⟨Z2016,Z5546,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,Z3868,Z7171,Z354⟩,⟨Z1364,Z5088,Z1364,Z1364⟩,⟨Z2191,(R Z5692 u106 106),Z2191,Z2191⟩,⟨(R u124 Z3101 124),(R Z6604 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z567,Z4755,(R Z7621 u118 118),Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5208 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2357 38),(R Z5847 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),Z6775,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4863,(R Z7729 u94 94),(R u79 Z744 79)⟩,⟨Z1836,(R Z5311 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2544 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R Z6893 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3710,Z7097,Z152⟩,⟨Z1235,(R Z4999 u76 76),Z1235,Z1235⟩,⟨(R u38 Z2041 38),Z5578,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2912,Z6462,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),(R Z4089 u76 76),Z7356,(R u1 Z420 1)⟩,⟨Z1396,Z5110,Z1396,Z1396⟩,⟨Z2242,Z5731,Z2242,Z2242⟩,⟨(R u124 Z3120 124),(R Z6650 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z591,(R Z4776 u84 84),(R Z7645 u104 104),Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5978,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z6819,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4900,(R Z7748 u104 104),(R u15 Z761 15)⟩,⟨(R Z1865 u104 104),Z5451,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2621 113),(R Z6142 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3759,(R Z7123 u94 94),Z194⟩,⟨(R Z1283 u81 81),(R (R Z5029 u76 76) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2102,Z5609,Z2102,Z2102⟩,⟨Z2965,(R Z6512 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z463,(R Z4251 u84 84),(R Z7447 u85 85),Z463⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨(R u124 Z2276 124),Z5763,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3165 127),Z6698,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4815,(R Z7680 u118 118),Z669⟩,⟨Z1788,(R Z5257 u84 84),Z1788,Z1788⟩,⟨Z2465,(R Z6022 u118 118),Z2465,Z2465⟩,⟨Z3325,Z6842,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4922 u76 76) u84 84),(R Z7764 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5491 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u124 Z2678 124),(R Z6252 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3543,(R (R Z6982 u70 70) u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z6989 u70 70) u94 94),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4927 u76 76) u84 84),(R Z7776 u104 104),Z917⟩,⟨(R u38 Z1927 38),Z5507,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u124 Z2687 124),(R Z6268 u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,Z7129,(R u1 Z213 1)⟩,⟨Z1289,(R (R Z5036 u76 76) u106 106),Z1289,Z1289⟩,⟨(R Z2131 u106 106),(R Z5625 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2986 u60 60),(R Z6530 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z480,(R Z4395 u106 106),(R Z7452 u85 85),Z480⟩,⟨Z1469,Z5143,Z1469,Z1469⟩,⟨Z2316,(R Z5769 u106 106),Z2316,Z2316⟩,⟨Z3194,(R Z6713 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z689,Z4821,(R Z7688 u94 94),Z689⟩,⟨Z1799,(R Z5263 u84 84),Z1799,Z1799⟩,⟨Z2479,(R Z6038 u70 70),Z2479,Z2479⟩,⟨Z3351,Z6847,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7012 u70 70),(R u1 Z42 1)⟩,⟨Z990,(R Z4965 u76 76),(R Z7822 u104 104),Z990⟩,⟨(R u38 Z1943 38),Z5532,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R (R Z6342 u85 85) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R Z7155 u104 104),(R u79 Z328 79)⟩,⟨(R u82 Z1323 82),(R Z5060 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2149,Z5659,Z2149,Z2149⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6564 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4741 u76 76),(R Z7587 u94 94),(R u15 Z517 15)⟩,⟨Z1513,(R Z5173 u106 106),Z1513,Z1513⟩,⟨Z2345,Z5825,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6738,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4848,(R (R Z7715 u94 94) u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨Z1825,(R (R Z5294 u84 84) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R (R Z6075 u70 70) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z6875,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R (R Z7032 u70 70) u118 118),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R Z4986 u76 76),(R Z7848 u118 118),(R u88 Z1161 88)⟩,⟨Z2029,Z5560,Z2029,Z2029⟩,⟨Z2855,Z6438,Z2855,Z2855⟩⟩,⟨⟨Z375,Z3880,Z7333,Z375⟩,⟨Z1371,Z5096,Z1371,Z1371⟩,⟨Z2215,Z5706,Z2215,Z2215⟩,⟨(R u124 Z3109 124),Z6620,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z577,(R Z4761 u106 106),(R Z7632 u118 118),Z577⟩,⟨Z1618,(R (R Z5215 u84 84) u106 106),Z1618,Z1618⟩,⟨(R u38 Z2362 38),Z5861,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3258 127),(R Z6790 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4879,Z7736,(R u79 Z749 79)⟩,⟨Z1844,Z5426,Z1844,Z1844⟩,⟨(R u113 Z2570 113),(R Z6110 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z6900 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z163,Z3722,Z7106,Z163⟩,⟨Z1256,(R Z5006 u76 76),Z1256,Z1256⟩,⟨(R u38 Z2046 38),Z5590,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2932 49),Z6474,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4197 u84 84),(R Z7380 u104 104),(R u65 Z437 65)⟩,⟨Z1405,Z5116,Z1405,Z1405⟩,⟨Z2249,(R Z5737 u106 106),Z2249,Z2249⟩,⟨(R u63 Z3125 63),(R Z6666 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4781 u84 84),(R Z7650 u118 118),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5240 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5988 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6829 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4908 u76 76),(R Z7753 u104 104),(R u15 Z766 15)⟩,⟨(R Z1870 u104 104),Z5460,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2633 113),Z6158,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3514,(R (R Z6969 u70 70) u118 118),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z6993 u70 70),(R u65 Z19 65)⟩,⟨Z960,(R (R Z4933 u76 76) u84 84),Z7788,Z960⟩,⟨(R u38 Z1931 38),(R Z5514 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2706 49),(R Z6286 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3771,Z7133,(R u38 Z251 38)⟩,⟨Z1295,(R (R Z5041 u76 76) u106 106),Z1295,Z1295⟩,⟨Z2137,(R Z5634 u106 106),Z2137,Z2137⟩,⟨Z2990,Z6538,Z2990,Z2990⟩⟩,⟨⟨Z484,(R Z4527 u106 106),(R (R (R Z7472 u85 85) u104 104) u118 118),Z484⟩,⟨Z1492,Z5149,Z1492,Z1492⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨Z3198,(R Z6721 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4826,(R Z7692 u94 94),Z693⟩,⟨Z1812,(R Z5269 u84 84),Z1812,Z1812⟩,⟨(R Z2502 u104 104),(R Z6050 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3357,(R Z6854 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7016 u70 70) u104 104),(R u65 Z65 65)⟩,⟨(R Z995 u24 24),(R Z4969 u76 76),(R (R Z7828 u104 104) u118 118),(R Z995 u24 24)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6402,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7159,(R u79 Z340 79)⟩,⟨(R u82 Z1334 82),(R Z5065 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2153,Z5669,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6580,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4746 u76 76),(R Z7595 u118 118),(R u15 Z531 15)⟩,⟨(R Z1522 u22 22),Z5179,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u38 Z2350 38),(R Z5838 u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),Z6745,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4853,(R (R Z7721 u94 94) u118 118),(R u15 Z731 15)⟩,⟨Z1829,(R Z5300 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2530 113),(R Z6084 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z6879 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R Z7057 u94 94),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4991 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u38 Z2034 38),(R Z5566 u106 106),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2882 u24 24),Z6448,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3886,(R (R Z7346 u94 94) u104 104),(R Z379 u24 24)⟩,⟨Z1388,Z5102,Z1388,Z1388⟩,⟨Z2224,Z5713,Z2224,Z2224⟩,⟨(R u124 Z3113 124),(R Z6632 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z582,Z4767,(R Z7638 u94 94),Z582⟩,⟨Z1629,(R Z5222 u84 84),Z1629,Z1629⟩,⟨(R u38 Z2366 38),Z5915,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3263 127),Z6809,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4884 u106 106),Z7740,(R u79 Z753 79)⟩,⟨Z1852,Z5431,Z1852,Z1852⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6124,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3463,(R Z6924 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z180,Z3730,Z7112,Z180⟩,⟨Z1262,(R Z5011 u76 76),Z1262,Z1262⟩,⟨Z2050,Z5595,Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R Z6486 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4213 u84 84),(R Z7390 u118 118),(R u65 Z447 65)⟩,⟨(R Z1418 u60 60),Z5126,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2257,Z5743,Z2257,Z2257⟩,⟨(R u127 Z3151 127),Z6676,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4802,(R Z7665 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5247 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6835 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4913 u76 76),(R Z7757 u118 118),(R u79 Z787 79)⟩,⟨Z1891,Z5472,Z1891,Z1891⟩,⟨Z2645,(R Z6234 u85 85),Z2645,Z2645⟩,⟨Z3522,(R Z6974 u70 70),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6997 u70 70),(R u65 Z25 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4953 u76 76),(R Z7799 u104 104),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1935 38),Z5521,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),(R Z6298 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3794,(R Z7138 u104 104),Z300⟩,⟨Z1304,(R Z5047 u76 76),Z1304,Z1304⟩,⟨Z2141,Z5640,Z2141,Z2141⟩,⟨(R u124 Z3002 124),Z6546,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4659 u106 106),(R (R Z7488 u85 85) u118 118),(R Z506 u76 76)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5153,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2330,Z5780,Z2330,Z2330⟩,⟨Z3209,(R Z6727 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z697,Z4835,(R Z7696 u94 94),Z697⟩,⟨Z1817,(R Z5274 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2509 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3376,(R Z6863 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R (R Z7020 u70 70) u104 104) u118 118),Z88⟩,⟨(R Z1045 u22 22),(R Z4974 u76 76),(R Z7835 u118 118),(R Z1045 u22 22)⟩,⟨Z2001,Z5543,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7165 u118 118),(R u79 Z346 79)⟩,⟨Z1349,(R Z5069 u84 84),Z1349,Z1349⟩,⟨Z2159,(R Z5688 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3063 127),(R Z6596 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4751 u84 84),(R Z7615 u104 104),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5187,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2354,(R Z5843 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z6768 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4858,(R Z7726 u94 94),(R u15 Z741 15)⟩,⟨Z1833,(R Z5306 u84 84),Z1833,Z1833⟩,⟨Z2541,(R Z6092 u70 70),Z2541,Z2541⟩,⟨Z3433,(R Z6885 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z7067,Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4996 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2038,(R Z5571 u106 106),Z2038,Z2038⟩,⟨(R u88 Z2892 88),Z6456,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z406,(R (R Z4055 u76 76) u84 84),(R Z7352 u94 94),Z406⟩,⟨Z1393,Z5107,Z1393,Z1393⟩,⟨Z2238,Z5727,Z2238,Z2238⟩,⟨(R u124 Z3117 124),(R (R Z6646 u104 104) u118 118),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z588,(R Z4772 u84 84),(R Z7642 u94 94),Z588⟩,⟨(R u88 Z1650 88),(R (R Z5228 u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2378,Z5958,Z2378,Z2378⟩,⟨(R u63 Z3268 63),(R Z6816 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4891,Z7744,Z758⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨(R u49 Z2597 49),Z6132,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z6930 u70 70) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3741,Z7117,(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,(R Z5017 u76 76),Z1268,Z1268⟩,⟨Z2090,Z5604,Z2090,Z2090⟩,⟨(R u113 Z2956 113),(R Z6496 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z4237 u84 84),(R Z7444 u85 85),Z455⟩,⟨(R u124 Z1433 124),Z5132,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2268 u60 60),Z5749,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u127 Z3162 127),Z6690,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4812,(R (R Z7671 u104 104) u118 118),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5253 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6012,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z6839,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z794 79),(R Z4917 u76 76),(R Z7761 u118 118),(R u79 Z794 79)⟩,⟨Z1917,(R Z5488 u106 106),Z1917,Z1917⟩,⟨Z2670,Z6246,Z2670,Z2670⟩,⟨Z3539,(R Z6978 u70 70),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3602,(R (R Z7002 u70 70) u104 104),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R (R Z4959 u76 76) u106 106),(R Z7813 u118 118),(R Z969 u81 81)⟩,⟨(R u38 Z1939 38),Z5526,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2764,(R Z6312 u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z7150 u118 118),(R u15 Z309 15)⟩,⟨(R u82 Z1316 82),(R Z5053 u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2145,Z5653,Z2145,Z2145⟩,⟨(R u63 Z3030 63),Z6560,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4737 u76 76),(R (R Z7581 u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1506,Z5168,Z1506,Z1506⟩,⟨Z2340,(R Z5817 u106 106),Z2340,Z2340⟩,⟨(R (R Z3227 u94 94) u118 118),Z6732,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z719 u70 70),Z4841,(R (R Z7710 u94 94) u118 118),(R Z719 u70 70)⟩,⟨Z1821,(R Z5289 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2515 49),(R Z6064 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z6868 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7027 u70 70),(R u1 Z92 1)⟩,⟨Z1141,(R Z4979 u76 76),(R Z7842 u118 118),Z1141⟩,⟨(R Z2024 u104 104),Z5547,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6418,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z360,Z3874,(R Z7172 u118 118),Z360⟩,⟨Z1366,Z5089,Z1366,Z1366⟩,⟨Z2210,Z5694,Z2210,Z2210⟩,⟨(R u124 Z3105 124),Z6608,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z568,Z4756,Z7622,Z568⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5209 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z5849 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6783 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4864,(R (R Z7730 u94 94) u118 118),(R u79 Z745 79)⟩,⟨Z1837,Z5418,Z1837,Z1837⟩,⟨(R u49 Z2546 49),(R Z6098 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R (R Z6894 u70 70) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3715,(R Z7100 u104 104),Z158⟩,⟨Z1236,(R Z5001 u76 76),Z1236,Z1236⟩,⟨(R u38 Z2042 38),Z5581,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2920 49),(R Z6466 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4091 u76 76),(R Z7360 u118 118),(R u1 Z423 1)⟩,⟨Z1397,Z5111,Z1397,Z1397⟩,⟨Z2243,(R Z5732 u106 106),Z2243,Z2243⟩,⟨(R u124 Z3121 124),(R Z6652 u104 104),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨Z618,(R (R Z4777 u84 84) u106 106),Z7646,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5980,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6820,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4902,(R Z7749 u104 104),(R u15 Z762 15)⟩,⟨(R Z1866 u104 104),Z5454,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2622 113),Z6146,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,(R Z7124 u94 94),(R u1 Z195 1)⟩,⟨(R Z1285 u81 81),(R Z5030 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2107,(R Z5610 u106 106),Z2107,Z2107⟩,⟨Z2971,(R Z6514 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z471,Z4375,(R Z7448 u85 85),Z471⟩,⟨Z1453,Z5138,Z1453,Z1453⟩,⟨(R u124 Z2285 124),Z5764,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3166 127),(R Z6702 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4816,Z7682,Z671⟩,⟨Z1789,(R Z5258 u84 84),Z1789,Z1789⟩,⟨Z2475,(R Z6024 u118 118),Z2475,Z2475⟩,⟨Z3327,Z6843,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4923 u76 76) u84 84),Z7765,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5493 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2679,Z6254,Z2679,Z2679⟩,⟨Z3553,(R (R Z6984 u70 70) u94 94),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36022 ok36022)
