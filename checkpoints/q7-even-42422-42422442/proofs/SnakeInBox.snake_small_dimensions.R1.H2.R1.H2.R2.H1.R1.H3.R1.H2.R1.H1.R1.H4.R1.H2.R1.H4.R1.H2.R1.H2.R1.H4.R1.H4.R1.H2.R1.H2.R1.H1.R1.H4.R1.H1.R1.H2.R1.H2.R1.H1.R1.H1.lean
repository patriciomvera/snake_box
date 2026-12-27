import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s30651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 8265060184905422045248) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927719) (lf 8707908145663846449220) (lf 7449927719) (lf 7449927719))) (node (node (lf 6346382602072256233604) (lf 7822122127965194256400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 9297969747952281223198) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322848423588385046542) (lf 13288824902) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2007157)) (node (node (lf 99516071190661) (lf 112159850332176) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 1753174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719085)) (node (node (lf 121506572181645) (lf 98966247473176) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 130857453863016) (lf 8523620447) (lf 8523620447)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 100066027552796) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 9372081002112122585152) (lf 128106595147973) (lf 128106595147973)) (lf 197919140266084)) (node (node (lf 96217938911371) (lf 95667175669776) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1130493675819008012) (lf 123709085524113) (lf 123709085524113)) (lf 139104664461493)) (node (node (lf 30238650327059) (lf 6420169582758764707864) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639129) (lf 9297969755648862617644) (lf 12416639129) (lf 12416639129)) (node (lf 6510256153) (lf 135249997512726) (lf 6510256153) (lf 6510256153)) (lf 9445881521099197104318)) (node (node (lf 2080612369) (lf 9298023787849274884120) (lf 2080612369) (lf 2080612369)) (node (lf 12819292319) (lf 7527136372163099492404) (lf 12819292319) (lf 12819292319)) (node (lf 794705) (lf 6789140486433576091660) (lf 794705) (lf 794705)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7896161312436369653788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 117661971955796) (lf 42336231399437) (lf 42336231399437)) (lf 9224444023324234301610)) (node (node (lf 44533509398541) (lf 9371720687753653223440) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 1130504673351368752) (lf 64327135158341) (lf 64327135158341)) (lf 16577781943)) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 9298077842039919706156) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 129754184122416) (lf 1826971) (lf 1826971)) (lf 1157564759124213952)) (node (node (lf 6509764625) (lf 123155503644696) (lf 6509764625) (lf 6509764625)) (node (lf 869299194305118384) (lf 123157382692916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 8707655918795945803798) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 81000834017446539126980612) (lf 6715299469142098378768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 1294366) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 10403037198) (lf 130306155323533) (lf 130306155323533)) (lf 8523735087)) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 81373255860236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999036600)) (node (node (lf 466969) (lf 94568200896536) (lf 466969) (lf 466969)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 134153572876356) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 1026919682631049348) (lf 105563585773596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 9298077847537477845046) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 8560172052492199690288) (lf 16443580645) (lf 16443580645)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 7895990175650529263644) (lf 15771984011) (lf 15771984011)) (node (lf 126458200121478) (lf 7896161332227578953792) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040927463) (lf 8707908146763358076998) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 9371648630159615164432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 9371765731446508404766) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 15570526312) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 117108525670533) (lf 116557896908816) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 139654889193596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 130851816718356) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345000124)) (node (node (lf 990895282651873420) (lf 7527091320773662916632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 9371900848231422787630) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 134156257230956) (lf 6376054815) (lf 6376054815)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3211639) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 7527136358968959959068) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 138551887888456) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 197919140249672)) (node (node (lf 783705509597364358) (lf 112159850332176) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412517) (lf 9298122870339612098590) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1062927584632987662) (lf 1728595) (lf 1728595)) (lf 69826975260727)) (node (node (lf 87421443301523) (lf 7895909108658213191704) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 100067101294636) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054011318296) (lf 130852890460196) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 70927023841345)) (node (node (lf 4362330137) (lf 9298059816646293913624) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 105565196386356) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474257) (lf 9076689873965052117004) (lf 141302345474257) (lf 141302345474257)) (lf 3359031))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9298122869240100470812) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 138552693194836) (lf 59928551661581) (lf 59928551661581)) (lf 13429720636300764741676)) (node (node (lf 114910844559503) (lf 7822203192758487072784) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1130531062167699512) (lf 5704818709) (lf 5704818709)) (lf 16577896681)) (node (node (lf 7896026205551489900690) (lf 100065759117336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 140749300564016) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 29140078338053) (lf 86871887822876) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231119024) (lf 9372080995515052818484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 133056612319460) (lf 6789194542823244169252) (lf 133056612319460) (lf 133056612319460)) (lf 3260741))) (node (node (node (lf 95118293049483) (lf 8264825971336519286800) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 7822194193255813709854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 10403102742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712696983726)) (node (node (lf 46732801155093) (lf 9297978747454954586128) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 139650862661696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 129751768203276) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 101165338640532) (lf 6715398552731947221016) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107741) (lf 9297978763947629002798) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 127556637229126) (lf 16980386013) (lf 16980386013)) (lf 3440927)) (node (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964864197) (lf 9371900852629469298742) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 8781713125362212110384) (lf 15906676933) (lf 15906676933)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 7084360458003596869660) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416071) (lf 8265105220901695832128) (lf 5436416071) (lf 5436416071)) (node (lf 16577847527) (lf 9445804936808404729936) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 7084261372214724771856) (lf 2080514063) (lf 2080514063)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 15973179502) (lf 6510223433) (lf 6510223433)) (lf 16443662517)) (node (node (lf 7822230220957885309074) (lf 123154966773776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 7895990184446622285868) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 96767089967126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023792239)) (node (node (lf 86441664369572064459407374) (lf 9297978751853001097240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 123156980039726) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 140753461313646) (lf 15101321431) (lf 15101321431)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3342711) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (lf 1925227)) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130531059751780372) (lf 14295916691) (lf 14295916691)) (lf 13798700558169410289718)) (node (node (lf 100615985504407) (lf 9371648634557661675544) (lf 100615985504407) (lf 100615985504407)) (node (lf 352283) (lf 7896071249239915102252) (lf 352283) (lf 352283)) (node (lf 1827037) (lf 96768163708966) (lf 1827037) (lf 1827037)) (lf 141304359002337)) (node (node (lf 6510092319) (lf 9371864807339775852568) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 7822338320538517733428) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942032) (lf 7674638246268285353998) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 139648446742556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 139652339056726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573)) (node (node (lf 114361021636750) (lf 9371729694952907980816) (lf 114361021636750) (lf 114361021636750)) (node (lf 134702859460757) (lf 109963242962996) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 1130537662458789992) (lf 134704470319301) (lf 134704470319301)) (lf 16577798329)) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 9298167914032467279916) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 130854232637496) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1315106070263537668) (lf 7822131141761518780444) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11953940561512800755716) (lf 105565330604086) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258181) (lf 9445795905419894161444) (lf 7047258181) (lf 7047258181)) (lf 3260743))) (node (node (node (lf 112709673787525) (lf 5829873768000938803216) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 7527055295275178770462) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 11141341222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913395)) (node (node (lf 99516071190675) (lf 7822284257551779889168) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 138551887888456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 107761669537806) (lf 5839052823) (lf 5839052823)) (lf 2056435)) (node (node (lf 253979) (lf 7895990173451506008088) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 7822284274044454305838) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 135253218738246) (lf 14832803997) (lf 14832803997)) (lf 3178789)) (node (node (lf 126455515504774) (lf 7084324429206577840156) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276964839556) (lf 138550679928886) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 7674737355146901635140) (lf 15369543845) (lf 15369543845)) (lf 3424599)))) (node (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 9371756723147742019612) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 9298167925027583557696) (lf 57729796874309) (lf 57729796874309)) (lf 16577781927)) (node (node (lf 96216999387275) (lf 8264852992934283558928) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 8265060166213724373022) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 16510050422) (lf 53331750395921) (lf 53331750395921)) (lf 16980549813)) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7822230229749414133804) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272585) (lf 114359276273686) (lf 6510272585) (lf 6510272585)) (lf 141304358953199)) (node (node (lf 999903581552459926) (lf 7822284261949826400280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 8781289767206029213708) (lf 14967038111) (lf 14967038111)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 7822338307344378200092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 9298167931624653324364) (lf 15772246155) (lf 15772246155)) (lf 15906726091)) (node (node (lf 3288473615) (lf 7527046280379342618640) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 98967589650476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 1130531060959739942) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 118209782161559) (lf 7084261376612771282968) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 9371810775139363586092) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 107763951239216) (lf 1810587) (lf 1810587)) (lf 17249050849)) (node (node (lf 4362313745) (lf 9371900836136794882072) (lf 4362313745) (lf 4362313745)) (node (lf 96718788228421268288241712) (lf 116560312827956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 8781532962685419290638) (lf 942181) (lf 942181)) (lf 3522875))) (node (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155279) (lf 100066161770526) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886871693) (lf 139654889193596) (lf 130305886871693) (lf 130305886871693)) (lf 1067481769849749676)) (node (node (lf 12013707411) (lf 8264952072126085890064) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1490998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1130534364192292972) (lf 121510330671253) (lf 121510330671253)) (lf 17248886969)) (node (node (lf 3825410071) (lf 7084324427007554584600) (lf 3825410071) (lf 3825410071)) (node (lf 4362575917) (lf 9372080991117006307372) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 114362363281476) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 98967590576260) (lf 9297870667660967264284) (lf 98967590576260) (lf 98967590576260)) (node (lf 125907840344261) (lf 7822338321638029361206) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8707691961886615994416) (lf 7852564549) (lf 7852564549)) (lf 3391821))) (node (node (node (lf 95118293049477) (lf 6641530507245635469328) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 9371729702649489375262) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449747471) (lf 12349300792) (lf 7449747471) (lf 7449747471)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 9371810759746200797200) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 117661971955796) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 82473304375316) (lf 65427317907527) (lf 65427317907527)) (lf 114852675792889672658419772)) (node (node (lf 1269899) (lf 7084360455804573614104) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 9371810776238875213870) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976408625308) (lf 130855843250256) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3309861)) (node (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 109964048269376) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9076689904751377694788) (lf 7047274567) (lf 7047274567)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 7379481341585722294300) (lf 15772000427) (lf 15772000427)) (node (lf 117661167575174) (lf 112163071557696) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986798663) (lf 9445795923012080205892) (lf 7986798663) (lf 7986798663))) (node (node (lf 7526974222789667537028) (lf 8264843985735028801552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 9371756724247253647390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322920488879407054862) (lf 16845946950) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727329169461)) (node (node (lf 117108257235077) (lf 9298077826646756917264) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 1835104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 114359142055956) (lf 135804653068487) (lf 135804653068487)) (lf 141304224653533)) (node (node (lf 846763051944411276) (lf 9297969744653746339864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 135255500439656) (lf 6510338079) (lf 6510338079)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3195253) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9297978754052024352796) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (lf 1621353597059760200)) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 9298113863140357341214) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 1130500272888872972) (lf 123159329734856) (lf 123159329734856)) (lf 139104664330421)) (node (node (lf 30238650327047) (lf 6641530511643681980440) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703129) (lf 7822239236948668891180) (lf 106115288703129) (lf 106115288703129)) (node (lf 5704851481) (lf 140747555733526) (lf 5704851481) (lf 5704851481)) (lf 9408965512754617893054)) (node (node (lf 4362330141) (lf 9371810764144247308312) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 1056865) (lf 6789194529629104635916) (lf 1056865) (lf 1056865)) (lf 3473717))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 116558702215196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 9298122900026426048596) (lf 59928551710733) (lf 59928551710733)) (lf 1941613)) (node (node (lf 5436219409) (lf 6641611572038928285712) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1409068) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1130533260654116912) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 9297870665461944008728) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 7896161321232462676012) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 130853695766576) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 6510092313) (lf 138548666662936) (lf 6510092313) (lf 6510092313)) (node (lf 9445602264933595545776) (lf 9371954894725486215220) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 9445624760937472376854) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 86321394720907) (lf 7084234350616960499728) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010555477762724118670) (lf 139648580960286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 16845488142) (lf 130306960629957) (lf 130306960629957)) (lf 140203773485231)) (node (node (lf 1220629) (lf 7527091316375616405520) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 96766418878476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753864818872)) (node (node (lf 101715094462613) (lf 9297933715856727310360) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 7527091332868290822190) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 135253084520516) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 7896161326730020814902) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560181059691454447664) (lf 15638241477) (lf 15638241477)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 95667980976156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9076870049835984470086) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 86871082516496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105564995960976) (lf 7527136360068471586846) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 16846225512) (lf 5436448841) (lf 5436448841)) (lf 112434676543674628493180980)) (node (node (lf 117110136348821) (lf 9298113855443775946768) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 134150351650836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513899808129212)) (node (node (lf 8117414155484147122316) (lf 7822239225953552613400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 135255768875116) (lf 1040479) (lf 1040479)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 7822284264148849655836) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839325892) (lf 139651399532616) (lf 127556839325892) (lf 127556839325892)) (lf 15638257865)) (node (node (lf 783713206245908618) (lf 116557896908816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412501) (lf 123155906297886) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (lf 65428660084791)) (node (node (lf 100615582834835) (lf 8264843990133075312664) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 9297978762848117375020) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 134151425392676) (lf 761931) (lf 761931)) (lf 70927023611969)) (node (node (lf 6509813785) (lf 7822338305145354944536) (lf 6509813785) (lf 6509813785)) (node (lf 9371810785588483047582) (lf 9298023803242437673012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 8707800028486463782924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424567))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 9371909845535072895004) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 139652204838996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639757)) (node (node (lf 114910844559501) (lf 8264925050528321617936) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 1425454) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433429) (lf 1130533261190987832) (lf 7852433429) (lf 7852433429)) (lf 16577896633)) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 9298122878036193493036) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 108863999754296) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 55528894341157) (lf 6420178592157042720796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620096901296) (lf 7527136373262611120182) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 9445525689442251440164) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 112710479093899) (lf 83572547584016) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 94568603549726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 16845553686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131407344877742)) (node (node (lf 46732801187861) (lf 9371765723749927010320) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 116561655005256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151175) (lf 130851279847436) (lf 5839151175) (lf 5839151175)) (lf 1007723)) (node (node (lf 12349284502) (lf 7084333434206809341976) (lf 12349284502) (lf 12349284502)) (node (lf 12953559221) (lf 9371765740242601426990) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 129755660517446) (lf 15101304989) (lf 15101304989)) (lf 3473695)) (node (node (lf 127005875364007) (lf 139648446742556) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284611965060) (lf 117659958689846) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676901) (lf 8707746009480191049784) (lf 15906676901) (lf 15906676901)) (lf 3391829)))) (node (node (node (node (lf 80273610948740) (lf 3228009) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055082509) (lf 7527082315773431414812) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 117660629778496) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 9445804952201567518828) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 7526983229984559317008) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 16846274670) (lf 5436416017) (lf 5436416017)) (lf 139104664576181)) (node (node (lf 7822230218758660702340) (lf 9298167898639304491024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 95669054717996) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272597) (lf 101165136543766) (lf 6510272597) (lf 6510272597)) (lf 115457138711704186634616894)) (node (node (lf 105014031999119) (lf 9371765728147973521432) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 140753863966836) (lf 17114603743) (lf 17114603743)) (lf 3408175))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 9298023790048298139676) (lf 130304812916909) (lf 130304812916909)) (node (lf 630859) (lf 9371900864724097204300) (lf 630859) (lf 630859)) (lf 7449976939)) (node (node (lf 1140973581) (lf 6641602564839673528336) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 139648580960286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1130500274499485732) (lf 16309215443) (lf 16309215443)) (lf 17114783987)) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 8265006130714777223212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 129753513033766) (lf 1810643) (lf 1810643)) (lf 17249067233)) (node (node (lf 1946361873) (lf 7896161310237346398232) (lf 1946361873) (lf 1946361873)) (node (lf 70922862534705) (lf 8265060178308352278580) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589668560) (lf 8707655914397899292686) (lf 140752589668560) (lf 140752589668560)) (lf 3391803))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 9372080982320913285148) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 9372081014206750490710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127393965)) (node (node (lf 114361021636748) (lf 7084360451406527102992) (lf 114361021636748) (lf 114361021636748)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 1130538761970434152) (lf 117112149942421) (lf 117112149942421)) (lf 17248985321)) (node (node (lf 1677910037) (lf 6420241640352802766872) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150015983770) (lf 9371954890327439704108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 134152767569976) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 10773348927599370608644) (lf 7895918118056491204636) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940565910847266820) (lf 9298023804341949300790) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258149) (lf 7674638259462424887334) (lf 7047258149) (lf 7047258149)) (lf 3293511))) (node (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365777) (lf 7895990176750040891422) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436432455) (lf 16845684774) (lf 5436432455) (lf 5436432455)) (lf 16577896691)) (node (node (lf 117108257235091) (lf 8265006115321614434320) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667543) (lf 114358739402766) (lf 7986667543) (lf 7986667543)) (lf 2056427)) (node (node (lf 1286299) (lf 95667712540696) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 7896071250339426730030) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 140750776959046) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 126456052375686) (lf 7527046286976412385308) (lf 126456052375686) (lf 126456052375686)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8560181070686570725444) (lf 1892455) (lf 1892455)) (lf 3211609)))) (node (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 7084369465202851627036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 9371954901322555981888) (lf 7047028805) (lf 7047028805)) (lf 15503777959)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 112160789856286) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 16846340214) (lf 123709085556937) (lf 123709085556937)) (lf 16443547861)) (node (node (lf 30238650343447) (lf 9372080975723843518480) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 7896017206044386557996) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 127553416003606) (lf 6510272537) (lf 6510272537)) (lf 9445881521099734106334)) (node (node (lf 999903581552459918) (lf 7896071238244798824472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 100067638165556) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 7674512144379207122956) (lf 17114587295) (lf 17114587295)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 7896125283639350624284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128656552321162) (lf 9371954907919625748556) (lf 128656552321162) (lf 128656552321162)) (lf 15906726059)) (node (node (lf 44533509398543) (lf 7822194185559232315408) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025196665124454420) (lf 105564659515436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933445) (lf 1062940778772611099) (lf 5704933445) (lf 5704933445)) (lf 17114783959)) (node (node (lf 100615985488019) (lf 7526983234382605828120) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 108863462883376) (lf 1827027) (lf 1827027)) (lf 17249050817)) (node (node (lf 6509797393) (lf 117657945423896) (lf 6509797393) (lf 6509797393)) (node (lf 106115691389105) (lf 9298113875234985246772) (lf 106115691389105) (lf 106115691389105)) (node (lf 1594336947366314084) (lf 8781713106670514438158) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3350935))) (node (node (node (lf 42333143965709) (lf 6346364587667236257808) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458762415) (lf 105563719991326) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 2056219) (lf 121510062301381) (lf 121510062301381)) (lf 1135037413930401964)) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1153055653616320539) (lf 134704470204565) (lf 134704470204565)) (lf 140753999134952)) (node (node (lf 3825410069) (lf 7379472332187444281368) (lf 3825410069) (lf 3825410069)) (node (lf 4362575901) (lf 7084360467899201519662) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 127556503011396) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 125356406571173) (lf 9371657643955939688476) (lf 125356406571173) (lf 125356406571173)) (node (lf 112713432342661) (lf 7896125297933001785398) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 8781478938181588418608) (lf 7852564517) (lf 7852564517)) (lf 3457357))) (node (node (node (lf 112710479093893) (lf 7084252365015470014480) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698375) (lf 16845832248) (lf 7449698375) (lf 7449698375)) (lf 16577880243)) (node (node (lf 86321931657349) (lf 109960827043856) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 1736788) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 90169885884436) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 7527082313574408159256) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 135253889826896) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 3020251147) (lf 9297933718055750565916) (lf 3020251147) (lf 3020251147)) (node (lf 118210990497927) (lf 9371846814931498893376) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9445624786226239815748) (lf 7047274535) (lf 7047274535)) (lf 3391835))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3514795) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745452171) (lf 7527055294175667142684) (lf 11745452171) (lf 11745452171)) (node (lf 126457260597382) (lf 9298077853035035983936) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798631) (lf 8560226107782356140102) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 85771570872336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 7084369466302363254814) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407022094) (lf 13959913552) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 13724936101522781798484)) (node (node (lf 117110136316053) (lf 9371864802941729341456) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 2064508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 127553281785876) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131228)) (node (node (lf 990878240020267148) (lf 9371756720948718764056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 116559910174766) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 140753058660456) (lf 778327) (lf 778327)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 9371765730346996776988) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (lf 1621353597059760200)) (node (node (lf 6420178585566483398790) (lf 100065222246416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 9371900839435329765406) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912656949392) (lf 1130533258238197772) (lf 114912656949392) (lf 114912656949392)) (lf 9298262528114529304756)) (node (node (lf 47832447049751) (lf 7084252369413516525592) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 6510157849) (lf 96768029491236) (lf 6510157849) (lf 6510157849)) (lf 2105473)) (node (node (lf 6509813789) (lf 7527172385566955733016) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 9445525676248111906828) (lf 8657838161) (lf 8657838161)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9371909876321398472788) (lf 44535388872717) (lf 44535388872717)) (lf 68726792478797)) (node (node (lf 97316511015053) (lf 7084333429808762830864) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 1130537658700693552) (lf 64327135158293) (lf 64327135158293)) (lf 9372058511608756486326)) (node (node (lf 6715326495144419672198) (lf 9371657641756916432920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 116559775957036) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 134152230699056) (lf 2056403) (lf 2056403)) (lf 3285391)) (node (node (lf 6510092305) (lf 139648178307096) (lf 6510092305) (lf 6510092305)) (node (lf 1153027620231151800) (lf 138550545711156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8781587010278994346006) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 95117487743115) (lf 7526956208386795044880) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 6641602572536254922782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 10403086356) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 7822239221555506102288) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1572928) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 101164465455116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 101165338640532) (lf 9371720692151699734552) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094009373) (lf 7822239238048180518958) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 140750642741316) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 1324114368627269638) (lf 123155772080156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747289221) (lf 116560447045686) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 8707800048277673082928) (lf 15638241445) (lf 15638241445)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 116561118134336) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 9445840960107865620550) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 6420178585559972954128) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 7822284265248361283614) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 15838961772) (lf 6510223437) (lf 6510223437)) (lf 16980549875)) (node (node (lf 6641530511650192507012) (lf 9371900831738748370960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 7379481350381815316524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 135249863294996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9335178535360133824700)) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298122879135705120814) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 140753327095916) (lf 778271) (lf 778271)) (lf 3506477))) (node (node (node (lf 882795696851353733) (lf 3277175) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390243469) (lf 7896071240443822080028) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309112518) (lf 7896161338824648720460) (lf 127557309112518) (lf 127557309112518)) (lf 15638241481)) (node (node (lf 783713206245908614) (lf 1179664) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 9298167906335885885470) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (lf 69826975031351)) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 7527136367765052981292) (lf 417835) (lf 417835)) (node (lf 680011) (lf 135250937036836) (lf 680011) (lf 680011)) (lf 70926889394241)) (node (node (lf 4362330129) (lf 112160387203096) (lf 4362330129) (lf 4362330129)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 8781713105571002810380) (lf 123709958095056) (lf 123709958095056)) (lf 3178809))) (node (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 9372081013107238862932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127639725)) (node (node (lf 96766755192972) (lf 95667175669776) (lf 96766755192972) (lf 96766755192972)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 1130531062973005892) (lf 64327135043605) (lf 64327135043605)) (lf 17249001705)) (node (node (lf 7896026205551489900678) (lf 117657945423896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 9371909854331165917228) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 114361557975096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 1315106070263595045) (lf 6641539521041959993372) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 86321394720901) (lf 9297843639466133225488) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 11007123492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654017663150)) (node (node (lf 83418980840614172431630340) (lf 7379562399781945344016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 117661166649416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667603) (lf 135249326424076) (lf 7986667603) (lf 7986667603)) (lf 2072827)) (node (node (lf 12349284500) (lf 7527055291976643887128) (lf 12349284500) (lf 12349284500)) (node (lf 12953559213) (lf 7379562416274619760686) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 130855172161606) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 100067236438150) (lf 6641602571436743295004) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026932878649892996) (lf 9298122883533751631926) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 7674737348549831868472) (lf 16443547845) (lf 16443547845)) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 7896017197248293535772) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 9371909865326282195008) (lf 7047028807) (lf 7047028807)) (lf 16040911015)) (node (node (lf 3154370575) (lf 7822131135164449013776) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 9371810767442782191646) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 16375832692) (lf 6510223377) (lf 6510223377)) (lf 16980549861)) (node (node (lf 7822230220957683957892) (lf 9371954874934276915216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405154423445291032) (lf 7084360466799689891884) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167561) (lf 107762206408726) (lf 5839167561) (lf 5839167561)) (lf 115457138711704186097745982)) (node (node (lf 855771350710796430) (lf 7379562404179991855128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 139649654702126) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 140753998184566) (lf 15101321375) (lf 15101321375)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577741) (lf 9371810766343270563868) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 117661435084876) (lf 15772262603) (lf 15772262603)) (lf 109412288176133265261412394)) (node (node (lf 26939175854093) (lf 6715389541134645952528) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 9372080983420424912926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130533259848810532) (lf 14430134419) (lf 14430134419)) (lf 16577880279)) (node (node (lf 100615582834823) (lf 6420178589958019465240) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 105564659515436) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 140748629475366) (lf 1810635) (lf 1810635)) (lf 17249067201)) (node (node (lf 4362313753) (lf 116558433779736) (lf 4362313753) (lf 4362313753)) (node (lf 8657575993) (lf 112162266251316) (lf 8657575993) (lf 8657575993)) (node (lf 140752589652176) (lf 8781442890692871716878) (lf 140752589652176) (lf 140752589652176)) (lf 3473723))) (node (node (node (lf 7453250302387237781643) (lf 5756068777307456864272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 138553498501216) (lf 114912724082885) (lf 114912724082885)) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 7527082309176361648144) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1474612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 1153059508886437992) (lf 134704470319253) (lf 134704470319253)) (lf 17248985273)) (node (node (lf 3825410071) (lf 6641602569237720039448) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 138550008840236) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 140749837434936) (lf 8389402717) (lf 8389402717)) (lf 3195157)) (node (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115702276) (lf 9371810780636921724982) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315693637) (lf 7231952435987167510576) (lf 7315693637) (lf 7315693637)) (lf 3342663))) (node (node (node (lf 112710479126669) (lf 6346382602065745772560) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622097) (lf 95668115193886) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747527) (lf 11812429872) (lf 7449747527) (lf 7449747527)) (lf 16443662547)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1671244) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 129751902421006) (lf 47834326425623) (lf 47834326425623)) (lf 2072701)) (node (node (lf 1302683) (lf 9297942723055982067736) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 127557308317776) (lf 14832738461) (lf 14832738461)) (lf 3227941)) (node (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839069255) (lf 7822320312737077985344) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 8707755023276515573828) (lf 7449944167) (lf 7449944167)) (lf 3277145)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 7527091322972686172188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 138551351017536) (lf 7047094345) (lf 7047094345)) (lf 9076870068535266164902)) (node (node (lf 96216999387271) (lf 9297870661063897497616) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 9298077834343338311710) (lf 16308920467) (lf 16308920467)) (node (lf 114912724066449) (lf 17181139072) (lf 114912724066449) (lf 114912724066449)) (lf 16443547829)) (node (node (lf 47830836387863) (lf 5829873772398985314328) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 8264952087519248678956) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839069209) (lf 129752439291926) (lf 5839069209) (lf 5839069209)) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 8265006119719660945432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9297978767246163886132) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8707529812508821061644) (lf 1843297) (lf 1843297)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 112160655638556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 138552156323916) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 3288473613) (lf 8264916043329066860560) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 112161729380396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852433491) (lf 1071947981182058534) (lf 7852433491) (lf 7852433491)) (lf 17114783927)) (node (node (lf 118208171532435) (lf 7822131139562495524888) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 7822338316140471222316) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 114361021104176) (lf 1827019) (lf 1827019)) (lf 141304224555201)) (node (node (lf 6510092317) (lf 9298122867041077215256) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744825) (lf 117659824472116) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 8781478922788425629716) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 42334217707533) (lf 6420151563962208682000) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221903) (lf 117658348077086) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 10403020812) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413527748780)) (node (node (lf 12013723795) (lf 9297969740255699828752) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 112163071557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1153059509825962102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999134904)) (node (node (lf 204821) (lf 7527046284777389129752) (lf 204821) (lf 204821)) (node (lf 8389140541) (lf 7527082325669036064814) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 129755526299716) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 125355869642884) (lf 94568469331996) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 9445561724836340236336) (lf 6778560549) (lf 6778560549)) (lf 3490125))) (node (node (node (lf 112711552835717) (lf 7379400270195359711248) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524526737) (lf 7527082316872943042590) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449665551) (lf 13154607172) (lf 7449665551) (lf 7449665551)) (lf 16309182643)) (node (node (lf 99516339658901) (lf 7822338300747308433424) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 138552693194836) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 96766955749396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852675792889672121417788)) (node (node (lf 85837127663780156267462668) (lf 7822230218754297856024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 7822338317239982850094) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 140751448047696) (lf 6510338135) (lf 6510338135)) (lf 3162407)) (node (node (lf 7181017131) (lf 9371720694350722990108) (lf 7181017131) (lf 7181017131)) (node (lf 127007083520135) (lf 7822338327135587500096) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 8560226106682844512324) (lf 7986864231) (lf 7986864231)) (lf 3473755))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 7822203199355556839452) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789254) (lf 9371864829330008408128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6912794663) (lf 9445669823322025230406) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582794) (lf 9297861653864642740240) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 100066161770526) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920488879004368910) (lf 16846028880) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 13724936101522781798452)) (node (node (lf 99516339626117) (lf 8265096187314162008080) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 2080894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 129752305074196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872513900345131196)) (node (node (lf 990895282651873428) (lf 7084369463003828371480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 9298113871936450363438) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 130857722298476) (lf 8523604055) (lf 8523604055)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3162487) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 7379562406379015110684) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699792580) (lf 117661166649416) (lf 114362699792580) (lf 114362699792580)) (lf 197919140266056)) (node (node (lf 711647915559436422) (lf 105562780467216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 29140480991253) (lf 117658348077086) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734800) (lf 747682759824424974) (lf 123159329734800) (lf 123159329734800)) (lf 2023543)) (node (node (lf 84023517546404981246148614) (lf 7526974227183351070744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 8264961094718503436332) (lf 12416622745) (lf 12416622745)) (node (lf 1549285556453179416) (lf 129753378816036) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 70927023841377)) (node (node (lf 2080579601) (lf 109961363914776) (lf 2080579601) (lf 2080579601)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 8707691942095406694412) (lf 141302345490641) (lf 141302345490641)) (lf 3522869))) (node (node (node (lf 891803995751956615) (lf 3359103) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941189349415) (lf 117658213859356) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 123159530176596) (lf 59928820162573) (lf 59928820162573)) (lf 68726792233005)) (node (node (lf 114908697059469) (lf 7527055287578597376016) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 116559910174766) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 1153018270220419099) (lf 7852433477) (lf 7852433477)) (lf 17249001717)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 9371900847131911159852) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 135251742343216) (lf 1728667) (lf 1728667)) (lf 3293443)) (node (node (lf 1351717) (lf 9372080980121890029592) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 139650057355316) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 9445669796933746163734) (lf 1990891) (lf 1990891)) (lf 3227973))) (node (node (node (lf 112709673787531) (lf 7822104113566684741648) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 7084324430306089467934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 16845537300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663206)) (node (node (lf 46731190542357) (lf 100065222246416) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 138551351017536) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 114358605185036) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1024123)) (node (node (lf 10268885140) (lf 6641611576436974796824) (lf 10268885140) (lf 10268885140)) (node (lf 8389107757) (lf 100067235512366) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 114362497499206) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 1324114369164140550) (lf 1277980) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125907840311429) (lf 9298113876334496874550) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 8781587024572645507120) (lf 16443613413) (lf 16443613413)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9371729701549977747484) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9445795929609149972560) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 6641539514444890226704) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 16846258284) (lf 5436448785) (lf 5436448785)) (lf 16443662549)) (node (node (lf 7822122132367603810436) (lf 117657408552976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 7822203208151649861676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 140747421515796) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089087)) (node (node (lf 2080563215) (lf 100065759117336) (lf 2080563215) (lf 2080563215)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 135255903092846) (lf 8523603999) (lf 8523603999)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3309943) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557309112516) (lf 116561923440716) (lf 127557309112516) (lf 127557309112516)) (lf 128108541542600)) (node (node (lf 783713206178758790) (lf 138548129792016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 9371954882630858309662) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (lf 13798732086116386390102)) (node (node (lf 87421443301511) (lf 9297861658262689251352) (lf 87421443301511) (lf 87421443301511)) (node (lf 417819) (lf 7822284272944942678060) (lf 417819) (lf 417819)) (node (lf 104576584825608356753915930) (lf 140748495257636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249067261)) (node (node (lf 6509813777) (lf 9298077831044803428376) (lf 6509813777) (lf 6509813777)) (node (lf 4362575921) (lf 109963242962996) (lf 4362575921) (lf 4362575921)) (node (lf 140752589668572) (lf 8781397854696597929998) (lf 140752589668572) (lf 140752589668572)) (lf 3277113))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 138552827412566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127590605)) (node (node (lf 114358941237388) (lf 9297942718657935556624) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025301) (lf 105565196386356) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 1130517868967493702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249001657)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 123156845821996) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 129754720993336) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 1315106069726666756) (lf 7084261378811794538524) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 8781478931584518651940) (lf 7852597349) (lf 7852597349)) (lf 3162439))) (node (node (node (lf 95117487743109) (lf 9371630615761105649680) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 7084333437505344225310) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654017630382)) (node (node (lf 86321931657363) (lf 7527136352371890192400) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 1638472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 96766553096206) (lf 7986667591) (lf 7986667591)) (lf 2089211)) (node (node (lf 237595) (lf 7822203197156533583896) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7527136368864564609070) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 134153707094086) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 126456052433063) (lf 6715389547731715719196) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276696404100) (lf 9371909859828724056118) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 9445795916415010439224) (lf 16443547813) (lf 16443547813)) (lf 3408215)))) (node (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 98966515908636) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416069) (lf 123158187999296) (lf 5436416069) (lf 5436416069)) (lf 16577781959)) (node (node (lf 87420906365067) (lf 7895918111459421437968) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 16846323828) (lf 44535388905489) (lf 44535388905489)) (lf 16980549845)) (node (node (lf 7822230220957885309060) (lf 138548129792016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 7379508371979579588652) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167513) (lf 108861718052886) (lf 5839167513) (lf 5839167513)) (lf 115457101795695841518534718)) (node (node (lf 999886538786652302) (lf 7527136356769936703512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 9372080992216517935150) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 8707502790911056789516) (lf 17114587351) (lf 17114587351)) (lf 3522863))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9371909871923351961676) (lf 13758980235) (lf 13758980235)) (lf 16040960235)) (node (node (lf 44531361898509) (lf 7084324422609508073488) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 95669054717996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771796639890) (lf 1130537657895387172) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577880247)) (node (node (lf 118207768879239) (lf 6641539518842936737816) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 9298023798844391161900) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 101166881374256) (lf 2056413) (lf 2056413)) (lf 141304358772929)) (node (node (lf 6509797401) (lf 9298113859841822457880) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 7896161325630509187124) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 8781478919489890746382) (lf 843877) (lf 843877)) (lf 3506491))) (node (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 95668115193886) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 9372081019704308629600) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930598572)) (node (node (lf 10134659219) (lf 7822230214356251344912) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1071986461069115419) (lf 134705007206597) (lf 134705007206597)) (lf 16443580601)) (node (node (lf 204823) (lf 6715389545532692463640) (lf 204823) (lf 204823)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 108864805060676) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 125906229502117) (lf 86871887822876) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 109963377180726) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 7305739412282139934768) (lf 7315693605) (lf 7315693605)) (lf 3375437))) (node (node (node (lf 112711552868493) (lf 6420169578360718196752) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 9297942726354516951070) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436399631) (lf 16845766704) (lf 5436399631) (lf 5436399631)) (lf 16443662515)) (node (node (lf 117108525670547) (lf 9298023783451228373008) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (lf 70926889558125)) (node (node (lf 1269907) (lf 9371729699350954491928) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 9298023799943902789678) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 129756331606096) (lf 16980353181) (lf 16980353181)) (lf 3260709)) (node (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858438) (lf 7896107289032050409536) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986815079) (lf 8781541999571487998020) (lf 7986815079) (lf 7986815079)) (lf 3293529)))) (node (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 7896026204447548293148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 139650862661696) (lf 114912455614661) (lf 114912455614661)) (lf 1908841)) (node (node (lf 96217938927759) (lf 9371657637358869921808) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089971177462849682) (lf 9371864810638310735902) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 17181925504) (lf 123709085556881) (lf 123709085556881)) (lf 16443416757)) (node (node (lf 47832447000599) (lf 85772107743256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 6510256201) (lf 130851950936086) (lf 6510256201) (lf 6510256201)) (lf 9445881521099733975230)) (node (node (lf 2080612377) (lf 105563317338136) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 8657838161) (lf 9002677717688710758412) (lf 8657838161) (lf 8657838161)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 9371864809538799108124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 139651667968076) (lf 59928551710789) (lf 59928551710789)) (lf 16040943787)) (node (node (lf 5435957261) (lf 94567664025616) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933397) (lf 1130537658029604902) (lf 5704933397) (lf 5704933397)) (lf 16577781975)) (node (node (lf 100615985488007) (lf 8264852997332330070040) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 112161729380396) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 127555160834096) (lf 2056415) (lf 2056415)) (lf 17248821441)) (node (node (lf 4362280977) (lf 9371909843336049639448) (lf 4362280977) (lf 4362280977)) (node (lf 141300197695665) (lf 9298122882434240004148) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 8781532965983954173972) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 6641512492847125954576) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 123155906297886) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 16845471756) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 14161207443) (lf 9371756716550672252944) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 116561118134336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 78074720927756) (lf 990909030104334484) (lf 990909030104334484)) (lf 135256306679992)) (node (node (lf 3825410069) (lf 7822194189957278826520) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 130855037943876) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 125356406513796) (lf 98966515908636) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 7305793455477668479024) (lf 15906709733) (lf 15906709733)) (lf 3539277))) (node (node (node (lf 112711552966797) (lf 7526974222785304559632) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783057) (lf 98966650126366) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879407054918) (lf 16845930564) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9224480056519836713138)) (node (node (lf 117108525703317) (lf 8265060158517142978576) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 101165002326036) (lf 135804116164807) (lf 135804116164807)) (lf 114852565098911132447113276)) (node (node (lf 103914386137229) (lf 7896017195049270280216) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 112161863598126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 129757942218856) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 11745468587) (lf 6715398554930970476572) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 7896125303430559924288) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 9445669822222513602628) (lf 7449927751) (lf 7449927751)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p30651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143a7b5c0451d293da6256850a9ecf19cc2f685c889f713241e943078c0613ec1fb4305860a0cfc1834f6585ca079c78486269ec7002c00381449ec3001c0a347818bf600d40f347578f0220743ab42df807e101216dc2df066e0b6a7afc5651ebb16442d64e7d808a39f27adc1330b32142a7acc0ff0ae213827abc5bb0d5e202441b8828829b0d741ab8359164105260a6800f02913d5601181d89ea7035c0864e3b8aca16b232ec01100d638ea32dc65d0b7e196a7a8c6e70abe01747708647043a3d3e420878b903e1e2a7a6c48f13591e3e3e1878e9e9717e43124f4983f209420f0c5f103c13d1e269854c83370cec19a859503353d1636a85b29e870e7c17f4f4181ae051a79fc66109061f6441e87e29c5709443748e2a9e7b005c10c81ce9e77035c0894f39809602a279bc04b01493cd602580849dff0a441998eff1071391e0ba8e470a993c7e07b8f1e9e673ccc4e081af12813cce0d381c115553cc630c81f49e5f1cfc2d94ed99db206cc49681a112813cb6796899f034e2a4a796c1bf035a2502795c0a90402012c1204f298aca159c1f84f21838a3b5e0e0899e8b6b3b5c79045b38b6a14c42d94f2790a61ee619987c30f713c961778f23909a1eae41987aa9e433c8449581a1127d3c860d381b313a93c7e2b88e169e3b3c7478f81c5035e24e278fcf1d127e06b44ce4f1d834e07040df8a90831305cc0c44ed59daa07140e081bb12493c6e2ca85ac9e33012c0414f1782f205cc0414823906e208a78ac04b014d3c4e10080129e230b940f3482587320f02345c03907ed074e2ed81d30d161dde3bb881d10493c3e014810e9e1b18542e4482b90261e6e415879a9e17188c0f28f098cda203a783c8350f313c160078011014d3c0e41f87ed90661fb2780c5c90de219e42a64ef39de63bde77b8ed89de73bcc4354eff90921ec277ec38507713bee41a87ce9df314e42a584689def06e477ac1b3133d1be637386f89de723d40da88849de3215c0d188628ceb1bc433a4eef8ba210641e846758cea1532776c5d1083618923d6c3150efa20d43d646a38d461c22775c0d7021d3ba60cc83a9074a02b2773c4330aa61132045c59b07521c82043c0870012022a719c3a11c653b962b683d708d13b8e1ce86ef0d661cd438f4ee186ce191c37e419982ea0662385c6ef073a164c39b871f0c220dc42b4870b0a5718dc08b44538b263b82227c44f0a56114a770c6ef0e6e3b7e1ce87209dbb1d2c3b44edb8a7214c40cd4ed9925a069c4eb4ed7838206ec0d7891c9dab3b5449581b913393b560d981bf145d0f2e2b9870a822f1bb4384870b0ce6179c2e441118222002c08b43c987960cd41e44ed380520faa768c63d08753b3e027845701093a1e0218e869d9b1bbc359871f0a7619fa765c27b1cb13a1e2828e869d930e9c3914ec78bc60fa2762c5e50c5d3b0e2e981ce9d830bd40f94ebf89a2135c2a64ebd8d3e1b7a75dc4231d7318342034eb785260c0275ac02902251fd641a880e8e8b1d143fa85269d67035c0a547238dde1c8a3d7c81d0f5d3ac601580129d5f12b42a6446388423a9a076c5e908c60fc2001c1ff04710006001800101d932b66578cad0a993ab63b988108f9717c401583ec8eab200c3e540ed81da1d542934773906e1dca755c30d128d3aa62118ea78c1a10123bdc0d906a51d263a4877a80ab05e402a4ea580b601744fc47f180a6029a3b2c7f10ec93a8e3098ea18c36099274fc011029d3a762408e9b8e9a1daa717c5eb0cb11f9671787e49d3318dc3334e978fc220e274ac61b08093a4e30c81f29d23035c0a24e8f893616b23b0c56b0ec13a361bc81869d17042407b80129d1303cc0818012830f15c40c34e878c2e1022742c61b081139ee0b98e7a9d07186c0fa4e7986de0f1a3e3c7c70ea720ac3a94e7582e639e23f0c8490fc1206641588188f4f159c23447559cea1d523a8c7510f4d3a06376870a9cff20dc3e24e7d8c3607ca3a6c74d0fc91e2641e87888fe3212441c474b8e961fc2734c1731cd139ee2ba8e7986de062273bc7cb10061de273ac8370fe538662ba8e189ce71e84419875c9ce304cc0b54e698aee39a238ec6ef0e3939be3128e6d8f8a20dc4084e6b82ea05e40534e6986fa0622733ce5d1ccb18dc32b4e638f4220cc41f4e6183fe099272fc5c50b8e199a72ec5bd0b7e199a72dc847107139661b683c09c3f0c8c70f4e57861239561a3826c9ca701ec0c44e5183fe08fa47dc8fb04ee2cea727c33904d93936376837b0ca61c3271bc6e71c6d38e61c18e388eb720f43ad4e4b9c7e0ee2724c0a30335391e06f81988f3f20f43cf4e458c26010c2024e43852639060ff837306a538fe41d87be9c7b0dd407e8e169c7706240c28375022538e614882ee9c6f158c37d4e35820a05b2719c17502620662718c5ed07dd19be3b8866d906a1df2056c66d0b8619ba055c0ab001a02b2403c85307721f063a887c08f2f1d443cb47438e86201c2dd4e2b9c561c52717c81f109d38b609a816a9c57213c3cac81f0f291e4642487909c53035c0094e2782ea066a712c4ad09c120ee41e883a9c4721243b24e2190a21db6402876c908f21244234e1f86d60f0270ec3730475386e42388490f7938660b9807f0ec30de40c4474f8e9e1d820c3c17301fe061a70bc173030d3856320834d0a99) (ReplayFast.packedGroup 6 0x3eda714c03b1c5140de2f184251f6d38c60148e309f6f00947db503588a23db63ed87fa8c0318047b650338bca40c616581dea05f010c75350258c1a4092816c4350c8140ae1498302a053032414350278c1a0b7a812c42305bd408e306862ea043108c317501f8c3607c280ec4130c45406e00b8213039d20ae2f781de8b6f09e441585b6a03314c428550178b7a101280ac3731ca1404e09680e0a02317940ee47cd8a7616b227dc01f0bba13ec15687498f9a1d240e843f789e210441fb43d38bba073c73b83d2a01f17c40ef500d86da0f047e2c341047d3eae2f881dc8fa300dc27887458e8a1f4270ac773102218823ffc0fd06ea15d470b44718bf63f12235c46b0a6a11c23e4c0d70f023d02130c2611c2900de01b8faa8d631a342e4450f8ce2143c35887ff0f91402e18e83c0a0130d4c114c229200f18ec7fd5005872e0f0a801c29305a9400610385c89fff13cc35844db89b60fc27fec5c30ca93fee026820a9ff30e6c1e34ff78d3e13723e3c6091f0917562ea80490032085c03087c707a13fd61d183529fe70efc1464ff19cbe1b127f7c5690e093fb619c81889fd70bcc0a545298a521f0a7f4c56509bd3f9e2b2854c9f8b3f147d34fe5902216da7f1c3a90b36389a7f0c56708cd3f7e2e786249fbb17641e94fdb866a0c227ecc5e307d93f5e1b78e169fab0e6c0ca4fd3852a03827e8c29901c13f3e2ba81848c53137c2a184688c4f14f42d6430586420c122dbc6290b6e189a7e6c595032d38c626d8e309f97166c0ce4fc9886e015272bc39f1cad3f1e2ef862e9f8b3c247e2401d9f8a174400e88111cfe0f4a7d3c0311f4d3f162e886228ce71b8c33986e09f8717a41f64fc18c1218bc3998e5c9f23397441b4f6580c6004a7a8c5951c4d3bbe39f83c89ddb15ac1ba81889cdf111400c85d11cde3bba773c7330b653b862b581849ca7159c2d84e498a76138271cc2571c2b18540f8493f8b9a1882495c99d127e068c4954849925a06f44cf483d8c36101a419c5fb1ec920b62fd8eec903f17ec313481d86ce3d4240ac6f31c290c1e01c83068f8b00e43e2480d8dce3b82351c6ed0d451c2e38584529017123477348058aea394a37fc6e70dfd05f60b7817c90070c3471c419182e20642400c3a51c911c5e37487168e271ba438946fb8dce1bea37ec6e70df91c5637487148f87106c7c8476f8f861dba3b1c7c30ec51ede40287b68fcf20143f347dd900a1f72002c80300091f4e40187d28c6b207c31a47db903e1f6a3d0c8330f411ed641e87b48e8f20f43a347d9907a1f623fcc8490ff11ea642487a88fff20744164635902a18d22ddc80d0b751ff640585ba8a5f200429747fb8ffa14ba3fcc7f90a5d1ede3ff852e8f6b1fec29743338f6e0cca3d9c7b506651d1e3d98332800b1d1c0024fbf8b8e195a7cdc1731f353ef630984009f7715ac78d4f7b80723dea79ec5d71e790f2e37683ca9db70e6c76d4ecb87323b2a76fc6ef1dbd3b060208ec09f73183c762476182e61d82070c17701c119fe378867e8e371bbc38d471f8dde1c7a390c6ef0e41060e0b98182830b05cc0c2418b82e6062a320c6f30c811c2637687088e0f1bb438347058dda1c120cbc175032d06760ba819c832b05d40ca470d8dda1c3271bc3691c6d0bde02082f68a0b185c2824f7980823de2045c6ef01153a0e0228e829c9b15cc7264fb788be0fb27dac4ad0a0d39b609480128f03025c0094757883639b2121c2c506a508f611e83390485035601a80d50eae1e027c8c01d1f693d2e00880809c87184c20247f58c6e19520f3c5f903ce1fd47a547cf8bd23e423ddc39f1c851e163dd87848efb14cc28341e78efa1f3c0f383f705c213a40a54eed84963c2a764c5971d9139b600e8eed1cda3ed2749c00901510bde17e8e9283df0bdc30c81ee8cbb15d432e47eb907a1faa7dac5d109f53ece33a854d01be12da7d8c0451d093d1e06d854c89b313647a342258c7608927d7c6111f093cc602082fd1e613eb630984089f5713c41fb4fa985ea39f27d3c5fb1eed3e96027854c9f4700fc2044fa18ba217d43114f878c323e1a093c6390a99035606a8153024d13fe28184fe9f3f183420584048a0b010c28284068d0b19143424f118ada138241bc6090c5d205e41b88168f5b0b943d68f109e0f3c1c13c4831802202ba417c5930b611ec642487b106651fde2ef8f888fe7171c33547c585c63dea293c15f0a4d16e635888310f09139e361830489c7138c29984e68a4f132400e85270fe61fdc41b88030f8a20bc1e985b90d613e76361850c9f3715c40c24f998b7e19aa7cbc5430a7a141a7cac34704c53c1e783877c9f2300947c842c985920b041a945298f8a132441b87f30a513dc63198648860f0ba41838f7b1ee21f4a7c9c5df004a10847c8c46507d913fe27f854c844b094c112805104153e3e09c816a9f1b1acc2e44835884218ba357c7110d5d20c63dd8830901320dc40485ba904f20d44134f8b809603140544f118c0a3c427c4c6370cb13e1e17b81f29f0b18dc3354eb382c63aca7c1c72b12953e0610383529eff05fc08a4f7d8c0a0ba40f34f7b8c0e079a7bcc60f1d813dde12481e49eeb180c27783f69ee70ea4118c59b0331088e118822306a53dc640187829edf14f42334f6d84960792287c5d9098e0f4a286c50d0a76)) (q (ReplayFast.packedGroup 6 0x293a84cc49f15e9382e24f84a12136382c850507d864a0f22705c21106d639cc705907d16aa0c941e483c50192032c1cd839d20e62ac462c80ad149e366683c909300be366283ed09b093e1284108836b1ce6382c32d832507920f1406480cb07360e7483980ad1b2e36ee6dd8b45170a191c6d64dbb9b76191c59d8515169136ee6d68b8b0a2a2dea6d6c6611b7636b404a907c9b2f2acc5ab8b9514a202546cb50938cc22e4a705c36b1bef1a643844c278f6e2142108d06f093e128410885690e7a0dc43848e810bce19642e186370e162bd47398c2717ae2fcc5b386610d2e2f941f483cf213610045f583f51bed309e25082110ad21cf41b887090e16309c61586971896426c28a8c50984f084439e83711ce6128424f906f0ad21c2474085e70cb2171c38586370b86426484d84010d8a424c1e48329184e1ab47054c27984e310429189ba9c1742b428a8e0b1709424e10885690e7a0dc43848e810bce127c32c870b20de171c2e1909921361b1425084011ce62bd431b86430912032c839862f0dc20ca484986ad214d424e5a48c27177a31048498a46a14f429c70590ad984a145c4d350a7970a2c4c5af8b7b1416424e02f9092a13308441b8873d0ad241ee34b87089e4f3c9c38b4e0b8cc20fd47054f6d8cc22dea739c27f0fcf0e641e34211893e084457a43338ad63f5a108cf6d1586127c32d906f08660ccc5f88bc518b20a441af858b0422293c2b5836f0312385c06380cb01c61f9c3ce873f06be31641e383c907320e6c1858b93015a2ac41598661012a36d410a8dba8fcf0e3c374873f078e0e641cd8b93156207e40b887b0842341bc5f8838f0dd20d7c250848902de05ec2b0805f214e31242b287e708a211341e682110eb205f407184df095214ec25687b50b5e313c425872519531ab438942118aca05bc8378bf1071e1ba41af82910ff21ec4254821109be1374071868102fa39cc15d47e78aca05bc1af906f17e20a4425087d70fbe388c3fc87b10ec612a40fc817d1726038c072827f1386138426f85ed1f6e03340b3808d013e04640c88ab0866710cc7b68ac309121b9c2af864706ce0ccc5e3858b0fce285c0b7805f08a21f5c3ef87db0ff21d8c42084a902fa1bfc26286811772159484c47e795863db419986470abe10cc24f865b091215ac1b7818900ae031c06584510fb621044068725078e0e641cd907b14fd0cce1b386470abe10cc24f865b20de12842448ca9214e0ccc37f8839107e21043d087db08a2112c02f83cd144229445218291071e1cfc2b283670dce427429d859509be42ac07187b1041e0aea199c4330d020ccc13f8eef13ce0d9c323855f00be11443ef87db0ec621040be880d01ca1c9419487e713690cce34083670c8e157c19981f914162e1439f805f0fcf159484e853b21310cce1b386470abe10cc19987e700be11443ef87630f1e05f4158821e8fcf28841c58a0a866710cc19985950fce290c66bc73f21391f9e1b386470abe1b9c0b7805f08a21f5c3ef87b10ec60aac0be433386ce191c2af86e7086642ac199805f08a21f5c66b82a90f610cce8558a2114a2282c4eb82910b16198404a83330fce120a855c16f02e2275a854c565213a14ec26e4cd786ce191c37387d70fbe1e3c10f805f20fa28840b882910f6132a61b386470abe1b9c244856b06de062402b80c7019611443ef87db0fba1e3c42086ff101a1c941e38381073202b4654832d0552087a654cacb03f20ccc10e8cd7049a32a284dc5910b5d426626e84e1079a038c84c844ea1270f3c8529093089d3db684d839d0b261cdc38f8ac3093e128424486bb213a428457d84330ab2429c5d78a17178a2ef41e7816f0dce191c2c284ab1eda112a853c55906be429c32386830dfe210442187db0e9e112c85283cf146d429e2ac8c29149e0f3c02f90a521261132852c35f0ab2017c851c0eb02f942866118c350a2a30ba84fc09f1ea142762b285aea1371cdc1ce856b06de062406583c6a133424c0be5097813e09a284ace9b03211e5e3cb87e8a1271f6c3af50918fba210a847c43b0a99423642087db08a1422e0398188a11308e4843c2030ca9421627084dd210700a47e150818b8e19520ecc02703b141be837831f1ddd41fe1ca81910e2604643538302a0fb29ac02f89d6a0f702b45e38b5f163e2f1404a86610c8e36ea837c39701923d44530873f20dd41c683889e6a0df032c83989e704fe41b48375079812a2e4a837c49f15ea0a04561849f05020e5c18f83c506e2196c06580c920dd41de3238b04a0eb17940ed50738ad639d2838cac300be2bd2837cb051b2f017c3238d96a0db0254565506b8ad60622834c0430805419e194816a863b0e5c18e83c4a0cb177480d4181804204540b981810a99418e30381e4a0c3036414f4831807620c40a7505f8b3206623d9c2510f2a1eca82ec5930e3d416e01f8e42a0b318247624fdd899a3f7282bc74d0ff5415677d803684c300f4130505380423d9408a50518f621e1c10e47f38b8a1fca827c02303b941362f781da906b178c41a503b8be240ea819c0272065412e2cc8e268cef19dc14f4f7f80423dfa824c0270bde0b4c0ef5047891a2702822c02507d5410e2e9901aa08317c401583f0a07f013c768420b8c7e082a814c255205140f616681dea07700ac1f75039883e) (ReplayFast.packedGroup 6 0x120a879c39921e5442e1b290a50d061d8c42290f0a21302546da51078e7a3a0233cc679096d441609287171c420642417c737105d440e19283c4a20301040f650ff8bd6076a153c2a702f943f62b2909aa1f7038c0c150f986de0f1287bc0751cf543d61b8873b1ce543ce13f8e1ea1e3191c2af86fea1df0df474050ed8b261ccc2d750eb8abe2032874c37d030d0cb63c4879f0659439e367850ca1cb1a0c73150e388661142870c5910b610cb610e832d056d437e39c8df69e87179c7c445bb83d23d0a002c0050b7543761c48712a0170e5c8054eef86523bba86dc3630d061bea86cc36d20fa36fa86bc3f30a0d435624f85670b59434e03780650025434629e846ca19f11b4866c469219717a41f750c98f6e210a863c3b91c7e1bf2862c37b0e7215a438450c385de3c8e7918712a18310cc22550bf820a138285dc56b217542f62c987310b5d42ee3b08e17004201a407780129cc70d8c73186faa17317b41f650b7807a09a284fc379213d42ae2c985ac896312c4070509f8ad6422a84cc329078136b62c68daca12b08fc11c90938bd6077a840c39d0e6a0db419483c4a0fb39a42bb82351d0141e607e82d88fcf0db413d87e6a0df12b4284506d80e639a27f8c07303053db610885b29e4f15a484d4edb8866120a74dc62708d93a4608282d89c1717048404dbf86520f226ddc73f1b7312942d94dad812a06426ccc0431d210bae12482ea98533a6c2414c258c223fc2510c397063e0f023f4c5951c65086e7a7821a8f4b1ba435682911e4d13de1cb831f0789130e1b88e72889b0e9484f42bd8c2e100215cc0950b1a1ba433084830fc61fa43a687b50ede213c0c884f70e2d084624f848920de08441b6828120fa0af4226908b05722f7c5f88bf3144210cc39e86e90b1605bc2b08e731b320f1c5b38a870702025433084830fc61fa43a687b50ede213c0c8871709ee426c5f542b984220db4226908b057a127c15c84c30e7a30f42b08a4e8987127c108836d089a422c15c87a5057a0a0425084c28f4b1e9451e855d185d1e962ac856114850ae6108836d089a0a0424f84a109120ae439f8e731b320f1c1c087a5185e30945c28aa10866025474e909b18811e96108836d0942127c14082bd089a1cfc261c4891ce636641e3838120f630f46148b93156210cc84d80951d3a313a15cc21106da0a0415c873f078d0ae622682bd04220db4140907d093e1284244838107320e6c15c8c3f18b230ac5598b9508661cf484a42b987360e641c082bd093e122415c87250e7a30f4558909320f213062c5843321650ae61cd8399089a128426082b9152e145484d8aa689833db4330851521362e2a15cc58f04220a041e4836d20fa0e64056839b068212e422682bd20de127c25084890572015c063806f07d6130c83684331b72120c1e787e318521f64740864308a10ae62c7908b215608e411f864309820ae421984c285731ba424187e30572130e84d8dac8983023406642b9838e0c2c3cf87d90f6a112c1e784c3098230a438482cd175e0a4415c444d857a08441b6828120fa127c25084890a9e16a42b285691db639cc1e38c49187a30a462c8ab121260d042c58433079e41e424187e30fb2112c84c844c857b08441b6828120fa41bc24f84a1091236ec2a785a90aca15ac76d8e7307920f1c18583411b7e382c15e8bc714a22fcc62582910f490af6185836d0b1e42dc5ef8b9b14422f945b3843306c61a0c0758661012a120c3f1875b0f3e05f415e8057038e08e285bc30b06da0ca485b8baf1772148c4c050b7852242dc51b892d0a46290a85bc7a5033e26d23d2c3630d0603ac15b87a50f421d3c41f817d0dfe426602b8643047d36fe05683c915662a1c53a8661064a2a6c21989d706d22a5c55083cf061629fc148868301d60adc3d187db065242640888dbe9b771cfc6dd50b58cc21c526ddc21106da422c140907d20de127c25084891ce636641e383811b7630fc6158bf3172a2acc2199095812a3a7484d8c509d3b163409283f51d3a06426ddc36d078e0e041e4907d216a426c6d69095150e2a5c53a8aa707ea10cc2c586610d5a36ec23f50959b5a0ca42c78973131e26ec2198661012a049484a8482a16b426c85a819f146e147452350b5952e14745534e639cc60ada859c7150fca120a858c2dd215f0d1c11d50ad895a1372853c341047542661e690990c86112a84cc3cd0f96113402b823ca0fb0e7439b83c69c170844140873f20f9084639f82109b771f9438b4dad987e2f7c6118b7f186a2a6c1c6858b0cc20fd435680950e2e1f942424d978216385a108c21106d6127c6cb8565094216bc29d8325078a0cfc34f82d70f9613726ccc39b078e03247a84d9784220dac739849f1c1615ac2b4865b21323b6c19283c9078a0324065839d015a365c6d68b55149e36645584dad8942127c108836b1ce6382c2b5856921323b6c19283c90192032c1e2865b073a365c056833f0a6214cc6d6816d214e040480882d70d3a1b24317860d0a0e36ea6d6d0ad1b5a191c59d8b450a462582856cb8516f6148c4b950a78942127c108848906d639cc705856b0ad2426476d83250792032406583c50dc61a0432d839d1b2e02b42a78ac30c8e0d9c37f88410fb610cc6d6844b170a0f3c5bd4d979b2e316276dc39b1db603241e350a18c8e))) (q (q (ReplayFast.packedGroup 6 0xcec1a681c70472018470a80191912177c0bb81790c121fdc77c91970c5d0ece70a83b31911108634687088767108400c80610766177c31b8f0d0c36152c29c83490a8e39f441a86b708d219fc34686548767108400c85410a8e118c1d98fa91f0e142c8b68eb887673e7c2a580190a72118c234842118ea31746428c9118fa11141d9817902ee004c00a86cd0da639f47428c99192a0b8427485fd0a1d0ece63c833b068632741e183b3180510865db8f9f0032321462e854b02ee14e42a3817908423ac4009846918fa009c222918918c910860308bb7084218dc00c85df0a960d3419d8539047200cc8c6442198e2006462e8bb718ea0d340bb833b068605e41328c910496149c7588421047231b41098b0c8a4f321462e854b0a7211a463e844516fd01262ef83490a8e18dc2e486d70da219fa019c60d1069006670a8c89006631d4030834d0676177c024823918ba2b048108c81192217fc0bc81771d6231f400c834d06760d0c23e8c61230609940f982e10a4e326417b86cd0da21b0c6348c9d078631e427883b31825149e317840b09de143c64a86d7209231e42938c64958332440bc81771d620d341a1860f0c1a182c8c08c7104ca009c1258c651932320463e85410a72151c28384df099213bc5c144e5994e2b2a024c06109ca01223bcc8cd11ea1d5613888be8ea705cc0ba866f96ea29d4318c1a3141513962ef85390a8e11742129083197a0fa2024c03319220d341a1804904ca460c63084cd88fa3aa4640404998ea00cc03085df18ba012432d86570b860d341a184cd04d207c2266c62f093a39aa024cc7d1922177c1a683430a72151c024863118e20994125866f22fe40cc64a8c6509ca13345c2466f8c6231c412587530e0219ba3a9cc7906760d0c64e83c307662dd2337c33b069241d48c0802705b118c619d83490c1e41d48c081f30d32009c0e9c31b05b1012664887530bbe31b43378049087a196431885dd04261bd400c833b069241943b8877918f22b043808755192a0b5c3a182af0bfe074c64083cf08462c5a560cc7906760d0c64e83c3230d1de62a085471f0e3b0464c8c690a1613cc56047558e02325433886cd19311d4e636821319220d341a18c7104ca32b2337cc6d0be6183c3068c711902092c01c90650cde0792024c5dd2036177410980190eea1de43a9875500920f446309025081a3202019c0610c6e00cc5db85df0cae182419d8541068614e4333872f0e121b2438f4bb79c2a3222520c42b15dd00ce63a8e1500c218dc19d834d047217ac7f2817902ee3ac41a185390a8e31f464486091d52320400985c9004e075463284df099200cc638803914821b343688c9d078631e41d98ade948332040b985410a8e32642838a40806732040b985410a8e07cc13086b718c232642838033148313bc3a28bb701ca29027f2c17902ee3ac42058e431902103463e4e1580c20d340bb833b02f23f9470a9043233a3ac411c9198a33b102c7218c81081e31f2821cfe5083a321270ad19d18ea31746488c6d0bea174c70a9042a33b3f940bb81791d62106c63e4ea1869a0d0c0bc8175015e3a8416f51998bd246628cbc3db00253f9663a817702f2465c62e8c7d1d623f94636519b80523d4a7f2d0430ee63f928ccc45d1f113ab67569190a32f31d47f2817702f239fc3b987c318ba31948328c6d004e004a8cac6371e19463e2f4918ea327170c32c51918bee18928c7c45d07d946362348658a313137c8c4518b85ca2b3265ec65b0d2e1382030cc75197a3232024c049016a01828c4c4c9185d22e606988b8a30f0ecc55d45d5889217528c2c50b1d0932f619d834d047e317410b8ac2995b092c55b4ca7994e09341248cbc994f152c2a085390a8e329c1258caca30705e40ba80aea30305dc0bc80128d4715bc1bb86a28e8b13bc3a28f74a2af07148ab517f859a076a8bec5e90bce13728bdc6f30c7a15328bcc57100a6012c2a6833d031145de7348021226945d60de81c310a945ce09e8141002545c62c086e902de155c3da516f840a09a2350c55321c51a4e34986a10b9145960fc809322c9050e1d08599028606628b6c42f084e1834204516b874204c40ca51698b3204cc0cb51678b3204cc0cc516584e6458e1c986611c5545861d0813f0329457e03d818aa2bb150c29e850aa2b716042c18a94a2b321ec0d28890a2af06ec0d789cea2ab15c439c8697229d454e1ba805720d5454631c843aa29f0df438451478abe423487850ef8aee43ba89ac577226943261ac8271228d2036864880ca29b179c32b85c70d49144601f8510a27715dc89d514b874e09ae35d85970e3d099e135834104cd452607f8f9aa21b0dd4886514783f20872864c4332191451625587f8a28703fc26f5141826e05aa89fc5930e660e9c390513d8ad638f289dc0fd226944e603a8e68a26f1ce42d9513586fa385a899c37d1cd211841e5513180ea0612897c39d0e6e4452883c569220d20760fc8273103944b607e816ca2571a0c15b51298792449e1cc8286a24b0ca4891c73b078944861cc836f223f0ca439f83c4a23b0ca487c511b86e23a0288cc73f0b5d44162c783950d5a441288bc56b0e6e444288ac36b06460f120f6c03d03d9444e1ca858f0e2944462c985aea21f0e6413f83c0a21b03f40c147978bd60772128c2510f2e) (ReplayFast.packedGroup 6 0x1d48a4477f85020f1a3b8c59b07521c7a3a4c4330ab214ba33bc69f217d19a609883a105fd194e34c87068c030dc41cd91248bab0dcc85782d68ba315d40c4459f8ca60f2a27dc6b91f19136e1d48fca899b036433b44798052136a238c03f1171118e31b83f78c26199a1e9c19f0356220a126c2b103a108de0038404839f117432a4049807602ba01bcc8d069a0d0c1fb8c61039e321411b824d1902183401b826308f23e146484037839e321411b8037191a09346408f9318fa105c41a8bb7004231b463284fb009231e2126c1cf190a0fdc65e4237839e32141fb8c611c2a073c6428c89083a31d41fb8c61017600dc646817302f208dc41a8c71049211c47d38c7d0efe11943cd8eb8846f3214644841d18ea00dc003802518fa10bc2388c5c839f0fdc01b8c8d069a05cc1a18461039e08dc1318269049a32242318c81106a39ac72180150042008c63e919d0e9231946368087099208341e94463849a32240e7803707e610548c080251481093664683f7069a0d0c11b82690c6e073c01b846106a2152c0bb85410a8e177c5db90371d521fdc32a8c6d18fa3204106801f081a0f4c25c84c7099232546328699030108de0e783f7191a08dc126860f1f0a31842668c90849b08dc1fb8c61006e3234644824d192217d423e8c81106a39ac0108c7d0eae3192126c237194e323211bc1cf07ee318463a8c8d18e2092401882371902418c3c187d3049a322420a847d1eea32447d78c98849b32340e783f718c231c40188237190211f43e38c90846f31c401b8c751cd6175463e8c91046e3b0464442378ba2106c41641cf806e323423083f718ea0d340b9834302f2001c0178089041a08dc636824d08161f3c63e840d0836073c6408c890ee220d43368c7104c6180473b8c90849b323400383f718c231d41a6834302ea09342318c81106a010c1318c69031e295a231c3f718c20d342a083430a8e05d41f9846304c60104634850909e2063c52e4463991a31d41fb8c61049a00bc231804118e211f48318c910f0618dc3e989e51eea3262231c3f30a82151c0ba8c690a1213c40c78a72849b091412682491922329c63843f7806e3234231800707ee031c58b43f788c600fc640803b18d213c401e8c710c0e15042a38509005e323429c8c85082211d41fb830719221f5464c87850c22418c12286690b5632742cf8afe88c700dc0ba8f15006e150429c80c7190a16b42d08f1718fa105c577842f06760d0c23183c10db20f1a78bc17702f2009400943d18bba0f423a9c14f02d10f4600f83d08e9300dc0638c610ba232342308c7508160d3419d8343002a0084011806f18ca31b432d8749192a179c3808f89078e3244134824d0ea51d267ee82b10e91073e00f85dd039d3ae675c80889cef18347c243d187a239dc0e74f0782e605d477cc1bd03622472778c1a512493a16742885f01ce21e2742c0eb01d22152024c547000e183464685411ef2012474291849d8318342118fc69cd717a481c45d5869a0d0c2ea8263018e39aa75cc20d04f119a631b87190cd13ac620f918e9d2b107c22e87ca976f008c5db4e85869a0d0c0f790b71f0d39be2638bb88f2f00ac3cb4e1588ee320265ec47718c132b605780ce994f18547c24c5d9d2a31c25dbc5eb046e077258bc4611e2d297e77b8a5e961b177c32c4ac18bbe408a52fcef110a92796308866a8f2f08bc3cb48b9819239aa44bc5ef207920d60bb8179008a004a3e2c25d015517fe01f80128a4f40f40ef82cb09c1143e00380ae88c705cc0ba8ae313ca068c52f44138ac60da437e43b3808a407a01bc019000e118c630803d006e0cec1a683b3047e323462e803f190231c401d8c69202231b479e87710cda1f147bd8c7905d21b4464c43b38032317463a80070a1e00dc00c846318c200ec634803d18e200fc6408c75076600bc2a085470826324430486370a1213c4487809d0cd5104e1258f070c0100de00c846318c200fc640803d18e2181c01d8c6918ba31d46448037049632442938c8508260c1c7378c9918fa18442ff86371ece32542e7901d20aa203a2ffc527190a31d462e83b30a960d3419d8539047e32342368217088e22e2293c01908c6318401e8c7118ea317401b824b19220914644803b18d200fc640834d067605d40558527047e323410b85ff103f105457745ff82e605d42508a6b13f206945a745279902149c31b83070cd6184464c403798c200f46388c89007e3204303803b18d200bc0f287830fa600dc293c4151901118e00c84631902010c6348c75008a31c41248343011a0d3413185268bab184c7c2450f841a143a293c08d076605d4066818f1119118e04683b300320334293804108c631c2293c3f30a82151c0ba8c690a12063c27888968a1f084c3cb8c6c88c7023400c81e306860d341318c750492181c62e83b3005e3ddc3c1866d08ee11f43e9880f190a32442878f751932118c40f8c8888c718442318b7a8a1f0fcc62e8c75069a0cec2a08547082a0fd46448609015a3e1411f8c8d042e2c4435d850688c7109463e8f850baa32321d9cc75017a3172030c73b078d006600c8c8508c610f470a83b3191201841a68177067605e462e8c81088a31f475882390fee143a231c0190a9605dc29c817908c631b4758846915e9118e1d98c8108c6143e23a8c9088c7)) (q (ReplayFast.packedGroup 6 0x449e1c791e48cd3449c1e2420f86be083c15782a30cd149261b8907a856f0d5c15b524780f60612922d17720f108d611a8288a4870d7437e516f9cd245dc52e8f3522dd490635a84b30a0d48fe69f84151a753c0630b8f00a3ab07e413991d4a47b07e41af87469ff30dbc7fc523b8cc2488a91cc3630dfd48de89a9177022548d672e87f48b3f0dec2cf442186f61082919c011001e02a2918c3e5005948be35d8f68a45b0084086467d8cfa12d414f429b85360c02915c291056948a626f84e10d360fb214ec29d06a5489e008800b01054896341855b01d2398a8f2c58723c941ee2b7907aa1330e6c84c52238866123c24144d589aa0442910c11f0df1487e35688028d6315cc358521d811609747f146b18c9e1a5438243cb8ae60f2c384864b0c9e1ac290dc60d0b91486634b87049e9700847a58f7ea42f0e8c35e8f258e6a1c7a3dcc3530417097c10546f9871e1ab4792882c8cd31ee442286f883e345ac09881f10cd148562f281dea4271b0c09c84e707661432908c5e5047944ae075912aa41f1a6c3478f9ea41b178435250218c1e4082905c69b0dc548262b180eb21c9481e2568f5aa40b00ac8075203873209ec1e152018d3617228ffc23f0476008c41551fd8a7a11a26fbc3771bed47ee011802105a9448e1bb832522453e7e3318f9ea3f3001c08751f786ee474438651f584d2099401e8f14a3e700340038084a3e30dd4827c0fd209e44328f7c44f212243aa821c6112086004a8f6c20500d63f228f5c5e50bc20b6a8f4c5e70cad372602082669b4737646e482191b453d3e7a7821ea3cf17ac32b51e58d5a1c5a78bc2930d3a1a4478b4f818de63e028f1c5c30cad04fe09f813b0025478630a804104c5406e378901a8c2b09a4131861503e53abe2b68eaea3bf0ea485e51dd800e02a2105c0510415476e34c872f18b9438e2ba837521c5476625a854ca0ab31c41ba81730aea1ffc402865d20aa3a82827d1d7209e0b528ebc2d50bde0b628eac393012619842c5848f086609428e9c367043a3d3c37f4f8985263e228e8c2d70bd607728e7c1f918f1473601d8144a3971cd48d251c98e6a44528e3c39b1c4d119e2b68466a38b1c9470a4c7986ce31e47a78f0683e307c418151c38a8a14dc26f51ad8c1246b28e0c4b50a1142ce2bb9135059e1c32571c58b216516ee09a85ba95932b2457151bf87e241040128238a37b0e6c1e251bb8b3205040ce51b98a7a01a402a467f89661ad4348867ea36f022c3678fa6881f103c6b351b5833200ec71351b386e6041c03c8182a36320e48d7c847105933be79c8194816f33bc67180b71a7946b6305872283e3186401e81f0a35712dc2a6517b896e45ea8d4c39d078918962058624a34f388488951a58d7a1dc28d1c3a51c81042e2b8810aa343157c22386fca33f05040cb519d8eee1a228cbc35d0df5464619f90bca31f04cc0b4518d8d3e041416d518988fa13f28c3c6110d894616321821ca3070d0412050b58b1642d28c0c02509bd45fe1d4859b217d45e601d8166a2eb04dc1fd850ca2cb14cc2a1846ea1a314c4868515f8de6080c1a941d786e6075c34e82d69cdb04bc736506380fe418a8a7c1290961450e2568f58a24b05dc14a8e40a0f3028c83c510783aa040416d50f1a1d642447c950e3820e457a86dc1c705a942fe85e910c9e6f3cdc0038f34a17b389c0258feaa177166c71950b780a23faa857c0f5020e004a7c9c55f0c8e3e4a845c1f304d93e662de8f98a0fb0d1c19c82d6a0f30284009507581e2004a832c1991c8e052a33fc2970cfd3dde7bb865683bb0b5c16c802703b93b2635d8ec89f1b0a540094f778bce177c36f47dd8ada0f5c7bb84dc8f1b09cc0fc83670abe191c02e8f070f1a1f747c650638aea062a7b3c1051ecd415607a8012a0870814136503d804a10ba80fce17203e062281cd00106a5408e0119010a04300f40f9501f8042021280ec1891c2e008479a501b852e0d4a360c6c105b91dd640c87749fd706647138fe5807602a27eec02507e13f2e008814a959309d45644b4f84ee2d3a7d7c77113ca022a7d5c1d504790afe15f83529f4f166c1d487228217042c0c54f9f8cca1722520c57114813e4e02e8f8d891e438a783c6471e0d3e261d083529f0f1e2c8644f7984061902638c37518e13dde2a184669eeb04142714f6787ae138a78bc5c90d6e07ac18046c1868e090235bc6b70d821722783c05d04393a861ba8e169d3b0e3474e447188e23a82760c17322f114a620d85288cbb002432e41d38d3e074a3bfc39b0efd0f4e0d383d29d73173c8c8424d8bb6093273bc371224939ae25691428d4312343504e158b1645926cbc1c522e932f61ba907899530dec83e46eb81ba3faa31ac6eb0c6920d62c78834905b0e3c416465386ee194a653c1c31e0d325601c9062992317bc8bf4c7d8ab6436a63cc36721e131d61bc908a98e315c46cb4c6d8ad242f2634c39b1ea120160b98804900305d440044cd86de061a162c2c5099911e62f6847898cb00ac7d54c6186e2441a62ec577229d20f6022883c83c300ac0f04b178736459a57fc5950b5d29ce3e587cf047129760c491770109290670b818900963a2a45cc1090315074e149810b03a520d61ca8712905b161c65447d58b260e8c38f47d38d3e13823e3c37921751e16039910c8f07) (ReplayFast.packedGroup 6 0x4376956918d15f535566aa86cd079e2bd428f851516062c046f7c5672135355669585e30bca1b2457d918d1aa9374618889509aab25449568525160534ae6958ad49aa714545de4d2b8c5a2bbc95e86c90bc61b34368862d0bbe0f0c9598b0515ca354c6958ad9061a355439690a9160534ae1e18ae50d9a1b24368862d0bbe4acc58286bd160e1ca469582af1aab35546f74d2b8bbe17946958dd09aa70f0c57285e30d92138c366862d0bbe4acc58286a71aa60c341898ad912a21b0c35e80ff16022c1c4f385870e5238dc72d90dca57b1b34364862d0bbe0f0c9598b0515ca2bec34192bd15b20c346a952bd8d8614545804d538d921b446a94d558dee3552959d2190e0a15a457792b315f54aee3958bc69a5f34e42068d3a9a5734bc37b8d2aa48b0dbc92252b98a8614d426e52b7968a191c61752b1835e06ec4eb51bda37a0f241b68286a557164483752a98a7616aa953c9ad12c2017c4964f6f936a270428f89a69e9715b426e43c38bc6177c2f2862d0b7e170436886c90c161b3495892a707863d2c7b751f9801e47e27b7caef257225427a5cf6f093e159c777828721524aac84d85af07324adc29e911d08de3d2c0b643c3a562159c1b683c325520f1295cc52325594aa61cb92a887870db41ce8453078609ec33552b7a1da13dc36252b580ee0a0411e52a78d9a1b2431685e325622bbc581851f0a322bec9538b00a5634ac495a8aef15f62c0c292851912a22c042668b1713ce069453052b595de4ace28f8b02a5633cbc1088db8a55f0dac94683c4a55b254457d851d0aca13742568b00a5574a3488a50ad8aca42b2954d09b0d893dbe2b38f6f0b554a9e2b690aca54b1ce462e52a38e7a1c22950c5651c4945f6004800724c9049e8be86550de6049a910c29124414a7e1d2859b1fc64a760cc812920f1446e39d911aa51f1a6494752498e76492294dc60d08014a161ca819088e3416c238465d82e61972929c35b250948061bd9252871b0e34900514f81e6453a85ac3932169074e1ba81d2a533159457f424d803609323bfc36d0efd41fe1a680370c860cec11f41e78072079a5fac58f20fd0cb61af832c8f4b0e3c3d242b9872a0ae23e4c03b0f91265694c8bf50a42265294cc5250a3e266294bc38f16c12dae1c4838507062daa7cec1391f394a161b29284a52b0754163518d864e4632809c00d000e02227a0c0f1202502ee0208f40816b02dc05a80bb19cd4a4e1d5835297ef144c5fb4cdf8182337a203c043080d4a4630d85c89fbb2aa42898aa288cb11947ee4af985ee141a104c2090c812bb657c8aeb0a262bb257cc51f0a322be22dac5b507d54a3e1bb870ca51b0cfc19a82d6a51700440058084a51315dc386482586d62092943c05106a54a161b48b3682170dd408543d38b3a0f4a7c4c1751f114a0e8578e16a503218c93fc52111e1404e25a9012a4fb154c2a888fc85b71f2c1f48ed30bda0b6a52ec5771cd2012c52e527b8bc2179416b5279838206ec48f50b382321422671cce307d53c8e2f183ee936f0ddc85942f1871e3c8c178487190e2266428d8c0890e31484289899a90af215c4db851b1885215e29085131379215646088d104e223e2360c5570aa6154451c45b580561b021e9c5b507a616742da8857036e21c21e9c3d3034a215292bcce51a6e03046a6469386ee1a4c3864ce386ea041c0128182817f495c05f80c319c5474e32381f923a549c60388012a0270a5480942cb859649c2476c5550aa6240a43ec87d11da06ec513487d838a06f443e527790e649d645381bb13c121ce0e281bd10e542c67d383a90a0a066283ac3350e453be601090749de30dcc85849cf9df23bc477c8939036e273a77cc1c31df13bc60d58ef0a4e717a41f44fdd8bd23f72450c8a114b50b1e080802c857f0b1c15f4ff58dde0a4c7fa515982ce0b2c0b54d978b3a365c76a887b036e218a360c373004a00a43605157861605aa55bd15722b206f40d888708eab1d5455b52718f960b34271526d86ea05cc7c68352956f2b149368aba8eab2adc3aa45d180ea1742936c273114d3c762aa85530aa230c252bc59d1e3a49b452b526f8a660382936c1ab0386224252bc8570362218a450ca5704e229523aac75511412ade13b8275156d3f2e0068fcaa28f191c1b39146a4d715c463a5269801e001c08a52018b1204940c8468f8d1e480290cc56f243147360ba91cd03393d0e62e8f4321dd499e11f802721254996744816ca4b349647fc42ed8f560bb2931ce5b0df94986148923c9cd715c473552458ae206228d4c36f235107d602081f4a39b49141a940a5814a473292fc0fd24bb0c9c0b647b383f21eca92dc07901f6060a8d2c3a9234a09ac0a5524585f6491292cc77106de46f41d4859b03320be48da8fe3011605cc377924506a6082c111818304d63aca92bcce7017a34f28eec00923b9029e0048007014d0296008800f0149495614f8352a4a7194434a8706a09b413487f8704a48b037433dc67b053d48ee2c58093247515761b0855ca14744d4077924522d515762ae90a2a4a3179c35252478aea03ec923524fa49e06e40d689d4a49f28bc0d08a90900f201c416524d86ba0c3463e8e3f9c7e3bf2748c69f1d21492e09286f8a0c70de48314bb39c322eca45cc57106f201e445c51e59e2a1852654cca91ff1)))) (q (q (q (ReplayFast.packedGroup 6 0x392c63e46238736440a247c83b18f902ce67580b319ed0ae6219848f0571187e0598ce88c0f128477345f98b22141a2fac6a50dc517ce2c885088bdf0e6c82545d9864620922dbc5950a4f15ac2d744f98d8e022a26bc3a522cd13462988e1688fb103420a8d5a88ef106c6b444758e6a1dfa239c6c70a0d11b61d28e26862b0dac1e343078ec61d2213cc1ab0497069449642478b7a464a0f3c5db003e1ddc2ec40e981d203944f140e795a6277c073894681f3068c0da8932818311742f383e909ae134438081270b4e128a00ec56925450006000801d190d000600081e7083e03e4000920501820b3482492c90a7e151434f879915f62c0428b851302da253a0f3c0c10002481434f903a81f3000490280c10d3e4b1a060c001240a319406085f1110614dc2a284e1258e40ec820849d20c60c94193881a81830004060903b084a322c0008c650182410422f834f067a117411f826f207610f4212820d25920c5444b8c970b9e17cc7ef86df1022184440b8f711925030663d800110d2107c212833d240a0d2c16c80f9020a12e496485f3062a030430886191916325c6418c9318e6173c3e8847d18d6079c63140c1800221a421285268073326c2778c82806316b43a0401d800200c400e8c65041a4b2418a8c8f19062edc3cb89a50c26317c63b8c8b1926030412585b680630074244800125920fcc01888190f2e17e4304842c80630fcc2448001259200c4307846c8063000496480311916182423a403188ea000496486110cbe00742f992050542319410685f1062a1b946478c5b18ee31cc64d8bb70072317c41980c118f60b344418c9718ce19c475c85cf04f2204440782471046202477d86870d12181c2ad84c509f211cc31a87fa803b000496485f1003a0c1c0188c82860f31dc1a78345197e184c6398c9304ca1eba018c00118ca190c1a7833d003a08fc18a85f1259217d464585cd0062012c2f986ed0dde0fcc23b8c730bde3c2c3088623048a326c40783070c8a31ac03b8fe488ef00042f886f30de23c3423a403198ee322c37986f118c600c4639861b1e1a11dc64145f5800217d4964447788ee1ff22fac9a50c1217be641847588ea324a293cebd240911b62168868845b13bc580401d800212241169041003a206423692c90be218ac379854906a214fc29b842d197e3c0444c8cd288db122429f853710d216b40008c6508da2c0c246849515ea01dc456446d8a7e00042f885370de615241a884890c3e10b47808643240a11b48208ebd003b00042f8802b0a6e151429340018002007464589a519050ece37986f10b91007600e874307ee324a00ecc7f07660c542fa85370a8a007463390490bdd0ece18a8fa1102239fc3e184c718ce412464b424b848a092c1d98c728e87000464146ab95e62afc3238afc8c8b3bec3368f7b0c0e1aac35687431612191457b45f988ea3362000c0010bf21d148248c7f0eae319a3e9c661160d1d1663f8745098e325a3a2c5450a6e17be26e8afa80031f4c1f983150a6e1514666800109ba3344263842b15d500063e983150de21bb42f7904923861a9415082cd238633346588cc90992000466986c7135100060af84ef00021d124d4ccc9067a14fc1a2853719aa0f142d785a3076a302a3e8c1590fa126365788aeb0d062b42495c00b000e0bd40a5489999721a9c1a2834b19920c041728ad8912f323c4958c769107009c81847d38fa621a618a8aee8fa7179437986f10c56172218ac86911064b24305860f240a102c81d83150a7e0d141a585450fa640cc08283010a0e320c64d8c7b18e613bc0b082e51319220e18a88988fa714dc2a287d290d3322c18a84151905206e76a8d9710d223cc0da8882903308b43e547fd88ea32ba3d7c24b159508b62a485370f2e08b42364315935226942058c8b18fe481481d83150b9e1a7c64b4315935231fc2f88cbf18e64b243098c930a7e14dc379854906a23c0464d85f3240a0a84205802b134a322c20e8c871d2a28bc647881b103218cc3d787fd0ce2325c824889718f6319c172815f062928be964861319261f2c21e8c65041a3a547b88c8e9353106c64589a58bca28ba4adc9a9134a191c4ad4cbf8de61bc49484c15982a19845b94c95883a321a517c6f30de2486a4eac0c51e69079e01d81e692571bcc376892a87ef1bcc37783f6925708bc8f3489998fe10346414813956e493c44c88f30346220a3cdc9cf12561e6c0d4819f145d1e6e54881b513a91e6635f850684f309e43cc879b0cda204c64a86210b9e32fa964c6f30de217c42e452c7a076126c82052a386e24a8a785c0391e1500c601882491e154b16768854ca58717b495052c1821e445408a52bf922e191c48052bd86de060a2ecc4c70bb21a22324c63304321922785c5fb1e15437e1bb856921bd47261d491c89e4b0e7479252b38b2a0e6c0cc4e4186e639048af866aa047408c6b945038a060af286ec0b1094937ee20587b387861eca6aacd551c0e105c6fd5023881a35926aac3f308223552116c22d18c937fe11690228f67182c317468b87161eca303c6070d1535566ff840d1c0d1dde3bb81d09a573dac1314d1382ae344a1e1c62d15de1b3436485e50bc60f0c31685df25662c146958d5521b94ab60d18a60a1bb2b949568b010a2a146486e8b02a55b1aec58387291ac9) (ReplayFast.packedGroup 6 0x3e3296ad28b246d13462688198a50f1cbc32d41938b8e1962052c03b014a02a40c99286a4170f0c905452f8abe10cc29751ef8c8e47ba6fdc6dd1bf61b8a944c37d25113cf62f085df0e0932560cb81950a6232523bac00b000e052a223c4470c93175c79e87750c914a160bb90d320fd272653089c915c9468e071817c9393068c4f340f99972468c4e480f914b5468e0cf81a913c13c3672e8f0c9e2f0c6c78b4c11891a3042311c36b0c4510660ba91a2881f10642075221861e4882901c56521c1139e19084e6a31715bc8c54efb8b323bea412c36d24050c5e1cb83168fab163c9424471807e11c222cc7330fa90b8e22c82e284330cf4412420f8432083a832d1b520c9410e30c90429e2f0e7c78b47a58b0e1e922dad2730b694a0e1ba9282a2570da48954f0786ce3c1a858c59b2161338e6388ce2857f000415f4e91864e3a42969c72f20f53d861ce873504d508c61188f611fc54b4685e91488f2f46346328796998b1cc466252cf874e0d4a517c379145d4b362508f1aa5970a4492542b7861a0a4415b4e4d8d323932964c4b7211d484e1909212a57f1ccc13552a3893e33d2948c59521a9489614892248f8715543e152718b021c523a2c5770e89498e33080952209373642590b49b4f128471d42139b9a37641098da699ff05740b08cfe99f305740ab8cf8a49f1cfc7b6522f89423cba74dc33d1c2d33d62b38e9a8c3f187c67a521b8aca43b2900c7330f71479e2b285aaa38705c42c69192a337126c2d551978ab20ae2273c13909cd46562ac9193886640d2793c7391e4d462e34b8e24a187141c28486a70232430a898c597245d44a624d85b299bf1c9c70a40b780d201e400940b5816e02d466f8cf2a2234afc45f50478b3a411c4d6509788fa355a825c00d000e020a819c7970f9646327bac00d000e3dd2818c29306320b62815ccd70d494056373855b0f69403e1d28f50a017161424983f5090940161c4838517e61ff45b34fe5874a027c0ca46458b3619127efc3a51cdd3ed61388efc9f531ccc6604fa18b223dee39c85ae9eeb1654736809b032d3dc606090ea9ecb030463e42b982e20ae27b0c0971c513c2e1b7856b20d6394470b4f019c4e46d45204efb896a04f42854e51a56632846344caf83fe098c7288caf04713ae619381688e3f164c39b839d0e3d3ac6270919b09b92c2658487bc88970f3c2254e6f8b2a3d4471481989c9316442934cc58b2615a438f852b0e4133062b59110996f12842d94cb395ca2c1c3948b049947164c0564ca1809600847144c9f9c4e325619a818898ef0dac8874c6f86f610849008e810c2319342e4452b8c2214ac74047d58d7a1f52566c03f08052ae633a8ebf0d4924fe2c88fb480c30dc4030471b9c924272386c12b026a3322282c02508ca0fc417fc5ed0e190b8e31c804f08750b5620285c308750abe2cb86bb0e350ab618d8eb681832c2441c403195de31dc01884151ed6320a018cc770062327c000834f06a20cf41a58aef192a31cc63d82af18de325c20d8c7f0bda38c40608fb705aa319c6478c5f04820ab410c8ab8855f00041a5833d0d020b5c1a28c6f055e105449f8c830a0a0bfc63582e31599324e22e9082990f2f1458f8647176931de6458c9f0062000419e85370696151463d8c6f0f661b4c16b8c97055e24fc307862f0bc613747378c7e927f326c63d8345069631cc180918a8b9f093456143f78002330465982af198909360008ca11966328c10c8cc280633ae40188c8a839f07ac3334031993e00c432b85cf0daa1b3c63b8aef0bf61bcc3768c97193619c420a841b190631fc1fb8c93049a1dcc408893f191e17a40e7424d8bf6093463380291d62323c319893f1012204263bcc9f0d9e2bbc29f8545082a31cc6438c828caf000463745cf8daa173a018cc9f0cae00c463b45cf8002174c2e78cb69dab107457740318a7e14dc37686ef0061321e7d48c8680630efc0184cb58daa1382652c6cf0a15321e285883c8caf321c32b8ca5000231bc10a8c8e994b09bc75e8ac2994300046528ca11969329610a82131949195e1378ebd0de61bb42f486569d7b00041a7833d04721f3c4124c879d72322c6438c7f08322bba75cc6d9193d328610b8ca09d2b2e2c3308c5099bb1b442778cdc9c970f0c2e44cd581b6391c669c3351c2d33460158c65202a403a666c3c30c5d3326033927081d301b47b240e781d2039a65cc9331963252c0d1891e933b21c44ce4caf8bd64652611c00b1ec130462488c22933b302c60885171339318e0ff8af698b7027c8b54b09908e42d257ec1ff04fa09a257bc3a5212d2bc62cc846c95d7164c38d4ad38e7636fa568c73b0b3d2afe32186a093530e5c4d44317862e3ada517c0730471277e39390ea8ca71cec32949a9862e40aa4d2c13102d519a633483c8929f39dc194873b2251251e1b7900a91330e4c330809315c520961a78824912f396c8754869800208e23a1c36b0e8511b604f846c9067498c8894825800208ea40cc73b09ed205e1b783c08ffb027c7f147fb873a1cd488e47d187ea11fa3e1c72d232d1ee61d4826a8f5f1a6439d8c5c8f330e84098902a8f2f1a7c7ba4777853e1ee23abc57500ea062a3a2c37d03151d0e18b90048e030ea48b346e58aea44c21bbc37705b11a1e194816c8c8b0ea47f5463586c6)) (q (ReplayFast.packedGroup 6 0x1f64454879f05660cbc14887b50866238a454c26f038e08ec55f88a899b70de47348b6104de42525b0cb6111d6234448688df249a246a5b0c5810e26214c3e088a306ae0ee45adc30d114917fe46288f926ce23ba0f6d39d038a168c25f925b22d21c042ce81ed0d9e463c8a080ef0026012c734874083db04cc0f6816a897f496c8b481330a1a3bec7ad803f0a66004c02592f083db496c8b4814303da04cc2cc84bf0aee44d47348c5d1dd231bc07780690d961b5c2ff861c897f1c04574830b2686459c1a093511c320de40a18b5b097e2d8436591ff1eb6179c25986a4897f38649a18b5b26a23c741859169028604cc56e84bf0d9614347ad803f0a663e2c9784b619e3a2b7425fc4bf05224dec5b044bf897e4dec5bb44bf8b021ba49bd8b7108661a0c63e8cdb1cc620e425f87f896b72e849bd8b5a89831984260539da4ee2c5c93c8885273706dc435419386a60b1483092890b82064a9ccc00f000e044a654d1770aee3f5c376873b24921ebc654923701ae3f521fec62b07f94e5e89985b283970dec83d41c98532088a002c1c9039600128edc6b31f3d19461be91db25a6044a308c6510c2146e61d281ff06f2496c268933920f239b48dc8e2689a304a407784d09f7f17047df53958ace169c24d931ca7271b743d986e2a7230cd485e538fa67214ec0778fd087b70f6c235525b86f2496a9c6c3291d951d961b782872131176613d85d884571d9463e4221844208ac1a9466b8cd63e9a9c5c0fb00f24af298cc56b26314e2685a8a4aa70f42d462853858e5231429c1c37926e94e06394937aa473156c3419238a6ff41147698ee0a6fb41e48f6537ba4761f9485a4f1f9cf6201478f806b027e4ce28e6d15f239a48cc14f53798e4e3142996c7350fcd440e1ce8735220526a63938c4e862f1cd499640bb935202ec18b53778ad24ca294ec3a5253a403a9bac56b20d6385c010937387424be40258f50a6e344d46508e68a6df1a0c148830d1cc6038c85e8182a6db1cd46df5091a1221a829b5c08d22c54da604693678cc212342604cc586f633129b2c7390b6d4d8e39f87e687fb0ff421553618e7e13da9afc3db22d918a62b68cc907ca18a226dc61709b54d762f683e889b71024743803f09b54d6e35f86dca6b318e47405131826644c29a5c39b0b324d2c2f7418b86f201cc0c55357826a4ae2837c17f02123e946508a41007e41ba9aac59922e6067234fc69f1ecd3b7676e84fca6a73d8c28652b980d601ec009446987ae127495c8468a6a3061c19a9166a69f0c3431a533fa162141a118c3a904613c0e78184cea65f4504009526f830e452419b833500da018c99f512d8dca01d42ba924701de4cba712c0fd1e8244340b3813701d12ae6191912c8d3749bc8b480fb01de1e021fdc59918e212b42b8817307f6389470b84df030a1a6c19a833d07be2ae40cc804f22e50fee2cc84ad01ee04247d28ec122e6004c1fd906e9f4b1664256857102e6065c7138c9f22e60d147d252e99cf632847eb4ff186f23fc2937c13322ce45a4974833f066a026c70b926f01d14d262cc8781032e4d2464f534d8b3217bc1cd8e69226a4d2e6508198a693018c8b953479d824cc29a2d0bd1cf54d0e09980fd1d7138fe87582711c7d3f4e25a813d01ea3f4a9a0c12b026a03a299fd14f0f0239b40ca4c958f02325299ed2b70df94cbe0c483350f02065464f812f265e39b23c0c09b0f014cee07f8187248e452419b806b229e39b4009833522f2065299cc3a520f2065299bd335074215c40ca8e27027614f40748fed26614cd604d916099533fe41cd836f02e643bc6548225050e0d4c06c9078a6674c8c7f153319d163e6a997c53d1fd94c8e04d93228e8b0dbc1cd8f008a0b0df42bb85050e8a00a423c83f10bd24a221bbc31b06ed4cb63119258a6573dcc734913519423f8a994c73915fd4c9e39f852681ab0ba406a53258ad21cf42d750b19fc6416c8585323812e3a2c37253218b223da298fce8900260f9426f50cda48e433298ec0310a99167e39c859ea637100420185bd000e0fb298cc3790ec201a470b80791fbd3dee2b48f7aa02f0fac1f48007202d4c5e2528fbaa62b3d6c28486bf05bd3b467b990651f963b42989c65f26231ccc045530f85aa00241f6530d82663d6c367816aa61705bc3da53098ad60de43b08ca11c2d4c1e39e856915fd4c162b585aca337159c8cd4e8f8ace3a3a981c6d502d94c06071816ca5ff1cdc2d743a387463312837c59920dd4bf6049809114e93d1e83c819c844f089c042437785260dda257c4551e8e3ad2233c56d0d2e4ae426e8467095e192c2e4516f86fa15dc8b74bcf950a23840d78bce9fdb03a47f68054a5f703bc07452f98b2a04fc0cc52f788ba49ca66ac17319aa153252ec37d14b94bd6321872521dd4bce1028054a5e30de40c450e58522439272ac33f1ca94bbe8369139048e43ba976c09f04cd46763998aea9efb0ac47be4fff8ce23ffa7bed19d03a100d601a8f7ca19b159c2d6853d0f0601d486692a2a5d709d40dc8920a5d3060c0c283350a620662973c6bb1f4d38ae1c98e2aa5cb127406952e38ad63d72970c3750ba14b7e7f1874084370d9c875864704354b7624d8f2ea5b71a3c96cc5711d16389273ec72b12352be673e8af887971cec1b883ca9fdf1ce47f752d783aa) (ReplayFast.packedGroup 6 0x40fc8ec86509b63265c4b5893922f2268a608c375020e060a3bcc5990dda43bc2bb8e6922ee0b8c66a9348816b304405a80a523ba3cd46cb8e690ef1304605a80a50e4a365c0e081c514ba25644cb896b103a268242dc599014a389c19a885b0ae23e94004901e90b74e949d392810386216c42e8865132b03044ef48fb9c4e0d0493f8c9e849f15c426e84df0d1e07d474542098cfe1a742e441f58872082205aca57016a3f8c2ce84a7014a23ec967824f1d0607d421648fb8b3a129c0528289092a1d5469e47798b3a129c14492cf1bc902d66cb8a571e42167425380a505121de405a88fb20de462a47dc59d094e0a2460888fb1a791de6608859d094e029414487791a7923ee4ca8f6f0a4a23ea127c0ad0b3a129c14487791b62374c6f3824f11993c862ce92de9bcb196c3bc91111bc91afe1fc862b0d7d3b6e33d8f208d7f1afc30e4a738f9629cc11d4883a0c601fc44147038afe3b6a2f3c5e705b91936381864d211d0afe15f8238a423177c90853db84020152798cf310a111c1e9e9850a8cfb0d4c33e867b0a15184638386110db94f660b6847908554f5e3938b04a7ab1afc66653d3a05e141a9e8c4130dfa33f61b18a1682bf34dc0af8cfc9ffb16f47fe53cf8dbe170490ac5c50c5d1dee0bb877aa113422411e4f6f8b3a3dba339c5550aa626ba2fac6730be94836216842707860fc26ccc533203236642834883847217ac441446588564854232823a8bd708fc2f582388ceb19d4906467d8a8a19f41a940b7802602dc02a48b9840222e20face830d9a183c0fa850ca79b0d8c1b08a32980b30143938c06a797106c6ac53c7a78e1cac3968c58a79328c40db899ea78f307c3938c1c9fef12b47fb53c5981a14844cf4a6f8122024c53753c39e820c9c99753c19ec63baa2dac3e90bda16d29dfc4ad0a0e010c7b453bd84ea2b2a9acc38907062a2208bd359022d0f661ec85c8890b0fcc24253bb8a16141c09b8e42a77340ec11e53158266166498a51d982ee47629dbc02902cd3a164a0852115410396742888110ce039446b52cf891a24025adc6ef03fe4b3a451cb5b11454ed635286dea76716f41f853b1884e10b49d7c62d07e14eb631e93ab80a610ea7cec49918050a7e14f85c503e5139e7ce8f6b09cd4ea624688fca74f21bc290890ca74b21b4290890aa03314cc80c53a387e210aa90ad215240a10aa16cc6c70d9e0b629d0c6db059e1b829cfd15f0ca9103e6ba840f1ab14a5e1c48393252d2e7e5cf8993061a26129cec62b0c5a17227a3c3a51e8d12ce259850a973f0c441898b9e9057481441584dc8c231ad4308536f85aa1532978cc1d256331f4606527f8a6a015293ecf6b20b63982749d3991d26044a92cc30d15b146ce09b91b2a44b30145fe8c7d174147fe1a091b51e2519de2cc83a51c4e066409e90788587069444240a58cee069405282c3110919de8ff80a5814a0b0c95843af895a15b433b42c3814a0b0c8c780a51f160b0e1d7938d058648940d888f4a44b0b0c8ffc0a511350b0e1d7938d058545d600991750d9e4cba8d9c12d00250ebe05283af1cfb3e2c8c743af875e39f48d98f611dd2336a8d9c0a51cfa0ebc0d78f611dd23ae6559872715610ebe0528eb9075e463e44d81ab10d5223644681ab10b9425643281ab11250ebe73e938b075e42528bcc391012a4d9a84ace7d099a3ae44848eb9119a39f475c8f611dd2425286cc12d01de05a284ac91711b6421e7b289189f1716747994f219e260d4a774c73b21b13ae60d78e19014a2a6c0528e7d1ec206bc53a937b156539f605282c31cfa06c444d4e7d858623d2430c1c515250ebe07e8f41221a01a400981371d710b0e0d781c5152602960ba859902864e741bc8e19014a0e940ff8e27033202849b8917300f246cc0c192f1004e14dc12083531c164182052d39d06f202949a6839b0586218439283c5075e496466dc9190e4e245a5b0c239047a177c843486190c23d8448c48618bde023470c88cd120217fe1c99366858702941cd8b17273a4d341bc81c105861c941e283af24b212fe4e284838e4e270a161c1c1014a0b0c58b8f6113890b0e0e080a505864e721d7c5990736066409e91b502ea46cc78990bd1cea4af429b82c885872c5c70c897303db4dec4d640a583da12fc052872511ea070c39587b910dd029625f81ed273a38641bc81430b3205d42ff81c310ba21944308553075e02345b0886f0dde0ea49958f73236a21b466d885f014a42f42bf848d0866060c1618f2b0c86490c41c87e10906197c9734cdb87523c04433932b26de21b21d7c14310c20de42cc8e27032e0ebc1a0813d0282219c45c801322ee01e48d9886d0306217c34180e305220c347314b61870a38649b48864957f0de42b892f120de385a2ffc3790b32218c2ff88f907523c0493f45ff90c62afc04688c5028623841c58e190e1e17fa55fc14311c216647138197075e0d0447888b922e645dc8d988f71152234a45cc06900aa14d497848a9861e489225fc1ed1e410ebe45c8fa4865f4dec4cb41ed8b4607b2159c2b30e5a39f2159c8f90e4e23da0f6d39d26a238640f6927d097e1a9c92d916902864d0c046916707020d04099870106f216642ff8cdb00ae01a40549141007e45e418586cf0d9614240718c5d09522d841d788a311621ba42c087131096))) (q (q (ReplayFast.packedGroup 6 0x2d41cc857104fe092c40b83250a4225844e189c5208e191c875884110861f6c374858302e2154c21986a121821edc02b84bb248a26d249dc9c32486267a2b8c5710356070444d489986fa15dc7349177226a41ec44c493594d6191c5584571838606ac2b84927821203dc463c099013a004a446c3cf218121964f790eb144515c654980b5073209fc71f8e79102e1c9403083250daa14840d58e85095a15c492284dd00ae0f345358ab1091a47ba290c27f0a411d1610386668a4307fc51744858356275a241d0eb13f102d605a8f61016a120c290848512da06dc0d581c1140a29c4463934d127216640a18b8116ba32a43a28b6311522df2290c483187d121624180b5090a0294290888d10ca25740dd8927269a337c4d7488d83822402290d095035e070449d4485890626b42908483016a06dc2428727111a30f2242c1b7016a14842418485111b4d3451e4485836e148405a85ef073616640cc813d0f0202348da83930b02120c51e80e90cc24af438a80270052213c3ca874d111a12141378f49157912161cd859d1ff2205c06986d9090922361b7859d05022d8406984858912128c242842a8e07025471545218a42120c4d64521890606ac54d448389062e5424185210d4725cc0e088cc8b4b22340d781c11269148624180b512e606dc0d58a0b14ea16649a681430e8a24e46548b9316ce2e144548b5e890702d42d2852109064d342f784bf011a17fc4e244838a42271429080b50b4a0dbc3518725090613dc2bb87af128239f44c78c75130205c404a896114f219843f187028d4714848bc89408a4302d42d286a31b3616643a285209b374d349eb8f308d4706ac53045a59cc6271405a8e970bde0e6c79f83711cc63dbc39285a50c461a8c1e3892d10b2260408889b50502031406480eb254e366a7b7cf3101693a5e7318e969e7f398c25f8e97138a3cc62f78f21811a17fa74bc92d034a2502731c1b713cd38fe0d58de5836e275a42cd27910b127a639389e899fb06944974cdda1d6191c02f909099531c9c5c94ca78c8e3162517c36f00e628bc93392bc94f30e4c374926094db0db41408a209363245c87588be932343c453649898cc22aca4c1cab121d629aa4bdc36919f925de4b090eb1385259e19f91d092cb3cc42834521938a1484625495794161984528488386f2220a05bcf13016d2556392939492a7180465444698ada11a2297c6e70a5d23460df92ea8e0712343814495892a4b3a42ec3a125f1216e1ab93cc8e370e1c9ac467386d6440a15fcecb03fe0e6413d907f06da0afa107c6e7041d14962b2871a81cf054407344c98db2337225ac38507120e1c53c4473870a0e2446843fb8706401205ac3fb016a070c82343fb816a123460142018402080c21d42eb84e2258215ac3930cc21c5c23f86a721ad02d629281b1038602d44a041c78362070c4a040b59bca149465381c3038a16640a184b50ce638fc05a8b6b05d625d44b6897710ba25a42bf893912ce0c3414881c712de12b42b8898707f6430c04d809700624dba0e3c35d0c6a1a0c63e826f1cc620fc42084c90f421f6c860880b056a190c3238057038e08f44a942eb816a14940e18de5096a38fc0a181c505d621944d88989135e24e485a897b1096214c186883b0f8231f45b689ab24d62572175c525028602d45b581c31bca12d471f8673038a0bac437936910b50bae0a1859912720bac23989870136025c5209331066a01b447dd173033111ce49c81430b3225940468e27032e0cd41a0813d028203a447d818322e6009c066826f08e62e7c85a884b107643ac92186430482255c186895488e70d744cb8efd161211ca4b2c96526ce2e7a4b2c99726ce11ce4c9898513722594341829106f201cc87d8e6285d726444c189c7061a0d5c1489367216a02344268853032e1eac3e0811905d502d629281c31bca12d471f81430f724b9c7f180b508e6197c0468939135a270c4c089b50e063a5c63e4e3f8e4a1cac39687b9138d12d60a185990dda12d26f2c5251b63070c6c8c1bd12590bae1758efc96db0d647da49cf8b3212b44c38ec10136031c998499786ba38fa44ccdf72516044a292c5250ca3273c4cf4525a79219442ce81430a4a02d444c874088e71c942cc8173095a15c41fd80310a9a261c04b809b05aa11cc96c49878ae216647d2806d193d22662cc83a91fc63dcc8da8097027a03a499893c48a4b19449e487b91132265c3dc89871b220fec55f852516d9364655f852116e12afe33080ad1b21265e32893c6930f07040a188f917aa308449c93c7175a22a460783fb0a4a2fea49cc5991fa624e403680630f0245cc0cb49398b323f4c6088c9522e61e0447d4899828616644cb896b130e26844d1838b086615fc39386610e2a22649b3884b10c6023441d8e27032e43ac19a813d028225640748abf1172060c4cc90af18fa25e23bcd0d3047d1946328877912721c946d889cf83562a4a49cc9cf1cd2015c1be90ef20f6190c49c81ab0a422a3249cd15b132e25ac49c89a30d4210cc04a8f3e8ef31bb42cc8143279212d62bb8e6922ee1de405a8063269245cc66a84b505c64a24363850a8ef339a41be85770ef237dc83d80a525a9374e0db8a308d47166483d84ad0ade1a8c34b83351d620662328c6ed0e5e165c15787b9139e15dc734913522ee) (ReplayFast.packedGroup 6 0x16542b292fe8a5f1af4580873f10d626d44e1855909561b9c39089c50b0e14bc7858623125a26044bd816f00b61a0c075855d0eb21d743b187f90fda2114267843f0dfd14be2c384ab10d61cfc381894106de05c41ca84f7131e0494048870b0a5d1c8635e89c3136a21ac39f839d0b261c7c88b92170ce624b438189810222016c63492b30d06442c075877512c23c641b68d9f0d960f12385c76f03211af64d69249260e1af4381ced910d51af66308643260e1cf4385837120e62c0402b889910321f9c2d98489138a1af449e896f24c6262a35ec4ab0ab21ba48e1893289db19847d244c589ea121a228c5690e7a426a1adc82d1c420e32198c0d9249e2702196c4c502f90bae392909a85b310cc2af86e70c8e09dc02e8f93206a1f7c198878f1e0d0a8e0fc827122c50506323814121d5093e0fc82710b1e1c0a0f5d1b121d505067c3884081b326b44cf89c101b207ac0a0886b037224b498c837926ca25cc9ba82d9138a366c9bd4141938203640f58595089a427c4b9892d070a05bc2b0835b08660a8c4e286e90cc2162c127898f1ef6366c4e190b51096213c429875b10761ed43a687c1127638dc32182eb13760cb40a0808d15c612248d08e3b0f9205f20a0cf5103363f341a08141027a1de2196c26f1ba20ee2175c4ab091626d46d389a6849f27142c5844d12e61984374909f125a05bc2ca817502860e844dd8f510332023404b824f1b362b8c85a8489109638ec3da84ab13690a8e84f892d02de16540ba86ef1fc63dcc1d4873308b2480404d8cc501161dc484e91a5131e26ec4e186b9136a03743738e41043626043ce8291061a44aa127c6ed0ad20dec862873903963ecc8a88e80843716148a241eb8ea2427c65c40d9938203640f586f5043626b44cf886b037224b412787251b360ea482e86bd05b1093e43590f112c1086e4e080d903d61bd422689ad133e25cc175821b138a366c0608976843711344b98385135a157c4b086f50dce16547f183a9011a10cc10d89770e4a417439086bd0d76197c84e82d913763d244da892d0b0a1e4c255930a84373f8c046838512c220e43c893131e9107ae4e1856912c226b42ca8c6d138a1ba49b2873921be24b484d909d130226ec4da8587060d03663a889ad01b21bd432d89c10436267c4b08941196225cc2b581eb21da366a0f5c56b128205c4323835d0abe1b9c8758839107e210442387a10fb610cc2c687f909520a8c24484a108a243045778057079a0f3c0c48ee1136a0cd419c837501c6249c4c090ed09ba27143408833056e197c4c7826d03d207ac12742a3a1563d744e289bb09da20d210dc6f50dce0bac196839319be267c4b08941196225dc1ae864703f2086c4cb8171107221043d882a30f1626048a990c8865b25044e28fa9196103664d689c101b20cb443647519e5a21aa196c89914bd03664e189c10fa21ba419686ed0ad2267c4a08cb112e605c42c7817306fa44d4071873921be426c8aa92a525de260491b89bb136a1a0434a868d01b212ac81c8749073e1d4415b8ad890db26844a181ad10d90cb63e889c305d625047da896121be1ce41c9899f196226041da8661012a39a489a92a521de3d2402b80e30d02190c196879285d70bac4cf4fb592c2163c0fc87038cc21c0a3e8c9c518da270a245c5850866122c3e848fb8b3223ea183c16f214a12ac1834fa5812a2b8a755c59519ad252675589489f1315942704f83a1a608f27bec76f0a5d3dbe19c8205203d3a1674284009e7f03a40c448998e722262798d04104813b4616f80d09d0b2b34731c6131ed6099a2f3c42f0c1a109a2f2c5e505b90d1e84483470bcd0b66399808b240215ac16c4e3f8e66452a717c6bb2339366e4e28cdf933e1ca44e147c9898a26d216cc59b07521bbc768420b86ea1bbc1d4859b0f923dcc8da8fe31f961dd47c6926d215e082c04582d91f4d32a62ed8f7c98233dcc99a8fe3027603a46088780971b42d45b74b7d8e4a188a5b1c36f1ce52a161b584f693d327a452849a993524de46294a41823e04745424967a66a4cdc04b8a4126623a2c19b806d01d204fc258465392ce194a5b0c275122d1f261bc80730f912d762cd83a9216e3f8a3e4cf731fc61dd43e4818296b30a0440b4abd84ee2d5a18dc5770dda0dd418d4869813e11b499a8fe50a6214f409d8fed250518ee1b981ff10d2106218dc699251e3e2418d863b1c5e41f2538c1c111e90dde34c837693ff02d44f7c51b160126be1b8881892db0704442495d8a36304a350c6a117191ee62898aa08f6f2c4c8758b928e4f09fc1cd81ff09851a869248b828987027c8f08fe4897f20b485a89fe816b092c4d6824b038224040d580b504962bc454d426b8e7637da125c4bf0e4a092c261826b0f72160e7c189c484d712fc26180b50496166423683a504d64d3442c4571838206dc44245218a422ce43968b588a431cac3938b36897f092c26184bf016a148433b886b037643c449691771385148605289608987123412580b50cee07040db84bf014a1674253888522ee196c8888d76897f092c2cc846d0169092e12585711281092e2b881b10496267c39280b507321f9c13584c311320f4a135c72504d612fa125c1b10ae2267c7b081b10ae2267c0d7857110d602d41cc824b04fe0182125c1b10ae2267c0d7857110d6)) (q (ReplayFast.packedGroup 6 0x24944d18863065e218c70c8e1512b1230653888b386d6284c4e2892d143221ac6388b0111824dec45948c198e2386470a88c094270dac4ff896d18e2284c58081c10a2e242250cc0b5142715d47eb934b031127b6219917109d713ac23f49ad836e254243bc96113be26b2335c1bb27350c6e28989b484a30c6c5af866b063621dc4f681bd14763dcc7f180971cda2ed41288b1f016e285a128c433091a15fc046838504e207e41288a170cbe03ec8db816c89f71cbc2b984fa93db19ac43b831b147602b45e392bb037a284c85a866110a61f0450c8a17016e39a48bb89ed00c62db4736915694334aec0de83ad0b3a1d0450b80b70cb6321c70949ed93da2c6c87485131631284e34d916914323c8450940b79fe231d492d80ef0a6a02da51dc66b10ee44b418d8a3a9bef026c04b914f1d1218a43c04a3b837a285a503c46f21623e5a43bc31b0386260218dc31b0cd628ec6fb8e2b10ee0ad40de8a090a26281a715c9ff12e537de39680b493570ea42cd89aa9823211c55fcb95105a2d9a51dc66b063606f49708a0a910f1c946fb93c6863719ac18d859b0752221c4d5cfe3236a025c4cac0f124b9221e44380b5041627fc6c8420b9822082a497c27113f11e1e1388b5487b7127404d878119920f6a18dc66b132a0c6c3c381bd20da1cb415a88ec8f0f41b40de8e4d13fe24b218dc31b227606f4396892e86370eb418d87251d9a160a18dc31b0f0e21fe4ff89c48f0f06f489c8a50863706f434c887f13fe02d4496831b251239a4321805712c243244dd8ad9235e1e1a43fd13910fd26561d693c70cd606f44ca887713cd26560e189c5075a16743a08abe927b12fc9c4493b837a294244bd389112e28ea497c79711db291c461c51314852306289895e9167144c4d54887a5c236c243fc1c31259215e497893918e2215a43bce3d221a01b4031893a8e5b24f4080872b8266059a335ce65038a06f4335872b118644ec43b472b8cd606f40e28e650e5a21e499590e911be235c330872b1166215605287988e571cac2c0827103f238ac04687c3a2d21e662898b008e5b44ec43946b3838a2212335c1bd038a399433588c310ee4d0c6388b010a262322335c1c51cca19ac46d81bd038a0c9c78388848cd706f40e28e650f32237445988790e5a1f0c46f90bb0c8a235445189968c8b3dcc0948fe30e02166c37781750aea4cec32285c780a6153425b85c50b8e1acc33547c383f209c446e872d0f863dc446a47c38b02237439686611c5602348b48b010a264cec46b4799838a39941d683270f3221cc3ff910d1c7a23b429890bd221a015c3ff833f075232f448d88c110aa241434091d28f3339943cc87c31c7a14c41ba910d064e42f443ac33f209d1f0e0e281bd0e56221c43a899510fd1e663958581038a06f41d687ff110e21d413881f90f322c0485a884b10761f0c340851311023d9c43ec51910f91e669b5916883af0dcc193817507420a4c3cc81d722be1ada783c0fd221a01e40348e6d02c93be6486882d11c93b364ff85731bed39960e181c510d5398e5848b6c90bf070c0e2885e9b7b00840664d5ba48e1b942e880ef066e16ec6ad42a78ac61b9c1af805f1b7a43ac41c88430f621d3c1534dad872236b2710c39b18b6388484c4e418ada4c7a710c3390985374638684b1199136f6323805f1e9e43aa0f0cf5503c1367e0ec8dbc9b373e142de8e6488d30f5c2348ee49aeb190c8684469886a11ac8f484689ab7004c04c91ec930f4c8c4c34cdf866e3f6a070c33701c1335e0058007029d33160648fe2997332e49e58d749973105c20e8d5a882b35d420a8d66996300a41f641478086051a656c7f31f321a92381c009000e32b2287c0090a1d0c4e1ae83130e05325606b8f0e984f01bc7d54a5f8eea3d4a4f2d2731e610806100854c938304d409590d292ef41240b6493da2d23d043c0493b9cda14cc2988199032e0cfc04d87811df20382493c6610fc10b1616290088f3b0d7c0fc879c90db404c43648999cc61012436c0891d124602258c29901e612c2422c1f704c52066980817c8ca70c941b891230d32194a0aacd5102aa347a403c3211f1d1fb683e826c8fbb12b4758471d893a1f72358c57304d513ee3b8808b0d66279427d917a83c3078487f846e8c97127406744fb8e5e1ac4969869724320cdc19a8ecd0c9613ec2e4871d0c121b6a3f2c72f0d1a3b323f0d1270fbf1f9424547d9a62a45a23e8c4330f9319843bc47a38866086a3cec6610f4908760fc82710f461e7c3c587bf043a4bd45b644518632114205bc0730f02325409780b68f2703ec0c2479180ca1e3e8d9816a8ef31ba42558c27224d1dbe1c488068ebb39a4390c3210e411d46148830d24951c869a0816a86630dec198470ba29203fc9a081688e07157c863452f876e14ba308c0f102d914be1da8dd888a30a4c8f84331a6b6184215ac3271c6903c60788101002503664e080d9066226b4381852f1e161644385845110d63d344e1873f2136335c3118533125a26d44c0805b0866162c885855d12c21d643f388470fc20ad44b9470ba4022712381c7030a5e1bfe2c893268a5f14bc4d646bd81220e32297c6bd160214bc43589c30dfe27143858eab0e051c2e1b78f0b12821cfc27b898f024a024493187d512e61d9c3f387d91f26258237fd1170e06) (ReplayFast.packedGroup 6 0x2ae44e583d3831a06940d581b107a628ec492887518e221c251dd25f147521c605a8870947706c40d28a3107a706bc0c682a106d60c941e98367221e463a1e9cab906d60634150832514760d9c88783d2947706943cb8a4305420b0c8798513043d286e0d289f89307260c54d467f81fa0dd40b98293073e1e2c8184665965e144c59846639542144c5534209864e19fc35d8ec90cca198c7cf820923d61b7a509c513148d27a601290b893bb00ec6e449d983e6099a4e8c28d0c2910a6348842885a30284051861084870b4412149a9980e20b45e5486590ca28724b2c205013210dc033805488fb15d432e928288ef425c23e847689230c9463b44298d3a12447cf808a881f103c21489a692b3371c2788e0690ff3a8c7d1478b9f023c5a3a2c27715851afe04f83a525da098c30487448ca749ec0ee44918d3a1a443638652881f124420745c19f62170413346539f3e3e9a2e0c2631cbe397430990008aa3027c1d2817504fa07fc1b98c6300ee406c65743af874a3f4c871907923da4d521b3c21f03ae0ebc0d28367125a0d9c638831a88d742bc0c143d99efa36b21d7c94106cf06ac3c5836713fe06ac87b828e86cf167452b825113fd0cc62e085bd0d89087e125887f0d46075c55381ab034a06bc487821f13761e14523421f954e06940d5839102e20dac4dd83230ca60cc45a48c4f148e1b9c3ff80fd221a30d402b821e86631c9488a839d1351092e43f86a303ae0ebc21e824b06460d9c0d283d90aa23d8419889e912b10f661b381af034a0e440b8843d04960c8c1b580a51ec2221489d80fd221a336c02b8919122e22fc374821f83f2087a1b3c43d04960c8c1b583670aa20cc41ec828108d60f04392833f073a1afa1ecc331087a092c19183670aa20dac7b089d714d60f641c5839324262a221ecc16f1d72154c0fc805f06ca260c55888430dce1d3c8d1821e866310f4198824a86cf272c052843d049644ec4b283d8843f43ac1b38647043d11ae23580a492cb1c94191913b23523ae235fce9113ae2ac45598aa10b0212f21ecc89b14d6207455843af90fe0ebc1ec81af034a1afc51e83230aa2240235fc7ff0d6306944f342c3835e0b0a2a8c0fd221a018c03691b302c90f661d7887f07b202d487b827888d70a041e4427384e63d221ecc1ab035e21aa1d7c87f0d46075c4b289d1075e2a6a198c3230e761a641988652875f1ac47b08eb90ffe1ac44eb8f61131202b41d7855115622acc1b4839324e2212c3ad883b0826190c1ec8aef0a3e2a821ecc67f064605b424e80e302023e3c0b5817d2786440402b81f50d7e0f6423549d195361ffc4e5c9d70376226a4d6c16d093a4b9406889ab994205aa4b2c87f03ae02d414790f70f150a3e2ce828e9183250c0db89d88f1737944a0428f9e66226a10fc83910821ec43c5828f21b6087a25ec16f086642d4425883b202a12f471b48879d0625922a8c5570aa2274243fc1d710fe304c0d88aa690ff075c43f88c10362221a4d1ca430a3e28da4acca3d22f22942443c0b5110e38944a3c1c5113523060eb887f036221fc43a8887837a275a43fca93110e02d445c8e2510fd22e60d788f4910f2a4c43a887f834a28c243ad2e110e921de93d86de90eb295c3ff8ab68d472d7c2d2c5a503ae29d40d2925f1415089e71e853701fa05cc191836b072e0a4c4a38221200501368fd804d044d16965af81d712e627fc2d292e1035606dc4e54251a5c21e6a0ebc25103ae1a8c43a8b5f0e5a2dd41cd8e1f05021e5c5c58513170921d612881d70d462d7c5ba88751572282a43ac1bb11991a8e0eb86a316be38ac4b992e1036e282a351c1d70d4515e67b981290b360ea48da8fe30dde05d418b87351dc60ca43008edf24ca4eb42bc91aa89f7166c0ba84fa8f5f2c7c5da90eb1789075e0eb8ad489d7212c42791710e9a13aa339cf2122d10cbe0ba925b06f2134471991b523be47fc76d818306a63e9c3f99060856b4e2c45c8e6d1fa9080e1b6859b242e3b8c39a8f250b360ea437781751f5e080c8e6420b9e764e64677403d807a45820ebc1d7041626ac0eb820b2392082c0eb82510b360ea485f92748417075c12882b50ce6267c339832f0416374a197c6731272374a15ac2b50ce6075a15ac1d70b360ea40ba8fe31ee646d45ae9233056a052c7fa83751b2d0ad605a90551b2d075e128832f03ae0ad41cd8e1f05022c5c3cb8b010a262bea15ac72d056a160a34fc82d17a1160e60985131819075e128832f03ae14860dd88ac856706ec47a41d783ae2ae458b8b0111860c8c71a41d783ae28c4193913b0ffe3c1c1598c050a42160c3c68c208b0744ec29087ff23aa30120ebc583146a21ec3d780a503ae28b450d882d109e1d3434f923b14511a7e0eb8a1b105a213c3a686610126144c8058a2b0d3e289a3d7ce1513e1160e07e8ea10a620dd41938f0710ea42fa197c251135a0cbc2c18b7d0f5e24b43d78a510b061ebc1cd836b064a0f041408661216a213c3ca88770a36291a43bc36b07360c941e0826f072617bc04688579e9227723d7c5830f5e43dc43f47afa1ee27fc3d7885721ee0e6c1928b59216a212c41d88768b07267c4ff92e114610cbe4d68251065e1c943118251135a0cbc2c18251135a0cbc4ff88c10ae6221a460c251135a4f1c19748b394e2267a197c8b31182))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8744cb8c428b4b07c412181d7225a2e1410e85a517d22f647b88be68b4b09c41ab830d094631344cb8c328a3f01c434d851f0a262d2228fc07103e2090c0eb869b0a260a6410e851f17de3d945f6451f84e20c349268b6d1612314a14cc2430d362e2a10ec24303ae07c489a8e6901c6015c56c81f904e20d5c186821d16da0adc3df86810f12461494441f1848638cc99a83a1064214c40f8833705323cfa121c46d1fca027c298853d025e04a40748fed0f26004a103c93d097e2822038c243040e21c403880870b3a147c0dd81bd11fa4ea4478805f0c02129c32d91111b55147e121820710e201c451c888110ea43c428f4207840e0ebe3808798840f090c103887100e2290c0dd88fd00be243436093a908660ebc48589df0c8e42321d7c2070486290c0dd81bd0c0223c2103c2430b4a090c1d784eb040e124443d89f11c2a2802275c4d70f310ebe359824380e2090c7f18701012e0ebc27581bd0b3a15e4606458383f20e2c15344eb94860ebe1218fe3012e1c04038859d075e06f4289857918250ebe12187011425090e03882430b0606f41d784eb0ce62c5c620467397fa30248b484d7011a17fc5b844eb981e2c5c62243af8b0606f412180710d8207cc6258c2f0ce616841d7857d08662e1485a866109d519ce0b781f317462cbc02f867316e217fc3ce808d22d62f32339c3611fca316c08c8bcd052220b437c884b06161d6c40c45838486290a25ec27109470c343b7424380e21b040f98243037a128c58b857f0a26160c339868b075e1804627910b097a2c42345cb17186919ce58b8b4d186e442c3008c528b0707cc1d781d6897739dc5c044a38a26307c37485810976128c8b58143011a2ffc2ff8b72894707cc251816f0b061a2c598867316151a2e94b858102de42943ac8763108e1c4c93886a70b021ba460a874909523d6a2c1cbcb165a160c5b744bb83e6128c0b784d717fe2cc402f90a508661d643af87f90fb612ec40544a383ae135c5d2424384862c5c47643af9fca027c13f812f0252033482986868487090c2518243075d18464f9867313ed0d961af8a0514522874138830d1df9090e26b88ec80e307cc038824302de06ec0de861121761a6443888d711e223941b286010522242c37390bb11ca3f8c04687351b7e022c137921d0cbe1a2c464469980e2090c0dd86110e02144c4874611848606ec03889090b4b06f40dd816f03e6144c4878143162e135c4708491116e234c462858394f23732121c2431485147e3008a448487081c0388242881f21e40e28a10848722140e28a3080e301c457d8207962e1e62038c207037a01c43808c0d037a090a038c071081e081c0de8b750afe075c60f83930cc21c54425883b25e1081e51880710a3e45ac85d82068a3f103c03881f306fe075c42d8175075e1bbc7f18f73075204640948a0b070a24bc56c8291061a0ee43de87a905de1a9c7d384fb8fe61dda207c071081e06f427d851f0286160a28fc57f03ae05bc5ba851f22ce0e0460f86610b4a1c5228fcc1f16ea05bc28f85a590962cd453c8bd08a3f1a7c9c3440f80e2103c27dcf730e0204a427d440f80e2103c251d16b040f02345188a510712081c4278795141624bc3308856881f01c41d7ca3103ae2dac528820710a61f041d783d3925e282a1d7c35724b20ee2103d0b5141501c626b8fe5013e25947368071134606f456f851f17ed07ce147820703e60ebc05a8b0113fe365c63883d3038a128a1e9c28f040e07cc1d780b5160227fc6cb8c7107a50ebe6cb8c7105420d9c52b859d075e2c04207899c8947144c4cc440f838607141e9c51310cd081e0f985a513fe0f4c4a081f30b4a27fc1508367051e081c4348848840f07cc2d289ff051e267c15081f306ce3f942d280b51f961dd4236853113fe411c3fe828f0b3a36c41ba8c71250606240208043040e1d0420784a301964ec2251c0430082277435f8e5d2745103e32d8ce3094635544ad8e0e840f0a841b3846d0a621ff46d88375031231c404f83a50a0a4a3c1238e9904da4bb410380cb161a103a038c0710c9516960f9828f25c208266d893c883e70a8410485a503ae3f94097832703e6259430842438a26304a0f9c59d0412169415081d703e60c9c7f28129025e11b429f8c5b013e1ff41d2916702ea0a3c3a0816d020203c410282430dba3094821908a8cff428451e41f3864e3f94097846d0a62316c04f87fd0d324a3c1238e9923ee07cc72a45a5a4be0f4c147857193ae06f454942d199ae404c74f808884130a3c1e982a10ae244ec63887ff05a221843cb82090b4a224c10f42098ffe44348f9928b01fa0c9c33f82090ea50b4671e8531064e0a840eb83a505a2389a449c51314d22a8c40e889490c32a2c0e288928f2f15c42d087ff22760a3c1e9859d0e82196c2538e0f10c244422b8c7970ae121d60dd81c514551ee6080816c8ae30a3c1508ab703ae0e948b388748923124444481bd11f112460dd81c514690a3e15087b906ce12443dc828f06d615c450c8b0118e2146c18d49f5908e24964168ad88ae315c43dc8858851f0a843dc836706d60a3c192910e851f1ee41e9828e8f730a8419187b90736075c8b390f30f2e21d471e853105a2471a43acb01118606ec289890890e327d40dd88ba8f7321c43cb82a121e6087c1e987b890e3) (ReplayFast.packedGroup 6 0x33745ab4165848607c40b28c1e83e30b8408b8555010a01c493783ad06ba07c40eb8357105a212c42981bd10761f0437e83650c8e27e21b2c36513e50d5e18681bd13fa28fc4cb8a0e83e301c49378243127507868b4809b012e3a243954117822e081c56c414d98b62b6208bc071010a07840a681f1022e169492484bb1661045e0de807124de27dc5788611022d07c60f0814d0b0207c41c7807106ae05bc0de84bd094629e442587130d4e481c62792491825128e25c84d1162e459c256930d09462dda268c6a116e512f6578816518250d5e0f0807124de0d5c28f9249145a12ee8b384ad261a128e19a907a86af07840a681f100e20c341ab8e63022d0d5e93782ee822f49bc0ba8a09022e2832177caf1148d07c6038926f03e6075c5788a15177e49240de8ba4829b01c40f0814d24de05d45258a53022f16648b38133095a14247ad930d0dda15bc19a81170a990786042807124de078412281d705de20b4425884f0e9a0d5c0f881bd0946119c59644a3873639dc5a084678cc212341d7c57d13d907c64fd924903e227c21abc07124de07841c5824503ae0a44177882d10961ba491e816f06be12f4518839b1cee293a177c07105de05360de8c1f07360532177d26f14a107860f082431416078441681bd0486212c41d808516ea0e6c73b87b70975090e1ab8291105a21343d5884b0eb61ab41c78071010a11b47f2809f048614f408c812f10060bbc185816502da4994071820500aa015c56e89e10aa60d840be435783e6075c1218165142e06f45d44207864226920f0c07103c22e5c92490e916f206f450741e1848629440b281bd183d059613f8e20829b39dc62c408583e601c40f0814d02ca2fac103912d00e202140eb814d02ca31441c98e9524e2212c5a48a7902de291a103c07102ca05340428b8a82cb0bb424e8164829b0d5c0f98071010a075c0f0814d06c644b4103846700e21bd40f981e10a322f5c1d781bd06522f42233c071225a07cc04281e1029a075c1b183570946081c0b78555105a212c41d8a791c6e1bf434086430e3a119a103c4e90aaa081c425883b0dfa1bec32186810e3a146451b44a380e244b40f9808503c205340eb836306ae128c55f8555109620ec71b86fd0d02190c38e851916f5128e2748555040e212c41d86fd0df6190c340871d0a32280a1abc1f300e207845f9807103e607840a68357010a075c2518b5707160a440b783630aaa1b9c0fc87b1107238dc37e86810c861c7428c8c2a894744b4528435780e202145ca41e18ada38cc8b59335026214f404b8dd1096207840098e89246107c61ab84a3037a24ba08bc617022d05968b39169067e37da0a6c07102ca07c404281d7225a13440a684eb216a212c28f816f0b4a29e45f68b1717a516965a58b17166d147e5198b17149113ae6288b17183d05360f9814d0f0e316485a88530f823bf418681bd14451346038808502ca07c40eb912d09a22fc4416884b149e05bc53c8b5489a3059462c43af893a11a48be816b00ce39b20f8c08517250596038808503ae44b492481f102ca0bb474a8b8b17d6304c1c58357061a31449388853037a1f044978efc85db12b43ec416580e202140eb912d02ca0bb428c8bd685db0bb459a8519144e2fec0b7879c85db0bb41d744678a322cea1d7c1bd13f10bb61ab8271094624ea124c357094505960388085225a05945ba41f18d2e1c741eb849d0bce193c2334165837a282a042c46d1fca259429d812f02523902038c071010a1c04124932b02ca07c418b8c4905da0ebc28f88f0875f071448442ed91fa07145fe4299861a265a124c29900e2021499590bb03e2090c0eb8f7302523f8c3c080fb0752166c8da80e9257a09246248c0d15b20c344cb8b44853301c4042816503e230ba124c071048607c4563421da49a2b620f8c3af0109059689680e10c89021614c824900e2021410e81f10eca059214cc21d1895092610e81f1121105960e28b711c2a2cba042c21d00e203840f884d7160207cc0428f1d0492134414c836302ca0bb427585a5105a212c41d933c8b4b43c4591451fa1e21992275c0e115e513460f8821d00e207cc0428c4885db07c410e807101c207cc042824909ae2c0445d88fd1216277c41c884702ca3be214cc8d716322ec48788bba849324346268b4721e230ca042c0e1010908760f88249053213ac10e8513160201c48b49167066a4074299808d02862c5c94b81d70b023d6c3538713109620ec63e81f305da07145bb937b24490bb646785ff1205087603881f1053229743e1416582620c8410e80fb02c90a660f880710aea03843cc916922ce48cc19a8189257200fc0998b171ce2439c14187551a91064e33088cc81c3491c070812926fa39b2070c3a52672066407784d10a760382042c3a502ea1bb489a91771cd2428c1be8085040a064a124c1f10f322c5c57481c5116108767198131271d07c610e8b4500e20874124824303ae44b41af81f11896030414c89df18910a6678e933d186107c60f8821d0c023032124c243170908760f880710486075c34d8513053208746288f65189d087634d8601182507c603881f10486075c896869b06ae2dac28f821d168e2c3c5a18b3d164642d435685ff05220c34251884d04920bb210ec1f10486075c896869b0b4a2f8c5c18c2d061a)) (q (ReplayFast.packedGroup 6 0xa045368077047e263c0fb87a48c5301c44964611897601c430891391385184630880710a2618a403889c28c5349244da461180e221222fac0711b210a3e25d80710b3a1e6c4e6828f06cd179e0d588c08aff44e425d428f851e0afe03b82be834b0d9c03981a5124515c6046932312be26644b782a31371155e4d081b1128512ee03884db12a11236038894088cf29b439343af9376267c4e281f115b10d864cd81bd1251092e49081bd12d501ce1b381d7126d01c603881a5005a15bc140836d06520f041a0807300ee08fc321838115a64db425d909900e22ac42098839108e16949388ab280e700b42b7828126da0db484c8071034a2acc2b7802d05020db484c832907824db456984bb00e206942d283af0d0e038c2bf83810aae1c54039884b05420d841258fdc875f15bc016828126da0db484c8071034a0ca41e0833f0ae21a1c0718ab300e715bc016828126da0db484c84bb0b4a15fc19483c1070201c42ab8715109601cc1b0c83b0eb60da4209817d0c86015c8064073805a15bc140836d21321234038855726da15fc19483c107022b4c25d85a50e2a213c3a6884b0eb62a740398a81075e02341b08aa908ce03322d2c98914e9160e2fa92150d4915be2b78ae48af32dd460f85ff180515c61b98e9088cf015c037806508ce05f22b7c1bd00e1119e0718466891b122424680d300ee2a6a2a9c66116e913e638c93ba855f3f8c7b990b10136025c0948e6d21a611dc015823c843f2e3460341838d764eec15740b7989a30c42ff8b8680e729dc54e85ff156901c6016807100e600b4038836d05024db4194910f2132275c1e0833f016e282c528818322f228f20c1c36d06520a041e0834100ee26b480682391346424c4bb8084816f087c74888c280e70a043c28329102e0d0427c407195ca01c4016807306f2060c0718e8d0f0a41b405b81b10aa62ac45508c7d0d06144c41f8aa70f420adc4038ad88aa706c453f451f87e642ca038ca3100e202de01680b713cd045e08b8e408a1341144f244fb8ab6439227cc281145d0f7e00383de88fb31c423e44eb86de2862110c0010441092e274824a86cf0a841b3421f8542087a26dc15113fd12be376864c88b7116c25744d18a6236621efc00b0c510f7624f90cc8037006c654402d805a06941ee402d87be00b426689e682cb38b4009402d82ca00b426881af117d1346016816509a20f7c3fd836f065243dc8878b3f16ae45e458944d1805a286c0b2c165005b0f7401681af11590b0e16189ca897f00a40b644bd935605b2016c3df097a0dbc87b802d0ff60ca488784bf18962a846179179170912fe25e83df065243dc25f836f221e1fec01681f30a26134437484db02e20e54275835f09f2201c56c8291160a31f441c87b103f22b2a27cc3df21ee30d48bc8b8a89d707cc35191791769136e0f9802d07be12f43fd836f0652443c25f851309a21604374816d01f603bc07190f70cb63c7453f866315622a6c53a898306be4cbc403864703f20e4c41c806315b2211c73a829121ca1c4c29985310f620b944438cba89a32acc6288bc718b22e540b8880706be1b9c63e81f907223bfc56c44bf87be0ca487b8ad3226a39a428292fb019605ac09b8043084e2bb225ec6b107b912ee194910e896323c40d78a8c87bf0f7c57244a391722a4a24cc32102d5120e07f8e6b1f3600940318467a366059a1efc1b107bb00b45304365a5f644d21abc3210e15001691586a900090bbe22f84de853b06c44a3425f82d6090e06b811482cb00b4535414d825612c208bc179048501c60d88570805b0534038802d02ca167425384950e6a35f2038c14d0752166c016807104be4b4408b425f829a01c412f80ff253e452401282ee84bf01c40a6913102ca00b42ce84a706ca01c40f9835706fe053458084670146028474483a90dde05d40b6916d236e0f7c1ee825f00260a747cf42ef89c60bbc9078fa688cf00b443e435780e200b40a681650b3a129c24a835686cb3f8c0a64357875244c434b92d30e5e2c0419b808b0ee248643f28f9f09b617a4905895902c6138a177d20f09f1090e2b6854d086e39020f8c291061a1be20a6c02d00e216740b2814d21d213343a081f1094e090c0e28b348487196c12184991c1e0714170c6471839090e0e28c0283e30534038914900ae43a40b2802d2222240484889b082cb01c499d814d93ce00b42904117805a49da042c10307ca138a016c0851fc6025c3fe807103c249bc0f9859d005a3dcc09483a90b3646d485d8fe30dde05d42bc9265022e0dfc27d91b6822f1cbc0458faf0c6e4862016c0851ee63f8c04b8e6d0752166c8da80711d1204a466483e5005a3a249328c9109c502160a68165022e021403881e124de081c5ed8b2519ba287a0a6c14d022e0594042820717be3374594414d822e05340b2808500e21bd49378207144a219441c8847097d05360a6816580e20784042811702ca07c40eb926f04860b845a4838f0b0230d48758839108e3a5438a42e182de2d3461b8583171d090e4fb8897141107c60b2807124de0bbc0de84bc82cb045c0b281d703e220b4425883b109e1d341c78291010a01c4937824305c243ac2338b1285c3045c37381d706c601c493780851076090c0b7874716fe07e459f4243890628f20f8c117010a01c49378a51187e) (ReplayFast.packedGroup 6 0x168c19784db1c3207cc5d4832f07b60ad412885a30a2e4884606896717a107b60d780b7085211d42078b010a3611d40eb8363081e0e6c2f7836703da15d410593450a7608c44b98b010aaa168c85a884b10761bec340851909ba0f5c4d341ed846225cc2f785a303da21aa23ac5ef1cf910a6214825107b60ad405b8b750b42075c2d183930cc249c4425883b18fa02d4056859d0dea1d047088c0d139e2572214c2510b460f6c25d82b503ae06bc05b809f085225aa1edca71065f06bc4cf42b58ca206be0d789e68553168c0388884835f0aa42d18071005a02945808e8d1c3206bc26182b5011a144c57985a307b617fc5c241af88ea06bc2d1802d1d1a0cbc55044758b4600b4746807112120cbe2d1802d00e22152154ca310b4601c401680a516023a3415491b9065d0aa62d1802d1c3211d47468071014a2c042b78093055111d62d1807111e902de2518491149e07044e180b10b4600b47468e19014a2c0460e847509620ad40468513016a168c05b44b1835e2ac2248c4a30382124425885e7125912c624884a3016212c44a98f8a8923128c2488a310382267c05880b50b4616740168e8d1c3202947ce8b01065e130c05684a70ade02e42a9828b1bcd15be05a85a30af113ae19a81988987168c8dc802c8947279c25184c30bde245a261cc1d09470adc251895309620adc73e44a3856e23d2248c0b518b2128c0d781c1016202d42618491126218044ed44c3894609440d781c1016202d425889531289128e05a84c30946130c05a82b713d5130e05a891b111223e4258886f0356254c44f44b18b463ba401644a3984217bc529449d83fe0dcc31d92d70471123e578897e84ff1cec13f448d86de3c7a23ac5a3271a00b2236c94108d32bc44dd4437861a13ea182c131060910a64cd90b5130e212c2478998881f2c5c275420b873615d41b78e7b1fae201410541e38b46078a1edc0b518950c5e2d1807104050a7605a8a5084a302d460f4231816a2712101c919016b02d437785a3046207cc10181750b360ea40eb8f731fc620043fe91250f7641e4052814b064e10a488342038462080c2d1859d053a01c412884ba853b080c14e84a2846302d411883170ffa075a18bc5a3046201c405a83170362070c49b43178b4608c403880b5040629ec0d58978846302d410185a3062e08c41ed802d10be168c05a8203062e08c41ed802d11a607044bc43db816a075c1d4859b1c3202941bc91b909b62c04780851312f908c605a820304610c5e20781bd0376234a118c23111a606bc53d42318362071444740b5816a080c10482030b4615bc05a88730406168c2b782b3040602d451841d98122076205ac5a3016a0c5c03884bb00ea070c37282b71c3210dc2cd846d1ee6027c7f1823101ae00a44dd86bb25ce366c1ed9165267d10de05a81b10386168c2468317816a10dc18b8e6484ef09dc5354437853a02d615085a3016a01c425d80750aea11d42cb86bb086e11a4995846d1ee63f8c9738e190dca04f46cd8eb507b6281a21bc6bb0b2e05cc37784ad1d5e141c21a8437277e4b6c745861320ea1d5a23ac5a3016a12ec03882030b3a11a4999899c88d3168c05a8071040619421cec49d08d102d610185a3073a165c05280b5005a295c1d4932b1ee63f8c8da814308ea04f495c84b1095a4d1a258c5a3005a3b5c43188f1115223821cec203073a0c5c459447591ee07044d0439d84062c042d18a57005a3a34197c51309610c5e1d4859b05421bbc2d1802d23720cba15bc5a30afd02d62d180b5014a00b2125c5a3013e12ec12589710dca050c07182b712d1080e39a85a3062e12ec87b84c304050c5e101932d08ea0c5c26d81b703820e7444243178b4600b423a831710b111d610185a30e6a1f9c0168e7c873b3f8c2ba92e91ee5080e1018f6113dd080e1ce861108ea0e7430881d70542080a308c6290bde184473e46299d2e1846840839d873a0c5c1ce85a3005a24b40dd886b013e3d844dd45f58b4600b44e145ef8b4617ba1cec735073a168c2fa836f078e17bc14345f58b4600b474b45efa1ee12ea1ecc17107b1179e0d781bb0c02275a2b8c2911315154693188e283b3025446740599d4a28f402c8b3e830b3d540ec818488cf0e6c82f422582ea17bc77d822524a90b161d582c484ff0e6413f8466898709fc6df83991d2e119e73983c906720c7c26143af8bce33f4460438f99ae090a0cac40320d200fc0ca431b9cda065a178c403055700fc06642a98a262dc2095c12b1fa1086e219821b0fae22320f1c51b013f01c404f81d7130212ec2a881f2813f12ec038809f03c64ccc18d41e3813e1ff42fa809f0752166c37784e9097601c44cf8513136a15b48e59065086a1cd47d7409f813e12ec28990f709d201c415481e31fc90aa604f84bb0a26174419a8e1921ee15f427480710ae206540f1c119136a259c1d7409f8bea18441b186f50dce15f425d80710c5205bc28982a91fca046404f83a5133e27144da827f027e263c148838f105a1ab4178884b03c621143a3413f88ce09fc236853d0a623f944b29335144204ec09f833919920f9457b8e6708dd0aa630885f50c5202b40b783630aaa1b9c15084bb00e2267c4e289730cc20e4c85a884b10764f4437d86430c6e25843ce923d131e0aa415582a5063e367c6e7463786da))) (q (q (ReplayFast.packedGroup 6 0x6b47d486f509d2063c0a68919049e027a0a6c0ff029a3b820c7c65b22224a2c79b91f31b66063c6e0814f064205b20a6c3210299071603881ad00e201840e281d7038e23320ebc7291231071e0e28909210e01820e2c02d1f5224420b4c635154905360a6935702d107062ad86830882110c781923880e301c453a8071038206bc03081710b1207141b784cd222e2e545c284ab0e7e0c7497e8ad9220a0494356838d0ece1da480a874b08f613f20e2cb7500e329840e081af00c21b9c0b8808f072201c41b791170e7e0ca418e81c515b20a441c68767247a498c5ab41c586de0c7419980e3222e13341c8808f0b1205c41068e191b72102c0b5811903221d9c56c81c524c6312a0e2c29110761fac3cf836309561a0c2ad90152472133c15d843f07a101c60e0808f035e018437a8fa9038a1d5414481c72292307c59a81a50cb601c460141c78eaa307c59a8c0d034a07e43418c79180507167468e19183e3034601855b0571070644d88cd02e206bc030836311ea0dbc88b873f06520c740e089190326027c0fc87a511cd07061b7831d222e13342c48e19121212ac0b5811903820f642a841c187b224120d8c02d1221018603081b10382070e0d68ab08383245c0d8c1b114ea06ec7d48b950dd20df4835805721d21ce48778643170a12ac9cb85b316fe06f62448559238506ee0168b9083630df403083ad036241ac0dd81bd0e1e070413a873921de08d42938ca30156262497e8db4838306ec44d41bd80c206c40dd8fa9156506ee1be906b00ae43a40b88589035a06ec374873921de190c9cb85b30912242448084ab232906ee89a837d20d61bb41d6817303761ce462e90ef1f520b120ddc37d074624620d8c02d00c22aac05bc02d035a244204fd2631169018605b81b1035e027c5c98061016e06c40d7809f06de06ec18e8ab10cc207648828bf0836302dc0528b93016e029455881b100c202dc05284cd06de023c0dd831d18921984882919717c106ee05b81b78e7e06ba0d8c0b7014a245a0d7c02d160506ae0168c46816f018405b81a59c321d54144813f8e1e02ac05685531b6a29bc448870f015a23140c99108816f01840398c1d152639a4874913501de1ce48778229046a190c62e805722ee0df4376870f054205cc05b85270d1a328c05a80ab14de0c840b280690eaa154c6da40b78dd223c447784ab0ab216cc24491c2816b4184949409f8e7a44cc797406180c2027c03080a59dd2253a04fc7fb18b10186016806100e631b460f4073805a305a038c2e11e6e36ca030cc191f523082016c061037a01c40e1802d125901c604f85a300e212ec0168061038606c497080a500e6123c49b40a580e2027c0168061038606c423680b70b4601c425d809f005a01840e1813f034a02944c389ba814b168c03884bb0aea386403a80a50b02027c0168061038625bc4d9895f0b3202d20d2c0a500e200b403081c3075a168c63e8683107220fc42387a1216a092a09fc02d038e018205bc5a300e212ec2ba8e1900ea0adc0528581013e00b403081c3075a155c4de896315e216644ba80b5993e023415140a5813e168c03884bb005a01840e181b1037a02d44988945137e0adc97086e5130e050c4e3898501c626e44c98b9f09f5027e2d18071005a01840e181b1013e2502038c0611cca00b603081c5037a0aa403081c50b4601c401681b1014a46e444d40a580c207142d18071037a069444280b70b4601c403081c5016a11cc01680a5121e15f41d6859d1d1a496c70c813f092a02b425381930e8249c4734884f00d21d347368dc50a2613c447e843308fd069603081c5062d04fe2d18071005a01840e280b50b3a386424a80ad094e064c70840b780c207142d18071005a029448781b1075a16744098e8d0a262252030c061027e06ec2d180b7036e06ac04f846880c302dc0db81bb12e606ac0dd813f016e06dc2d1809f00c226ec0a181c102f606940b790b51096263c53c896080c302dc0db81bb12e604fc0d781ab0efe0a041cd836d07821b5453685a3097601dc0e081bb016e06dc0bd81a506ce01841b486e702de0e4c85a884b1076104c63e8643256a08fc90281f722ca1d1c7a58570835706ec0d580b6835f06ec0d780b6838302d40dd80b7036e27120ddc5a300e204fe29080b680c302dc09f866b036e05ec2d1806103762bc404f836104fe26f20ddc59d0f3643d41d74061816e04fc33581b7035606ec0e085f50736168c0db809f06ce12ec37683710ae61cec4d783cb00c2446c38483c50b8a1b2c112894c8383168c25d8ad1138506ee05b813f035f05ec10441ab82f63a5a09fc0b7027e168c0d581bb00e2180448b41ab8b4601c40bd82c2827f02dc2d18071056502de05b81af038207b40d58231027e285c2d184bb057e07ca09fc2310356075c0f18af1148e168c28b829d24422b6405a85a309761bd409f8a4283c712140ebc2310356168c1018af1013e24a20d5c5a3125a06ac11881e303ae0a3a0f1ca0b125a08c4128829d03c60d8c26d83670aaa168c85a884b107631f437d8681148e119c1058a4284a31214496423192da24b2105c56d0fb9080e13c891c83db28c40e0c1af03da082c2f785a308ea254426d81c11c3207cc46d84db0bde103c58081c10b46145c10192211212123456c420b83da0ad41ed8af11826) (ReplayFast.packedGroup 6 0xe7c3f48fa90ad605047b781c7051a073c770906b01f603bc19b816500aa02340e981d719660a340c2807107122c140ec8dcb1bba3694663820f035a29520ecc1ad04ed075e146865b222222c429781f683a723d46598c1d0126074c3538303023207a20e9cc1d03b2024a0e7c321073e47cc78a91f504c6397c72e86a503ae1b720e3c03d073e3d0c146916e825704ac19081bb81fe05b2095c1af0e720c843f4856b007a13a40b981cf1c32491c095828d034a3c140b6816b026a32843f890cf0e4a00c40e941a586423ea40d281e303760ce4835412b835e073c70c81c70e721c94190803d073e1fa424d812b040a01ac7e4906b011a0cdc14680bf03ef22bc44581f70407212c41d8c7d121107de484822b17e9078e190839f04c609a472f8e5d1f221a9436f81d785fa05aa0e7c1c70b0e06bc190803d0fd23ea42b584e902e605047b781d71dc241ac07d80ef066e0cf40b285bb051a073c04687f1115a07dc05f41d9983a078c41a81d9109507de39c8725073e12242d3854d095219e4181811903d22c140d68a9b05b229aa0f4cc1d03c61f543b381d99076489463e90eb165d073e1cf805504c609a431e81ce83af06bc2b5803d064205047b78739038e161c392839f0fd20a348fa865f03ae07641c48715109620ec0d6898283b3076460e836303c620cc2ad8c0c83c72a2c8788a6683b3307495b8c7d1072211c8898a9283af161c47a83890e2a212c41d88ab18fa245a0e3c1af1f52071a0e9c5a712aa3ecc33c93cf096d071e3f481c59162307c0dec1ad14c506ee95c80ef02d906961cf81e91f2a16ea095d2471d1e059429d80ef025501c662c8071116206b4049414d86a6418414f8e5f1ca904fe2968edc818323e454a91b901c2024e59c90f1180d01c644f8991153d018641c8e230d7900f601e913d00c22d7c01e913d00c201c4785836f223e0e5c0498a7f014b498c5cd4071807a15ac89e8061012601c457f81c50e4a236c70a8b1e80e3024c038803d227a0184052813f1c3203040a68a7b270229f20a6c1ad24c62e6209fc0a5012601c401e913d00c204fc39481ad1c2a299209fd13d162a1e340d28ba081830c840a0803c814b00f489e806111b5024e01e8fa9227a01845e34071807a3ea489e806100e23c2c1b7911f072e02945e48a8124c62e72038c071007a3ea42b5913d00c2024c9bb8aff038a2f248e28b20812701c401e8fa90ad644f4030809306f21d840a68e1701820de42b581730dda1ce421090ef045202d2049c09300e200f4030913d0eaa0a2409f818f835a29fa0a6c321028338b43e340c1950206b45d540b78e7231ba049c071007a3ea489e8061150606b45d64071807a3ea489e806111ba237c87493770e7239a437488d7111e43bc9cb85b300ae12ac32181bd11a900f60dd802d00c200f455c8bc0809b00b462a403d807a013403883270ffe44347838e3d00ae14c42a7917f012602dc06081410d02464465e414186ba09d40eb8729038e03f68d886fa818300b43ff814d183502de01688f3122a23fc45e87290281024e01687ff2276244c61c8b5123aa315a038c06103250136030803d032606c41ba87ff030e013404981ad00e1024e0168bcf1522300460581250b1212ac1ec404da27602da01ec061007a064c1138450807b00b4030804d1c6642ec01e85310d4e38f45d3838501250136016806103260dd407e81d320620ddc34080b7009a03043ff818f035a2a649c08aae831f00b4030819303a60dd407e90310d020ddc05b804d018238f42a787ff1522306c15c8c00818300b44798915120e0d74394855b01821bea026c37501fa0c84149900302e63fd488687ff009902de0168aad016e063a0c9c02d1781024e01688d91786161c04986610e2e213c3ca874d04e648ec5d98b1c831f00b460c913b174d02de0d6891280c30a8403081af0fd23c2c2b5818f016e2bfc7d481c50e4a1d540f180ff16e22e241248b64816f063c0d7856b00c21fa405b8aff1f521c9463e8c111071063e0d7856b00c23c2c3f484e9031e07640c981f715fe1c943aa81e301fe312c1248be483ef064c0ec8061016e06bc2b58f0b0fd22bfc39287550439064e03081af1e16064c0f180ff1819064e0d7856b00c22bfc39281d909d202dc0c78f0b0b2a31f441c8847166a14540c98e8f17f1064e056875505121bd432d821f103a191c47c81931bd107ce7e6819903db0cd480e41e38ad6165477093911c2d076603081af054207120ebc02d1876473c5a9403d9c6614c4190916b02620e8401e41c7805a2f7440e8b26807b0c14181803d066e3ce40c440b780c20a8405b81c70fd23c2c2b5937715fe3ea40e28b6916ee1c945cb87550491071e0168b91016f02dc03082a1035e1fa4785856b26ee2bfc7d48725183a09d40e28c590492385459541c59f7615ac57f8f0b0b2a0de43e387611d1a496c03481c5001e04bc18d91ff007e05ac36c828b08c9071670c84a4831f3dcc09483a91fc61bbc2b5859502e642f47f591490b8d053660091d5166502de0168061016e233c9bb88ca816f02dc0d8856b00c21fa49bb8aff1f5223a45b087250492246a05bc06103623c2c9bb88f6813f1ca4559406180c22982038c02d1555018603881ad119a018403880b7035a3ea40eb81c500c201c405b8e8d075a0a243aa80ff1dc2)) (q (ReplayFast.packedGroup 6 0x2f145c9879d040e2fc20e0c3890dd205bc1ac820d0e5207040e1929114ea228485a884b10a620ec91e87c11c6e0a941dc41c38e52070c53a8b7f040e07ac5b341c38e520e240b781f9054e2bd20e0ca7f040e4a445cd81bb83d62ed20b4c1691601063e834840324d2059a0b4c9e702d24a44956416993ce05a49bb81650dd2063a0d2c697210a48620c7d377031e068c535418f8e7216cc25084890ad24ddc0e5837b1d02190c0d18a9715422a6c0b78561043505a64f38123160e1134103816f0b0e05a40c787250e522bfc94c8c3d17262fc42a787d11891063e57a8b050ac6161c374844d040e16540b7818f16ce2afc186829103e2212c4278433241204643da874d170a3f3427a8e3b011a1224240418f8b2a198485a884b109e20ec3a68c7d09162bbc6d38afa82d3161c226859502de2f145da8b9b16be158c33084330fc21de45d78da7177105960d18ab282474ab44f340fd8abe1b9c2c48171086642d4425884f10a21ed43a6876d01f9048601f8fac81fb161c6d68661012a1312075c0eb095631f441c88430ff21d3c0e0855c81832ee428a8bae813f2a840d18a42800b017404f8b3502ca05a4038809f000a2a4a038c03d160216442ba85af22d204cc8b384d724660cd407e906a800b059401e8b01018205a42c88e8f09ce15d42d787251f52027c038817117520d7c60e86e7183e0e5456c8291012230343418c7d107220fc71188470f621e843ea8835222607ec0fe812302420b9c2fe8004818303fc0604071805a01c460b4165807a2c040b485910ad616bc392805d02ca027c60e8c0321e22cd20b4c09f00e5059604f803d160215dc7d08072828300f4580916903da459a04fc03d160206bc2c8856b0b5e017404f91690266459c26b9233066a41ac80e80fda57200fc8739140813f017401e8b01035e16442b585af0e721c947ae8fa901fa3a3c273809f035a09dc0d6871b038629fc550934f15b1027e256809e81fb017401e8b01035e16442b585af0e721c940d68a6b156243c454d40e181fe450c8a48e6b13d2030692381671f9e01ac8d94093805a2d3a030c6ff035d017601e8b0124b638640d7856b1eba1f1c006800f0b2216bc8ba84a4807b497c01e81af22420174030803d01c202dc5d440718e724e5a030c05d012601c406081af0ad600f47b78fa901fa2f140d68bc70e52018457f812f01f605b414686d903d104ae41c87ae81fb017446d40c1835e00f498c805d016f063c46d4093835e1ce404981c70181024e39c90e90f8e02dc6dc407180ba2ea2030ca8114ca43c453e405d835e00f489081af1f5215ac095807115fe149c2d9853b00ba38648999129013e024c03081cf0e5203f204fc56b01fe0bbc8a44093981a14545fc405d835e01c42b58aff025600f40498f6f028206bc09580710126030402e856b15fe3ea403081d303ad01860b2809f00c1024e02e8071035e15ac6dc8aff02563ea41bc87c71d1a385c07180b7160e074c583925903c5017603881af0ad62bfc095803d01263dbc02e8141830e452419a91f3051a479202ec1af025601c404980c11f5215ac57f85b30912307c37488f5183a30346018a93166a12ac2ad82e100ba470a060c03d1cd243bc7a18a5d23e6091c14689d8812701c40d78db902563ea43e38e8d016e307c6598092816f15ac05b850507f901c60d78071018245242b580ff26063c44271853b08be16b2060c1af00e2386401e80e10e721c940958fa900c2030407ec141007a038470c81d9034903060d78fa902561c9439c803d00e2038470c809300c3018438d816512322b6455e830d035a05a2030c03d17aa308460788f90182018463e4071825606bc2b5803d00e21b540dd8f6f051a03f407f81872292138c19a91f3004a3cd430a40fd835e01c436c856b007a06ec7b7828d03d21ce4392812b1f52071407e81d783ae05040ec40fd81fa06ba0f4c03d09d216541d2900f033204bc98b887f02c610ac0128ee0837701c418581af0e721c94095856b007a4c641bc8e8d1c2e038c0dd81e38126075c0ec8ad9035a13ec55041d9840624920ddc1af0ad60de470b80e31d1a01c418587390e4a04ac7d48c5915b213ec62541a58376050656c81ad04ee0922049c1a5183901c60d7856b007a05047b787390e4a04ac7d481e901260a34038803d02da05ac07d80ef03c60e2427481d9029e197c4ee412f8b2a4a72038c4e9007a06bc09581410e721c947d4816d02d603ec07781f7025e01c20fbc14f03c741e48074093812630740f18e5b256107a60c3914922fa0cd48f98f3513a1078e4168b35135243c447040939842024c47c41d98b0e1c54425883b03ae31f410181ad1541075e0e181ba834b4ac44fa8838828306bc746856b06f2385c07187c7007a4c6439c872502563ea40b581d7034a09bc0a041a58e3604644ee865f0349075e0d78e8d01fb1ce4392812b1f52307c573836315ba157c56c8c0d0d0603f20dec47715b506960d285870e2a21343d5921f15b106ee4748751113906960b28ad9086e312a0a0c14104922b620a0c1bd11d6228c48d84fb121904ae19081bb035e04ac293853d0b660c842b5803d028238648999129051a06940b6816b19424e4c718914d08dd074e39481cf8386245a04fc09f035a24620b2c91b035a2ad20a0c1af0256149c29e8321007a) (ReplayFast.packedGroup 6 0x6a40cf82510116093c0d7826b21be3072135c1af06d62a147398ad904e2445c2b5826b18b2498c5c94271949e15a4135425198e2059451882110aca0dac5428e73105e2b64505926314a1022e0d58c0d1486445c1b58a851ce6022c625424f834e22b40d4824f00e6145465b8bf8849f047427481a7115a05440c68a8502921bd457a832507920a04561865b0c8e3472125c1bf115909266098515181908d620082bd0c264672118d13d25c200b2115c73920f508a61b79360809b08a4039873b009908a639f87391839089e7ba809701923eec4ca8128844b45a43ec80c90a663c6a0f0d26f03c240cc094421f9eea16542b592fb01f61e0464f421da4e64ee210dc5951b4d085e39f8622842b0e641b582930f160b5a109c03d0dfe2c02107c5bd23c5082e589864716fd08265ab8ca7187d07ae49a8a9a838f19fc4fc41b1a22231840d8411f823a047c54341bb9e1606ba0c9ce19103505ee0d2832a81b301bc94a40c19ffa3f1a05bc35d218d02962c98f290b59022e5c2926315b1016e0c9805b178a15a4052932914fd016e0c980a514fe16540458bbd016e15947558ba900b6236c2268f1b25222d7c84e90ed09422ed43928bc70cc22ebc3ef90b480b7016c0df8980816f022c5de8bb900b6145c4c0408b816e285c0608ba90326022c02d89811eda06cc46d40c1816e285c02d81b5130102de060808b80b626040c980a514fe022c50b856b1e162ea47ae80b71772273c06c40b78326029453f808b142e3c2c5d4805b13021bd439280b701b306fc46d40b7832615ac0528a7f0b2a31d4104408b80b626040c981b50425016e0528a7f0326036446d817b142e016c0dc8ba880b7083c05b8bb9014a29fc0dd8ba9162e2ef4255819318d20e6c06c88db02f6285c0b7855b0dea1b9c2ca85af0b66159c2448bb500b6071c0458bc70b0e447c1b68c872325071e046865f0b0a10cc82b92228377064c0528a7f01b2236c10a817b9e16001205bc0a514fe064c05b929881b3064c0528a7f0b2a03645dc80b7213903660c980a514fe165406c8a170416149a06cc55b01b22ea41ae8193014a29fc3f48b9b089a2d7c1c586e702de05ec0d2870122d22f1c04692910b161ca43308bb5216a10cc4258ae30eb620ec3da91a1065a38da06cd24f032502960528a1703462ea40c981a1249e236a016c02d01b1061e0168ac8825700b429440c1805a39245e040a5805a2f042b580a5177a16442d7873f037502960168bc1014a3ea45e340a58436260401e820b01821d7410d8981007a082c0608357014a2ea410b8b1f02e22f140958729049e2d7a095cbc50e521ba401e8bb90ab60c840e38d5b0255030601680a517522f0410d8981007a085c58f8b9b030e0df45e2872903d62ed489487830181061e35681250dd2086c4c0803d0b1205c40c385d117722ed42ac84ab08661ed43bc87670fde46243ea40a5805a2f0410d8981007a445c1b78b63178e0c740528b5e843700b410b8b1f178215ac0d481a71752236c88b836f04222f1c1ca821b0b6239cc2c88b5f177a02549318661023a2e6c6d683970ed639e43ca826f1e91086e0168bc10352084a10bc02d1782427c02e88db034e26020ddcba9037606a44c0420b805a2f041058a7f0e7e06ea105c02d178215ac05b8bb9259a1a6c6a98bae816f02dc105926f099a06ec53f420f805a1cfc5e040b7841e29fc46d80b7175213340d08a16816f02dc107c8db041e2c5c9a88ba9042b06e450b420f805a2f04580803d142e083c109c73f1751083e0dc88da841700b45e08565041629fc9668f1b05da08440d28ba8841700b45e0873f142e068c5d441bb805a2f043998bc70e722f14392856b041e31d41058b1f06ae120c3c18b9b03762ef2107c02d1782001446d420b805a2f0439c8bc51772156c2b586e70e662f1c5d481710e4a31d458f824f16be08242c885a7177a071c41c87af248601d46ba41c7908e071c4168bb517360c846ad4209805a2f045e2855b21aa16b45da87af190e1224250843310822ebc3ed844a840f00b406c8205836a067c5494203946207f60d489d6800b15ac71e8004839314e429b81c921a507ee428876d109e1d342c680950cc236b428f848683f316547a88ec11cdd07de2ef87f483e3411467341e38c0e22b40f180b10c5a075c39981f10ee21b448de8ae483e3298439985930a4e07b60d089e683c71ccc0f185b703d306e44f341e3835a29820ebc73303ae07661d3905c83af476c89f41d3866a3f120e7c26f0426085410b8da0838b00b432d90df160507062b58ea081d7158c373816f01d506960168129160505960168a4c8253059409487330b6612848768565034a0702094c7330b661284876853918da1164377844d07523dcc3b8808b198a3ebc09486b90cf63e1431f835306fe1ecc1578aee83832a9c54b8515154106960d181650e6643b42b285b3094207120b2c169038215a439c93770b6616bc24f84a10a7615ec0d281c502ca16cc24f86e903462a9c54d8aa1060e29fa0e3c7a3177107165238a370387145452141c182d2279c0e0816f06b231645e386e703462acc103844d25222dac5f98b95187e0a4413881f900be191c82841c182d2279c0e08c4f177a1ca40d18aa7040e11349488beb17160a6461a41c1834607042268a608383068c0b781c11562)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc00a87330b66427c1408cc501b1017e0f18836802b05bc00a85950502427c06c401580be09f405680151abd017e13e80ad002a05bc84f828100ee122402f8417027616cc36c842e80bf105c0b7909f00be0a0409d8da702aa08346a8815b1a12035c087811100de07546758d29088a0f4203bc27d015a05bc03b80f982c2354203bc27d015a35e413e80ad002a05bc84f805f0502032425080f900ee04ee51b81b517f101de03b86d9205e1b5c81190c5196503e60cb80f881db154c60f40eb82ae347a047c5330f9900ae103808f1461005600a909f00be0a0407c401580be05d42ca80150196032424f84a11ea2065c0cd87cb068203ac1d085091f8615940048775095a43f42578126802b165484f805f005638ec2d68015005232540768fcd03c2066200ac1fd0b661b5436786d90b2a38ec948802b02de083409d83730b6a0b74205833f052a3d443c0801502ba34146868cfb0ba63ab4761413b8b2a07f42d985ad0daa1b6439c827d1dce02b471d9291005605d40b7909f00be0a041959335074206647a881c905e604ec3c082030466039c6838ce11a0633ec2238d0884070f840738d051a16340c20e898c83fb4a44015859502de38ec10185e903fa019404b80eb1ea1080e10183f083fb05bc0fe820310b907f60b781fd040700a467f41fd8bda178c2f4802b1dce1b7c198917311f63f340f0c0c501d500ae2f8802b1e523c6a0b7c05f12a103ae19a918281b30814101408f805a06d40fe405f835e017c25085b30e4a063484f808f050203647ba9291259a2bd42998569261a05bc02d81a5181a28c460e8c130b0a03aa0b7c32702da1ee40b580d701e21e0486993da81b306bc84f827d050219bc02f81af0942427c047827d050209bc06c816f02da05ac06b9269022a434c381416f894216cc39c805b0e4a0c8457292ad03c103660d7832702d6046402f84a10b663b9c392909f0502048c5498c1f0722163404a81910cc2469a02fc28115ca023c57d8225035e09ac2ca87e9049e05bc13e808f00be2bd42ac821b0b6a036414082271fc60c6c03293db08622b2c5808ad9160e16143e4426b849e08940d18a970a2a2a9a127c225035e427c5238515146d017e948805e844b086c0d7909f13ce1cb4956421b850206bc84f81a5044a048a0f0ca4f14162b649268a4283173a9c817800f000e05ac0b38327022901de20d8d8080bf127c03b8cf500be033c28790ca81fb2dd454981e11825023e0c5810301e604140d7808f02c605a407f827d050203f40d28b7518262a4c2b290ed0642078660f926317a105a63c08fcc81fb062c0478163035e43f42c884ad1949023e0c58105035e05ac08c80ff04fa0a04106808f0912127c25081e10aca43b457a80fd02d212d487e872514c209242c7821b0cc218c2124c1a314a1086e38a885103461db46d68a0a81fb307c5ba8a930cc2162c21980fc83c315940f040fd812a30a46d6408f831604140d7856504fa43b40b580ff05023d7c78d85b3034a1c9439c8c1d011e270407e8cf50c862a4c60f8a3116ea25ec3308563106503f607e8af4811f09f41408831019e01dc04780fd9526304c60f80fd16e9062e108818b0436032c0b681af1b4e16cc29d8cb48437062c13e81af043612840b681671ebe033c1908830831708440c581af0492127c1ef4249850208440c5800b000e06bc0b6816704fa0784124423384664e7a124c321029e092495041e18fd20bb478d8cc515ea07845ba8bf91826307c4938bd084931b5487e4201869a0802108c565035d062e0d7816d031614ec27084df0bda0fb424f8f4483174354914925d02ce037c71d80cb0192150c9ed8013026a39b4256816d0b5e1c94185818b050206940fdc7330387016c5498c1f17a24b2c60941ab95d21ab456b418d8a6a189a0b2c24917f1023e5458c0716de2ffc9318bca811740647ae405f8ace47f486a404d809a015610881ae809b0134016925f115a068402a8725009a00b457a81650e6e1cf45288a4f26f643c450585d913f10156026802d031a2bd40d7913d00aa2a141088323225e44544568381073206845058ad914a2023c2c79263148e164484d8533110e02ac05684330cc207ec6db871705ca36ba02ac04d005a06bc89e8055115a06b40d08a3080ab013401681af227a128457790df00be022c02a8a472066070a02ac373094243f47a0909b0b6a14d406c832702da05ac3c8813723663c4c6fd80550d3a0b4c06490888117068c572405f809a00b40d7913d01162bd402f90a103460b8202fc65b009a00b40d7913d01160c9c0d784a1009a00b489e818d15ea017c71a8aef15ea027c16d83cf1c060ed46f5405f894212245188c1d00be10cc8a386812725022e59a81a313f101360d781ab009a022c0d388ad0352067c1088a311c92304a0d5c04d011606a40cf81ab049e3cbc0b2424f81162c04026824f04a315ac0d7424fa1c206ba0d5ca3100e6304c2b590e0809b022c0d4819f15ea1c940db8a3100e6304c638837520d6303402b81ab0dea01320d5c1a9034e22b4039819f1462427c59a856b183a0b8487588410fb606ac24484a1089e0f3c5fc41ab9eba01ca045c1a7115a06a40cf8af50116093c0b28c710a2e06aa127c73f0e4a16240b88a3100e631c484f8c0d166a12ac2ac804d0dce2032045c1a7115a) (ReplayFast.packedGroup 6 0x9ac6f14317903e377a18ac1ad02610c2620d8aee85fb125c57742fb8a3a2bba16ec51515dd0b662088aee84d710345774201801e09aa0fcc34f040104a61d68128821304240fc42d383fe3dba00ed22f00390876822821c846b017c11a421f81de087a0d2c3ad03490b0e30682c2800b02c400242cd840e1a4a154c01525090a6e86f81ae853301bc3c8428b800e4d7a142c9491295092e2e185bd0182000c32c422fa5360b92112d385189d08862f18cb0842f2bbc6978ec7247d017e0d78e3f1c5e1ccc02f86bb21fa426c77381e12032010c75486db1e4e32b20f1c41715dd017e02f81ae83631a7443b41a185a635320c1cf69095a4f4a02fc5970d761ccc22c920100be4e840f181a10b560a640c184d083431aec399805f2742078c0d08def0949017e3998def0d763d843998e3f257e0cfc19a8215068238bc86f805f042e1b6c370869d03621fd470e81a10ea9085e0f186090c5e1a742f24215850a0054145405fa57e0d0419a833f1c5e437c02f82dd0d3a1fd470e81dd840a350202fd2bf066a0cfc71787330d7606c48eb805f0dc106c639982cd0db6078c82c41a19c5e1ccc35d909b03c2181c7229018828b148c577413f835e328c2d74117895a4efc7b4812d022d04c651881a11525043601d851081771ad425940b38b6606ba02cc1ff06da0e641a9404d849603b200ec01d009a0164215813b093611e202cc73f01ae3a1c02186e106520c7c1928125028a3aac088404d8e7e1b8c194831f064a049409f401d83c64b7405d810d1e5e109410986c90e7e42a47778f2f003a1b44098804d237a394458b882505520164456404d8d921b440d89115255e0e646ff80ab115a02b4059804d0b4906c636880d7022a008405381b1104a02b418488ac8263035c18e839702622a141b68f7f2582029c0d8c2d91159043631686d10d924b740f1873f024a06c436182fb0d6e043461186231d560892086c39701ae04341b5874305ae07741178825044202b42a58f788363049439f813f042e05249e08565240610947fb412583761bfc114814881770494194831f064a1b5c09f81bb0dfe02ea09fc11114be15943ee4125a5ba078c316873f0dba04941cc882521f2021c09f85950c464c1c63485b3079240ac32d9029204a0a6c0f08b0103620166102805919d104fe96e873f024a0e6487c8825010e1b740f1862b01ae08547978e770846078409f80a7115a209432d839921f20bf430f42158e7e4b74092839921f202ec1918eeb25ba1cfc0928825073243e405d83230222437c32d83150dba16448248007014e3d8c18b8f17042a38e42a385390a962052191d203084624fa18bc62b0c5a0ecc14d8eb706024e7408884d50692395431e8fe68177308c05d41258e7e078c06b85b30792108c056828706da13dc1e2839b01560784580814f024a0c5c45641258042049401e904a83c316440f04317a0d60c2605985a504af06844ab413f8e7e04fc77783991d96447473b911f010e196c9608b01066e0ce484e868f0a7a19043e2825706020b640d842fd83d606840e342d98cb6081430f41b18362362c45886ad114904fe09791bc824b1cfc05d85950376188c7558e8f044902ee06b8149045202ec0864091837615ac01682d905fa3cbc244849b15de0c244a0858f01220c5c392909b16021ab41fa81251d3a04fc1c64317861206ec4a0809105fa0b6437f835b16010c26839802d00ea22b2183c49315dd0bf688b89c485b308a44c7425f8ace06ba022c61b008a1644204422b994233fa001c37b035e08ac0014203918e099a001c203035e0b6424f909f06f60bf42ca83050006437c12f8224860b05b467f802c840706bc10190c481b7036c06f82f6840706bc1bd822b0405000e00a8027000636f2101c207035e0b64250837b093e080c84f82fd0b222bbc86f86d708ee100c834818f060747e414942ff8e7206ba17ecf7b035d0bde0b3829285df151c2a184ff0a020c22171c2e30876014c06642ed876e03b20a9cd0302a63462001c01500de000c28742e7897a034a172ccb9085e2bba16cd137035d0b4e0ac8d18858b0fd457742c388463b1215fc3a51d4608e474282df23750206713819920ca02046508e9a81033f2c3ba8080827710b409d42bb88ee2bba039c1bf00e50ae61e78aee856f159c57f42b58e0e1b82159d22724590abe6dd81ae8553083c7df86c4854f493c0d742a5895a049a151cfa9035d0a7e90d81ae853b0a2c98c828c853314cc954427f87d249cc13f42958806003400792c8852733e401642918a7a16ba0cfca8f033e28b2147c7390d2e486429290a9192616ca140d09f00b909fe34a8fee84fb3d740d74279817e22b213bc3ed25860faa09dc13b15dd09d604781ae84e716b40d742718b2206ba135c01106ea11f4945846a84c311340d7421b8942086a049c09300e5026e2cc809b233d0896112802c849f21fc2e042399d461012119c3ed07d617b42924227a13a0442112c11119fd086e0aa84bd01a1081e2b481ae839f073c6d1420595ea41dc561420387d249cc17f41fd8ad64c2480f41e18efa16ba0eacd4b02b2345a0e4c373002a309c0ea8347047105be00a8e5882b70bdc130872282ab1284069413b882a10742088d68802b06bc13e8281213e05bc00a865f01b24c4407681b512ad01de3e98aca802b)) (q (ReplayFast.packedGroup 6 0x2b9438d80b7160908960d780a51e4e029409481af005a08cc11287b30db2062c0f04225835e0894119c59106ce43f425681631949089600a865b044a06f41684225802a196c1f583e9000e16f420281bd03f735fc40f8d6a814b04a401680a5049606bc112931b002a196c1858219054e0c9c0bd819d056a08cc39281fa846708cc1608479062d08ce0b38cd704650c5e90d86db0a4a0cc465842b58db21b5c11085251d8d089600a81af0cb60a9c10a832702f6067416886d90f664a6c15a83811b1608942778d6a849702940d7824b04ff0a3c13f424b835e00b409480a5062e15a439c82bb0dae3cf4317824b0e090c5e193828f031d0c362018acd06d1029609481af005a005425080a50b7a0c5c1868426862f02942de81af094200542f1830d027502961538219035e12842d983230e4a0c2c18b80a5064e05ec0e1432399ae4edc18bc6d905c90c462de830d88123e8c1b442e195b20c3464342b5802a196c10c82b51b190b466ae83091afd0b0676982b99ad609ac6ae41bd8432005415a4129805a04a40de825b84320a9c4e441bd835e164415382150a4e4b8c86c84a1019603240b5830520d604dc07d83350672004c196854308722be412d826c825300b40d78219002a04a406585b31dce05ac39282d10462086415382b8835703bc7704129805a0b0415381af042a086400a816b060a335c06b814f118e010c02080cf09420b843998311062e06f41108fc1202206ac094928d0fd906f636f833107da06f218bc3050da611e40dec12303790c4611880ff20d60cd419c826d1f22397472f918727690b860d7802d043205ac66b82a7042a0c1406b88c7019e12840a7804105824e4c170823101fe41ac6608583066a0ce472e826c85c306bc182939308f205ac10c80d7029e010c16082a7042a0b8434e81d7024606ae00a865b054e06aa170c015035e0c1423c816b0432035c0a780430582196c1539269034a486c0d5c1bd033a1ecc6c581ab15c10b060d782190e720a6c2d98cb701960a3c0b583051cd20e3a15fc0c31c010ae656c805b14c22b945808751160d0ad60ce824f849e07aa12dc25b09f24eec8218666849f068c0e3421984c207f6153821483e316fc1f1843a833b0a9c00a8193966a0b8457a41879aca078c6be4153a08a034a0a5c5310a660ad2086d0330349030e184826b1c1102fe94881ae817b115426c40939e5a22b203fc26b1a7101f61918309062d01ce24f913680770e5c01d80b100e6061c3aa938311a23bd44f04073872e02c403e8093032601cc016407d872e25440df81b307224c64518403b80fa0e5c01d81af093600b41c883a1037e06cc0d38a312632298201dc1af072e01f4058826f078200ec2c8807f017a0cac1c883a106e607fc7af85b3011e02fc06186d9021a40f41bd40c38d9e1b448cd85ab05ca46fc2b583e11e3217aa05ec3c104de030c0d08cff194202fa03fc39712a100ee1c880c300fa0e5c03f832b053602c458083c11dce09bc1d08951196607fc01d8153058202f41d28419049e333c264813a817b0e5c4a881a714c100ee0a4803b0dd6165498c863b02963a3c913407f87820e5c061895103423f2c3ba8e2919fd01f6188819d00fe0e5c19581af043206741e0807d005a02c413780bd018606fc05f81b303e2356402582b90ad60dd47ae81fd1f762c045208d18857328ac15c8a28843306bc2b2819d04323d745804219872e01f417d802c833b437403ec07d035d01fe0618d4c80fb01f41c883971c323bda03ec391074207fc188839704de16540ce80a1014601fc03e8218833b0e948f0819c80ff0e84137839106220e5c05080a300fe086624e832b017a339203fc3a120f201fc1378391074a16542b3845708c20864723407f87220e840ff8311072e09bc1e0807f078a05d405083a501460afc1e583cf0792017c5808307058a37b21e7c07d06560dcc7c68b5b07930f2409d43cba4ae127419543c99f22408473043c5872e3bda03fc88300fe495a14bc2970d22194a188cae5072e25441888ad8861f0a1456b830f159d0f0605c80c319e50ed66c283091ac90ebe6c183091ac50eb61c8823d19a20e821d1cd85103e35ca01ec03d16010e4e027839287434ef45724397835e09bc77781e887231d1457243818e66076218acd7104d6358a0f4cae503d2001600281ae82630c5409881b913ad072e0e5929b03960e0469283910c1a10140038f231a72177400f8f6b1a6240bc6888d410da2351c1cb86d71a890e5e26382e90c0a19c47ff88291cfe208c404868507a90e4e22b843a8723072c81786d1264206ba1c5c1af240616447298ec687032b040e5cd3b071609ac69c81cb07010e3629281ae871734ec1358d390bc634946a085d70da21b6436b8d471a92351427786030ce220dc6a186330e223d5a0e5c6d908ba4bdc7e380c10396091a1c2c50f07d90e0669e82d91a750dee0258f150cee02a21bbc5911d5d0dc625081ae815702ac054803b25650db601a82e90b710dae56680d086d3404c06743678b2215942d792a10daa0c12112c22518250d8e2c990d486c3055c690435f98ca3f845db87a686bb15ac01e909b16010d6e9d7916c86b3126c77242ad873e0ab218ec36d06390d1e80c909a86831594914423f86e608fa197c1a307a50a4629a8290865b231c97943239bc2) (ReplayFast.packedGroup 6 0x3b8470b806d00c639b42754069835e020401681c101ea041c034801512721e0458080dd01a1057e1308aca80d3061404081c1020e0dd483581bb26ca01a40af817e838b0a542e28400830b06ec14e415f8eaa3cd48074081805a06ec03481af01020054151815f030a39a406984a1038a050c0ca41c5865607141d8830e838b196c1028d4e830b06bc040806d00c6005401681851f9a03448b984a1032b0bec58041858ad6031c78d413d8ad60d1419e8e6f1c2d02060dd806901020e44456408180d206bc04081bb027a4dc4146817f8cb6077209ec069035e00b40dd819b201e4dd4141832b030902062b5859503e501ee2b5859500f64ae422b937301ae04f46698080821306bc77080d702fe04242db81ae821306bc770906b066a06f419c85950ad6327c0af8069032a07140d581091d2507160d7806902be06540de9079035604860348195024208e415d419583760a32090c1af00d206ec215849b23ba0a34016887f030a050c1954109835e41ac19a85950ad6327c7708e6900d206ec0848e8b0a8612b4050828300fa10ac1ac8121005a196c02682051bd101f60ca807c837b3ad4269810883571b644a8818582c234da0bfc15f00d206ec146827882bf06bc00a815f03764dd419585d104c201a40c281ab26ca05fa0d5c261015a005403b8dda830b02b4195830f01da376a0afc015035e15ac03481850376066c1be81bd065601e40d5815f061e031c32d81cf157506f60cd8097002a050c4b3885d00da034c250849f159a085a0d5c37d002a0cac03c865b02fe08146ec417f8cb60b846a0415f80f200b400a80d302fe057a03cc015093e01d40694069835e1d84034807906f215ac70b8e6f075206ec1408e19005a4c640d581bf15ba2b14574937b0ec201a403c83790ad6385c73783a903764d9465941aba13e22b2022c6090089067e30481af008b18bc7c88fc1078601120cec49f035d063600a80d28187030c15f881f1be905f617e8af4828f06b40c94139866a429a09ac053009611ba00fc01f07a904a66b9826b1ac904766b0826b1add04066ea826b1bad03de302836c81df35641358d6681c713fc15e40578e4a16a498e404595d607647cc4015802a015c022821901c606a455340e380ae0a9c00a8c12819f067c0d481b513a5032e65884d9001b16f40f8800d080903163d98182802b0a9c57280a500be06bc2c8804504320054137825b0ad64c1486a82eb01963bb406281a9156103160678ab304120e1c06240cf871203140d481ea814b3c9c0d7408fa1fa06ba039ce690cb5019e57281a914c1015e02280a500ae06a408e84e904b601cc0678067035e13a40228219011e037625082fa811f05442d9816102ba353c6838d1d0db203dc04740cf835e190c0ce80752545019e0d780150cb6083c24f8075073a019a039c0dd0a2e011202bc1af0e72033c90c8073196e015a039c073035d033e0228517019e03761538c0c819f02940d48044818b016c1898af4811f051c09d40679f8e100409d4057835e0054147865a808b25440d78045093e00541b185b3031a1c940478231014a033c02b80c500ce07f41af8327053605ac0b680e301e2010c020813b0da641f4946826d0cbe03bc889884b0eb603744f340ef854e092460f40dd854e005492981a302fa158c60e40cf854e08540d7849f019e259404e8994814b0864530408f835e01142b3849f1eba0a9c047828b042a0294372807501de231c32540a5811e06bc24f85b30ace3d7406e83d7035e023c86a853f0a82159c24f8f5d05160a9c10a80150b661ce41bf80a50c9606941b1821902021c3409486d9048605b2094c1a5054e06bc2d98725043204ec021814f01ae05b418581c282031c940b5830b0642070a06ec42722da10bc02186d902d502961298259118e0d4c3bd80dd02cd023e0d7849f0ace3d741ee81a5054e2b92022c02d008a023c05240c99ed6032207dc2bb1f8607ea064c2bd1f7a41a472b40a5814a0a9c40380b7834a2b92052c1af054e00541ab80a50e4239a48358ee103560cdc07d8321042a196c2dd88c7100e033c2508ebb016d02960d78357014a1284172813b0e424b8c0678ee11f4603ec9d940a5835e15ac0b982a726fe0b9415d80cb01923dac8358215066e0cd419c833d04da390c7de800d0b220bbc962408f805a011418c81af046205ac1828e35027204d404780a51f6238e40788101002a04ec0e2860f03ea0b340de835b058102961828015035e128483481c5053606f4160408f863206bc0b581391c6a0a9c04784a105b641a415d87b3055a0852047c319060a040471a82a7011e04ec10a839f1d6e48343d9408f863205ac09a8305020204e471a8015011e45b418883f0811f00541864045825206bc01680a5008a128406580c9035e3b84835833906aa0cd400a8e690cb64524769856b06160a9c10a8fa9011e1b6484d929b016f0814160408f802a196c0d7856b043209bc16882bb15b206740f582091ed60e0c136865f1f7a0bac1dc8e1b2225011601681af025202942b58219054e00547ae85b3011e16b419187390db21b5436782150cb60b9409d8f59048a0fac1f880450b9616f4204802f040a362c6bf85f70c4a203c33681e51a65029609481af014a089425085b30e6606bc2508f5d0ad2153c2d9872506160864153826f037a))) (q (q (ReplayFast.packedGroup 6 0x9a698381ae8117022c0d7425ba3ce06ba11ac235035d093675581ae8497167c0d74231846206ba0b4c169035d05560aa81ae843f087c0d741d783ae06ba0ecc1d9035d04be09781ae849344fc0d74247a6fe06ba121c527035d090657581ae84734c940d742299fde06ba112d203035d088e91781ae84332bfc0d742179eea06ba109c71f035d083e49f81ae841b328c0d74203a01e06ba100d0ad035d07fe95981ae83fb4b1c0d741f598d206ba0f9d299035d079e86281ae83cb41ac0d741dd9ea206ba0e8d09b035d073e84e81ae839b3bbc0d741c7a13e06ba0e0cfcd035d06f677081ae83773f040d741b19f7606ba0d5cf5f035d066e78d81ae831338ec0d741859e5e06ba0c1c453035d05fe2c981ae82fb1cc40d741578b2a06ba0a3c733035d05062d781ae825716a40d741098b4e06ba083c0e51f8d03d61848d3881cb091c0018ffc81af18e417140b9835e164490186cd030502c63068f6b05be099a053c1af0aca20aa034c5f9035d016e63681ae807343b40d7401781ea22b2000c1af0a7e14dc2d7854906a215144aa80570942000400b8039203a016c1a28f510dda1bbc084873f0dda196c14487551986051c456405b835e0d142a483510a8a14fc29b85af00ae1284379834f0de21bbc7f982631e1a09a2000c017028206bc29b80171c2e0624010854906a2151429f85af12aa015c250805d005a00041a786ed00b6085411d8127008a3cec37780ad009a03aa02dc1af0a6e14fc88c4039835e1bb41a2853f0a6e16bc2a483510a8a255402b84a1002e385c0c4802100020d3c01c805b00d2029c02e823b005a049c79d814c814f14dc376901d0cb608146658cab19860ec405c88a680d306bc29f85370b5e0d442a4854500ae005c250804480b70a340a082148073205c05888ac802f005c02d81af0a7e0d442a485450a6e16bc02b86f30de24e74367806902c6029c28380391601029e0a8841f191631fc0958c6680d30ca40d7853f0a6e16bc1a885490a8a015c250853f068a0664054405b835e005c29f83510a92151429b85af00ae12844aa8069035e45f437886f3273a14fc29b85af0e7e15143768351024e00041a2834b02d605b4079805b0d8e4f6434780a700860fe4180814f025e3d4485e82151e56173a02dc1af22fa14fc29b85af0e7e00048c685450dda0d44093834500b602a40978f51236a0854795875507ed029e9ec861b0d1d01a60d780170a7e0d442a485450a6e16bc02b84a112aa000437986f1068a1bb41a5873f273a05ac0b680d700d2010c74386df014e1ee40d883b30caa32fc1fc8301029e04bc7a890bd042a3cac12688ad13f206e455d40a78de200041a783450dda045492886a5004209042de840922ce029c45686ed0c3e051c0f5406982da05ac06b815b27b200a416b81148083071c0d99110802f06bc07282a10a920d442a2853f0a6e16bc4aa802d02ba319c0838157059e31ac64b80170db2322a00bc1af0cae176c29f83510a92151402b84a112aa010463985fb0c4a20443b9806903a2083400b808718bd01060d786570a7e0d442a4854500ae010417a86cf1d66326c2838671083e079c63f40e5835e15241a885450a7e14dc2d78955005a015c2508001069e1bb4072815d18ce0acc0888127048206cc0be40e5835e15241a885450a7e14dc2d78955005a015c250817f19fe1b5463384e101c905fe000834f06a214fc29b86ed0a8a0acc088812704824444647417d8dda071c32d8c8e82b710ac15d414d82c2344a0a0c1af0282427c02e9319012505069b181ae827b184c09ac40502630054155407f80fe34ea090c01501a104060038fd881f3166404b878122e64702048cf2300f3005403c4061816206bc0808061032a0242058c1af020202442b59117037602c413d8131024216442d780ad0b4a0efc07c4121826206bc83980b104f604040489117037605cc09083bf0776149c29f8223026a0bcc0a44135a22e06ec2d280ad01d504c60d78101034e0242058c1af045202c2090c0ad0b4a03e2058c0b1050e0e640d7833320e600842b5911706de05cc0db90f92252149c4ea928b23e60b4c29f82c902990426056865b03d6169466c410782c231ea080c1af0162084a07ac1a70b4903760be88ac815304c4456408185b2078c6ab407d990a3b54644407b9b8613cc7064079804a034a036c39500d901c60ff927d04c501b621984ec80d7005410140698ba60732022c8ad035e44f4796803b835e01a403c807100d215d478d80691c3201e4022820118e241542ba803b1c2e2014835806b1cde04f40b98ecf0936117c19f85950b5e01b47e6803f05761b64369865280db16542d7854d22e6010c25b82bb0db20a5a022c0691c3206ec03c85750076385c402906b00d63f7c3aa8283027a4dd42ca817306563eec767849b08be33542a692b9022612b458085af008a3f34021810105f60a12022c03f03560aea01dc06900f238642ca8575066a46d40cc803b00f63c6a01dc595066a06641ba837d03360cf403480791c3215d40dd81731f9e035c0de8fbb0936061401d865d0142014c09a87551d5e083c7e3807c807701a403c81bb008a00ec456404580d201e419a833903360dd47e785950332035c0de8fbb093646d40548e6f0212056c1328045024101a603481af050216542b58141043e) (ReplayFast.packedGroup 6 0x16fc1c980d312a2322464582fb02ba341406ec4d904e22c02047cfb70b7e0e4c2de87cf0f964114202931b04e2023c256805702e60cec1a6823b2025034e0ce83710015033e07681a90b49027e07a8d3e80e7071c039401185fe3ff404f83052106004417280810d9a1004817808a80230044252409f80221b64252813b05ca034c939401185fe051c321872500620374095923501c2033c04f80110db2002c0ad80fb005a420c611826100ee0574684401185fe382c06e8643002a00dc08480d700ae033c008809f096e1c94018812b01c20c1426980de813f03743218015006e1c9401882ff0256038404f927301bf03040ad40118212004406f915100ad033e392803105fe037409580e1028e48d40848643002a00dc32d81c71c16035c02b80db01de12dc17b80cf09a6177c0ad40cf85ee32c40db814702b61b640b5802d01d60bec74a8261019d03be392803105fe037409580e10c86005401b809f0a1a49cc366815a81c3190c00a80370cb6071c7fe8401080a035c04f8007008613fc181816b02ce0c9c07c40dd85fe00547fe8ed101c2037407e40e180f23f0a06ec2ff018101f603e81011d4d01f606e931b044a1c9401884ad04e2084403e854d001a0fb4658800701c1037676383e907d616f411b813a8103020407740d383564c6c117408583d606a40c94045802a011202ec01501ba129412f80d3051a0174042816e82d31b5c13c4085810a034c00a828d00ba02a2042c6d301ba042400a80d3051a017410a84a5074a02140cc40dd81a6005405986d902d2055c0cd818904be053c06e80ee82d3182c13a8069007a02a20a7c4bf1e4504be00a824b0519034e0c28329036e182c0f081690426034c30786090b860054252812f029e20941cc8e771eed053e0db8015030a129413d8291050e0c740e18b00825f09ec12f816d02d600541488277160211bc650812f0fce13bc0a78d6c8387070c53186ad14b1070e0f688ac812b025467b4169836e0ca40b441af84be05be10c80a882d34e4c0a9ce3102d9053e2d28257115904be00a812e81a7182c0698314825f0a1c33483991c9d02160db80a90266021416e8b00810b02a457d8085025d034e0698015094a054c06986090c1605a46c79037029e33b20b4cd2d03fa083c0b1c2c51601054e3058d70829f10f422e86491b1504e636c830481a70054069860b1af504de12f8271026306dc0a04127800a22b2082c50d05121b3429981d08207097c25240fd82063b5407e410382060b640f18df2820737f41358e0481fb207c1848df081c30844142807d00124dba069c3071159027e138809e816f12b4141409f84220a92035c6d90165012e0aa804b01a1014e00a828c804f001c1f58271026e059c005800f1ed649a40e38243004e01ac029928708c5009e1388027001e04dc0b3800b02623dfc00092690486071c1288173000e0fac0b5821709ce027c33e900700a5027e1de80390755014e16880a50409008e0058027004610140e382ab01c20394123820505a101261058b92804f005405b40238046002c13884e7002a10142e180e501a604b40998501013e03f4108808f004e0124066886d072605e402b404988e201240298056804f005444c809908e20b5402b4023801600547b584050b7a03940ef81db0046009c06681d30e56041204fc133025a002c0218015013e040c7b584050b7a03940ef81db004603340e9810580e2143a04fc015013d040e20285bd01ca0fa416880fd00aa029412740fd802a3e0a069c0d3001600540b380f31da60b442028617051603e4010823d05fe0812069c13702ce03cc93440b581e6002c0b3816b01a60c9c20085c30b8a100c10b8007001e00541788e85022a3dfc0b98251038e00040e28ffb02fe06bc05a40f38016059c0b5801501fe0414079810302d208cc74281a5039a08d407e40d38016005406880d305ca00fc0258e8902a503e60c7811504e2036c28540b78356027e0a982e4808f027c606402584e23afa005c00b04fe056a005c2ad02b61f2c00583051da6420c71a81fb040a005411e8139053205bc05b400b855a056c09d801501f20874108800b0e4a04240d78047006e03ec0fd8103004a049c0e484ad016d011e00a821d04223af43e58643047a031c7db802500ca17b40f8804702ce134c26c81f9067629ca023c0150c8604e40ee823d00ca0c2c0b189c123663bc40d2829f0385002e07c8047002a056c10e81f3011e03ec0058007276e0c840a74047802a056c07c821d039e05fc29d87cb0276190c11e8139018e3edc01280650bda3974142829715fa058c02381ef0db503e615680150566073432d81fb02b603e4156824f849e064a07cd16901f204cc9db42b3864e196c0fd8015034a07340c942ad8276056c0e3803b24be091c8a480e101fe0d5c8748fb70f9e2c040b685ed03f60c2c1c681eb190e2b6414f872525960822155c3651cd10a8e74a82dd17090a7619788a0852f3a2414242958bc20f0c36e41af802a073202bc057035d08ce11981ae84ff09fc0d7429186ba06ba147d2ab035d0a2e1a381ae851317cc0d74285868206ba141cfe9035d0a061bb81ae84f70adc0d740ab815606ba00ec01d035d049609281ae84f33e240d74277852206ba137d19b035d07860f081ae84db09dc0d74227844e06ba10dc21b035d)) (q (ReplayFast.packedGroup 6 0x23400840198ce203da008c0030241002e001801504e609c41b540038022006401b800306e207ec0ce8021002a002c3e5823d04fe0812005c0190016009c1308038804f002c013801906e20054056814702520edc03f401180560062005c0370031000e00c819d06e2005400880e51f0a3a6413083a703b2000c3fb865b2332081c29583390016416c695400386e2067400c80e51f0a3a641d38261002a000c0fb87f50bd2002c7b5807080730dc40cf800a806f00841b8813c80570dc40cf40239a76207c69f40198046006402a803701a625440158ae5036a00ec4f3402b8032008c01b80d312a206741b88055004203640398e69010a07ea005c371033a002c4a88055004200ac03980d8806f00841b8813480570dc40ce800b12a2015401080390185008e1b880231ed600640ce86190b7a00ac1f4815a80570dc47b5819d0016083c0ad8cb107da0bdc4958304804700640158245004625440ce80e50b7a00841b88015019a00dc0ba8385008500de0ce85c30042005406693ab003200ac12280230b7a0dc4023861d02b60fa465883ed006e0bdc18282f90ee9011e0ce85c30042005406693ab011a006401582450046254407285bd00aa2bd41b8848905e200dc1f4809f008605148588ae502860fec62583b7098100de1388211095a015a011c19d01ca16f402a802106e200540a8800b05e20ffc06680230e5a08c428780af07da014404f823f053a009a015c19d003201540108371002a00ac0a8800b05e20ffc011872d046219bc0ce8021002a03341b8800b05e20ffc011809901e20c9c182402b833a03942de801900aa00841b88951005600dc130809d0132010c1f4933101b1010e02a802106e20b4401cc0d91cd2021201bc19d01ca16f402a802106e22dd401b82d1036a282c0e38e69009100de0ce837107da057c287402b802a099c565401980aa00ac01b819d01ca182c30685bd15ea00841b88015003200e41f48cb104220c140a0853b02d100e60f082b90252022403f83b7183e304c16287111b5211246fc401980aa00ac01b860f0c1a00840ce8371002a00640de81e504420cd419c808904ca01da00cc371025604240158021002a03340ce85c30b7a00640ba80970876015c0218021002a03340ce80db0f0201545728261005600dc30685c506e202244ab81b5005a00e409981048073067406d802106e212dc0d28e3505960b1a00cc12b02120154015803700420054066808d033a18342e18af506e2122401c809d0132006421d80570952048c5498c1f146205c41ca84330b161ba42b087b50ece1f8c0c8848102320b140828c12808732c409c40398a1e3f6404480ed0b4a068c4ab403780420054066819d01ca182c30685bd06e205fc8d68fa70482075c19a81d30a1e05f40f28fd9049e0ae2015c3710056051c6668240805700ac00a802106e218bc2f180cd204a01dc044402b802a0dc405880210c5e178c90885e106e206740838229040a0ae2010c371002a023c0108271021200dc94d807f005604a201bc021021209c40ab817f011e031c1b88015013e056c1da83b71f7a3a1402a8a9316ea03b404a4021804204ac1088251011e06741b880370072011c094403980aa00e40108037042209440ce83710086011e753902f03160c0a021c043006e04ac1088251040e023c1b8801500fe0ae41db8c1d008e1bdc08e82dd0dae1b240a58c128073008401b808f018e0dc400a82611fc6065c0fa80ad205e00e2021c037040e06741b880c0807301fc1768088806f04ac0478371076a0dc40478015013e00ae1db802780aa2b92010c0210726170c2df808f06e2009c317815a804f09dc1c985c3033a40fc00a80d7009e023c063837105aa3dac200804304ce457404d86cd05a200ac01b802d09ce03cc013403781d60154042805b019d00ae0b5895100aa019a010c3710056050436c8021205e05ac0a689508043067401b806f0056050436c8305004206dc17f87250072036c0478371002a01fc15c80a70cbe02d4076806312a202140da82fb12ae4d2458040638cbe02d4076819d15ea0c140108371091205ac03281c700c603fc10f88a104121e3c03682a280cb031c0ce837112ae068c2d2831b0266019474a810d05ba1aaa05ac19d002a0984042802d02d6277407490d3049d029e1b8808f037602266b6826b1abd02160ce8085038e0362015c08912a201bc01b808f018e06741b8801505a205040ad80a720d23ef474281c101d60154067802b02fa0382053c371011e056c0ce80db05a22544256850105ee00840878113038e05344db8204811300dc047819d06e2056c04484ad0a0205ac013c327004e008a044c08f02b606741b89069093202d2037c19d06e200440a0403786e2005402b80370c860dc402b8173011e031c0ce8015028202240ad806f20260372037c015069a0dc40db833b02e605d40ce82a900de08ec021802b02d6456465280a7031d02260a0837100ae0d441a68177067605cc1a1834902f2023c063819d002a1b64369830509ba00840c0810f0316022493d85d500fe3ee441b826309c9037604f815b1ed6390c44c84e480af015c0a0408f86e23edc0ce9045206e005404780d312a2037c2df839301b903860e3808481bb0dc440f82fb02ba320464180dd1a01037e1b8819d206e005404790451f6e) (q (ReplayFast.packedGroup 6 0x4400c825f002a06dc09f8003002a001c0048019001e004400681830026005c4a8401580220034025800300220034003800900be02b401b80139b02207c6b640118006129400881b70086097c0e8804a8023000c00980110406008405440118006006400980070012056c000820300223bca009c003094a001c004815b08be117400f8015025e004a00fc00302b6017c58081d704920b741f1825d11560eb401140138006001c004815b08be115422e825f196600c400a80531c3202a40ab81410d9e004a00ac003008e056a009c00304be095412c825d04a6014c30e902d1c3202a405180a11c8e004c1f283e70b924904580816505ba278c0dc88aa8023013c138804a801f06dc13d400d800e002402182150052008a003c003003e00340088009002a0094015802706560a6c11a9069080632cc0078007076a04247428f47008a3bca015c215013e00a61d0800a804f2b340644025802a007c0088009063e2b340fa814900c600bc0134015802200540ca8062802b000c008800d003e005441e90690802129420182bd0b7a117c00383ef02160cac66f81e4802b000c5668014803f000c0088acd008600f400ad069038202a2006c01100120054001803d0086003412f819b015100564a88195002300443678015003e0c9c0018725006206dc13884a5022e0084054800304e21cac099802b1df60452010c003024d007e0018011036e0094456401584e20144004804c802309c40048049001b000c252804c8013000c36c800900860a4405981af09490026004801f0095002600186d10db2067c120806b094a097c00586d70012003465981e70536413409783910395003600186d100d6129436c819f04821b5c0048951001a0c7c13d801100aa02243888b06802300cc791935303290026004902f02523c8c0148d931a1e132c57d400b915a000e1538003002a019c4a84003817e000c00a802d0016088c57281b513cd000e00181b08013002400881870042361476a8d7c80430e2c94d400980b600241d18c9d076a00c4010400980b60ed46918d9509e62c04138850d1ed24bdc0048f6b1b0a34d42e6803480b7016c1f98d2309e20174580405b80b6017458087b300f5018e021895080bb4f54286405b80b6001c754405b80b635cc7ec8f2308aa00c494d8c9d0501016e00584a50252015612f81d12535013e0b9845f03ca06f41ba80bd08b5012e0ca8950808f008c1d688ac807f097c0984039808600540f488ac802b010c00a80030016055402780d10166012c02382e5027640f401f801300aa00e419383210d9e016c0bd812d0115016e0218ae480ab002c00a8003008e012c068813b007e09d4059804f1d121b5413c405184be09ca021c329036e014402d805500850146194805080b7016c0db8329039a0a540b6816b003a0174317405b80b6108c0c2405b8c1a0154203906680ab0ca402a4057883e01a202ac13702d605b40278185003a1292028c16d003a05aa027c0150436002a000c33d00010136172807d0275012612f8140808f002c001801500d6086a01cc00304a201d413e803880871b8437182bd02a6056a01cd3b31f4500d62fb86211e1200d201bc04d12a100be08f8beb02362a9a015c19703320e948ee40279a2a0c2468d4025804a252c0d381b314b600ec4f04025804a06b40df803b126500960dc81bf123d007e13880c4803706dc1e34009801235ac15c81fb0bc6006c36c86d70da236346c48d8b003e19c430184ef20763c8c69380290bb6341c26582b10d12208441b88270d5e361a00fcd8b041e08b200dcd4f02c2254400482b903f6006c22a8c8f1ad632340a7828102c5006e1108304801300241e682d10012006c0f18d768037009430686cd1b16002400184a5253640bc00d872500623234140843d014a04ac753802f04e23dac1618d1d1a660ba43028d270bba009c6c48fff098e20a473f801e804f323436b86751a9e0a840ac87ac804b4a6c13880b30006040c0a0401b84e202ec21a8e4b22b9006600184a4801300246ae8d7f0bc6183400c823707d900662f18c8f191a4a6c753800707de0a0422a80b8801332346ae8c8f1daa35dc00c8d891c62341c004825f08aa006c7b58d8b1a66009c27482710a9a140406a8d1c801317b49ae83ed0012001c98d82d50049006676a8d77191e323400c8d8b0043140c00d8617057a0084202800704d9006e12f845501c5006676a8d77191e3234338801b04be11547b58d33004e13a4138854d0a02006468e4027960241a42798d1c8037323c64687cb1a4e405c25c801b1a0e4c6c138802181963b4a006c021001a35c440f8d82801b00840ca8271004e326c1d78c99001a097c015400d84e2008464d83af193200dc10884ad277e1534006930e806f00841d78ed302ba3432015c4550a9a14041b040279af63b546c14021804e00840a282fb193635c464c831505b235ec22a8b0105022bea010c021004f40bc1b0402185f60c54763820f1601002e001801500160342008cd7305b235f2005c011000601e40c68021001604ec7ec809104ea02cc00a86d90da60b9c78889511942075416c81a08043084412f90448023000c05980270db2000c059802b12a20084008818d04560682015c0270006005400886d905cd008601380210006078c040902719e1009e00182e48043) (ReplayFast.packedGroup 4 0x2c0018001000e00140018008800f00e40038950800b001405440078076002c0d981bf000d00260008092800f0004518400580860012000c0090006010c0db8243001a001c18f832504de00b40078185002205d40fa81ff0736093413491b50002089c7e587750dd602ac041801500b20062008c009036e073c0048043036e090c00683250222003c18f81490022001a007c0090006010c0db8243001a0c940078111000e09bc0168013002e08e43f38087003341c4001865b0082367200bc00f002b0024021800d064a06dc121800704de039c01640138012010c0db8243001a0c94007800704de00b4073800900860034003805f036e090c192800f022209bc0168003015a342445681b312ad00461378292801f00240068007036e096c0078f69051e1b2c20f8200801f002425681b704b608440068325000e090c021801d1d6202dc3658056801b018c67f800d003a0534031400d80060abc01f800982ae0024021800b1db2003c004800d00c6010c09280ea801f000c005800900c6010c0ab817f002e0e6476c800b001e0022006c003115a00241068399001a003e030836f003500360ab800900863b62004c00304e2002401e81570151002600181570125001e00480070276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30651 : (runProg 6 (evenMask 217) (s30651,get4 s30651 0) p30651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have good : Claims4 f s30651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5720,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),Z7754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z294,Z4761,Z294,Z294⟩,⟨Z1241,Z5245,Z1241,Z1241⟩,⟨(R u39 Z1999 39),(R (R Z5994 u4 4) u68 68),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2946⟩,⟨⟨Z499,(R (R Z4872 u56 56) u120 120),Z499,Z499⟩,⟨Z1408,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),Z1408,Z1408⟩,⟨Z2230,(R (R Z6755 u4 4) u68 68),Z2230,Z2230⟩,Z3195⟩,⟨⟨Z715,(R (R Z4987 u56 56) u120 120),Z715,Z715⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R (R Z6870 u4 4) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,(R (R Z5134 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1847,Z5752,Z1847,Z1847⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z340,(R (R Z4785 u20 20) u84 84),Z340,Z340⟩,⟨Z1307,(R (R Z5294 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2074,Z6048,Z2074,Z2074⟩,Z2990⟩,⟨⟨Z524,Z4907,Z524,Z524⟩,⟨(R u124 Z1449 124),Z5441,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2255 44),(R (R Z6777 u4 4) u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3261⟩,⟨⟨(R u16 Z779 16),Z5010,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1591 93),Z5599,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6948,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5172,Z1146,Z1146⟩,⟨Z1931,(R (R Z5839 u56 56) u120 120),Z1931,Z1931⟩,Z2731⟩,⟨⟨Z369,Z4812,Z369,Z369⟩,⟨Z1336,(R (R Z5321 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2144,Z6452,Z2144,Z2144⟩,(R u124 Z3034 124)⟩,⟨⟨Z556,(R (R Z4933 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1490 93),Z5479,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z6824 u4 4) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u16 Z795 16),(R (R Z5047 u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1653 u80 80),(R (R Z5643 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z7338,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨Z270,Z4739,Z270,Z270⟩,⟨Z1193,(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z1966,(R (R Z5958 u4 4) u68 68),Z1966,Z1966⟩,(R u39 Z2807 39)⟩,⟨⟨Z455,Z4838,Z455,Z455⟩,⟨Z1360,(R (R Z5367 u20 20) u84 84),Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R (R Z6714 u4 4) u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4962 u56 56) u120 120),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R (R Z6845 u4 4) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R Z934 u81 81),(R (R Z5077 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1754,Z5678,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7646,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),Z5109,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5732,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z7782,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z4767,Z298,Z298⟩,⟨(R Z1251 u120 120),Z5257,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,(R (R Z6006 u4 4) u68 68),Z2030,Z2030⟩,(R Z2970 u60 60)⟩,⟨⟨Z503,(R (R Z4885 u56 56) u120 120),Z503,Z503⟩,⟨Z1412,(R (R Z5417 u20 20) u84 84),Z1412,Z1412⟩,⟨(R Z2237 u108 108),(R (R Z6760 u4 4) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3207⟩,⟨⟨(R Z721 u80 80),Z4993,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),Z5571,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z6875 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,Z5139,Z1131,Z1131⟩,⟨(R Z1867 u68 68),(R (R Z5784 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z349 u103 103),(R (R Z4790 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2083,Z6149,Z2083,Z2083⟩,Z3012⟩,⟨⟨Z539,Z4915,Z539,Z539⟩,⟨(R u124 Z1458 124),(R (R Z5450 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6802 u4 4) u68 68),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3268⟩,⟨⟨(R u16 Z783 16),Z5019,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1595 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2475,Z7007,Z2475,Z2475⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,Z5181,Z1154,Z1154⟩,⟨Z1943,(R (R Z5848 u56 56) u120 120),Z1943,Z1943⟩,(R Z2757 u56 56)⟩,⟨⟨Z389,Z4819,Z389,Z389⟩,⟨Z1345,(R (R Z5335 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u44 Z2151 44),Z6512,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z561,(R (R Z4940 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1494 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z6828 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩,⟨⟨Z900,(R (R Z5057 u20 20) u84 84),Z900,Z900⟩,⟨(R Z1657 u80 80),Z5652,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7501,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3637⟩⟩,⟨⟨⟨Z281,Z4746,Z281,Z281⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨Z1972,(R (R Z5966 u4 4) u68 68),Z1972,Z1972⟩,(R Z2835 u120 120)⟩,⟨⟨Z475,Z4847,Z475,Z475⟩,⟨Z1380,(R (R Z5372 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2189,(R (R Z6726 u4 4) u68 68),Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4967,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z5530,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),(R (R Z6850 u4 4) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩,⟨⟨Z979,(R (R Z5086 u20 20) u84 84),Z979,Z979⟩,⟨(R Z1759 u97 97),Z5692,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),Z7678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5116,Z1102,Z1102⟩,⟨(R u44 Z1823 44),Z5738,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2612 113),Z7814,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4773,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R (R Z6014 u4 4) u68 68),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z508,(R (R Z4894 u56 56) u120 120),Z508,Z508⟩,⟨Z1419,Z5425,Z1419,Z1419⟩,⟨Z2241,(R (R Z6767 u4 4) u68 68),Z2241,Z2241⟩,Z3216⟩,⟨⟨Z750,Z5000,Z750,Z750⟩,⟨(R u29 Z1567 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R (R Z6880 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,(R (R Z5144 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,Z2681⟩,⟨⟨Z353,(R (R Z4798 u20 20) u84 84),Z353,Z353⟩,⟨Z1327,(R (R Z5308 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6212,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z544,Z4920,Z544,Z544⟩,⟨(R u29 Z1480 29),Z5458,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2313 109),(R (R Z6806 u4 4) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3293⟩,⟨⟨(R u16 Z787 16),Z5028,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),Z5618,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2485 u80 80),Z7110,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R Z5189 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1948,(R (R Z5859 u56 56) u120 120),Z1948,Z1948⟩,Z2778⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4825,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1352,(R (R Z5342 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,(R u124 Z3087 124)⟩,⟨⟨Z565,(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120),Z565,Z565⟩,⟨(R u93 Z1498 93),Z5501,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R (R Z6835 u4 4) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5066,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R (R Z5659 u56 56) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2525 49),Z7560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3647⟩⟩,⟨⟨⟨Z286,Z4751,Z286,Z286⟩,⟨Z1203,Z5226,Z1203,Z1203⟩,⟨Z1976,(R (R Z5978 u4 4) u68 68),Z1976,Z1976⟩,(R u49 Z2895 49)⟩,⟨⟨Z488,Z4852,Z488,Z488⟩,⟨Z1386,(R (R Z5380 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u44 Z2198 44),(R (R Z6738 u4 4) u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4973,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5535,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),(R (R Z6854 u4 4) u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3488⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5091,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),(R (R Z5703 u56 56) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2558 113),Z7733,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5126,Z1114,Z1114⟩,⟨Z1830,Z5745,Z1830,Z1830⟩,(R u113 Z2616 113)⟩,⟨⟨Z329,Z4779,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5280,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z6022 u4 4) u68 68),Z2045,Z2045⟩,(R u124 Z2985 124)⟩,⟨⟨Z512,(R (R Z4900 u56 56) u120 120),Z512,Z512⟩,⟨Z1442,Z5436,Z1442,Z1442⟩,⟨(R u44 Z2247 44),(R (R Z6771 u4 4) u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3242⟩,⟨⟨(R Z773 u80 80),Z5005,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6897,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5158,Z1142,Z1142⟩,⟨(R u109 Z1917 109),Z5809,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u16 Z361 16),Z4804,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1331,(R (R Z5314 u20 20) u84 84),Z1331,Z1331⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,(R u124 Z3030 124)⟩,⟨⟨Z548,Z4926,Z548,Z548⟩,⟨(R u93 Z1486 93),Z5463,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z6819 u4 4) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u16 Z791 16),Z5041,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1628,(R (R Z5634 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2492 49),Z7133,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3596⟩⟩,⟨⟨⟨Z261,(R (R Z4735 u20 20) u84 84),Z261,Z261⟩,⟨Z1182,(R (R Z5196 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1960,(R (R Z5871 u56 56) u120 120),Z1960,Z1960⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4833,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),Z1356,Z1356⟩,⟨Z2180,Z6676,Z2180,Z2180⟩,(R u124 Z3096 124)⟩,⟨⟨(R u44 Z575 44),Z4955,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1502 29),Z5508,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z6840 u4 4) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5071,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1750,Z5673,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z7638,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩⟩,⟨⟨⟨Z290,Z4755,Z290,Z290⟩,⟨(R (R Z1224 u20 20) u56 56),Z5234,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z1987 39),(R (R Z5986 u4 4) u68 68),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,Z4858,Z495,Z495⟩,⟨Z1396,(R (R Z5397 u20 20) u84 84),Z1396,Z1396⟩,⟨Z2206,(R (R Z6748 u4 4) u68 68),Z2206,Z2206⟩,Z3180⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4980,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z5541,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2381,(R (R Z6859 u4 4) u68 68),Z2381,Z2381⟩,Z3495⟩,⟨⟨(R u29 Z1044 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,(R (R Z5713 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z7739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z5105,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5721 u56 56) u120 120),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7762,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z295,Z4763,Z295,Z295⟩,⟨(R Z1248 u84 84),Z5246,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u39 Z2001 39),(R (R Z5996 u4 4) u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2965⟩,⟨⟨Z500,Z4874,Z500,Z500⟩,⟨Z1409,(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),Z1409,Z1409⟩,⟨Z2232,(R (R Z6756 u4 4) u68 68),Z2232,Z2232⟩,Z3198⟩,⟨⟨(R Z718 u80 80),Z4989,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R Z6872 u4 4) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z5136,Z1124,Z1124⟩,⟨Z1850,(R (R Z5757 u56 56) u120 120),Z1850,Z1850⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z343,(R (R Z4786 u20 20) u84 84),Z343,Z343⟩,⟨Z1309,Z5296,Z1309,Z1309⟩,⟨(R (R Z2077 u103 103) u120 120),Z6056,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2991⟩,⟨⟨Z529,Z4908,Z529,Z529⟩,⟨Z1451,Z5447,Z1451,Z1451⟩,⟨(R u44 Z2257 44),(R (R Z6778 u4 4) u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3263⟩,⟨⟨(R u16 Z780 16),Z5011,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z5601,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6971,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,(R (R Z5174 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1934,Z5841,Z1934,Z1934⟩,Z2734⟩,⟨⟨(R u16 Z373 16),Z4813,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1341,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z1341,Z1341⟩,⟨Z2145,Z6476,Z2145,Z2145⟩,(R u124 Z3035 124)⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u93 Z1491 93),Z5488,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z6825 u4 4) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨(R u16 Z796 16),(R (R Z5052 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1654,Z5646,Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z7369,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩,⟨⟨⟨Z275,Z4740,Z275,Z275⟩,⟨Z1195,(R (R Z5207 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1967,(R (R Z5960 u4 4) u68 68),Z1967,Z1967⟩,Z2828⟩,⟨⟨Z459,Z4840,Z459,Z459⟩,⟨Z1368,(R (R Z5368 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2186 u108 108),(R (R Z6719 u4 4) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z594,Z4964,Z594,Z594⟩,⟨(R u29 Z1507 29),Z5523,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),(R (R Z6846 u4 4) u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨Z936,(R (R Z5081 u20 20) u84 84),Z936,Z936⟩,⟨Z1755,Z5687,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7654,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R (R Z5111 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1818,Z5733,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7792,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,(R (R Z4768 u20 20) u84 84),Z299,Z299⟩,⟨(R (R Z1252 u84 84) u120 120),Z5259,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),(R (R Z6008 u4 4) u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2971⟩,⟨⟨Z504,Z4887,Z504,Z504⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R (R Z6761 u4 4) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3208⟩,⟨⟨Z722,Z4995,Z722,Z722⟩,⟨(R u29 Z1564 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6876 u4 4) u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5785 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z4792 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1317,(R (R Z5303 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3015⟩,⟨⟨Z541,Z4916,Z541,Z541⟩,⟨(R Z1460 u84 84),Z5452,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2299 45),(R (R Z6803 u4 4) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3274⟩,⟨⟨(R u16 Z784 16),Z5022,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,Z5606,Z1604,Z1604⟩,⟨(R Z2482 u108 108),Z7011,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5182,Z1155,Z1155⟩,⟨Z1945,(R (R Z5849 u56 56) u120 120),Z1945,Z1945⟩,Z2768⟩,⟨⟨Z395,Z4821,Z395,Z395⟩,⟨Z1347,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),Z1347,Z1347⟩,⟨(R u44 Z2152 44),Z6516,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3082 124)⟩,⟨⟨Z562,(R (R Z4941 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1495 93),Z5497,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z6830 u4 4) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨Z901,Z5059,Z901,Z901⟩,⟨(R Z1658 u80 80),Z5654,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z7511,Z2522,Z2522⟩,Z3639⟩⟩,⟨⟨⟨Z282,(R (R Z4747 u56 56) u120 120),Z282,Z282⟩,⟨Z1199,(R (R Z5218 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1973,(R (R Z5968 u4 4) u68 68),Z1973,Z1973⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z478,Z4848,Z478,Z478⟩,⟨Z1381,(R (R Z5375 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u44 Z2191 44),(R (R Z6727 u4 4) u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4968,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5531,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R (R Z6851 u4 4) u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3464⟩,⟨⟨Z980,(R (R Z5087 u20 20) u84 84),Z980,Z980⟩,⟨(R Z1760 u97 97),(R (R Z5694 u56 56) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2555 113),Z7692,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3795,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1107,Z5118,Z1107,Z1107⟩,⟨Z1824,(R (R Z5739 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z7845,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4775,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1281 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),(R (R Z6016 u4 4) u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2979⟩,⟨⟨Z509,Z4896,Z509,Z509⟩,⟨Z1425,(R (R Z5427 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u44 Z2243 44),(R (R Z6768 u4 4) u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3234⟩,⟨⟨Z767,Z5001,Z767,Z767⟩,⟨(R u29 Z1568 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R (R Z6882 u4 4) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,Z5146,Z1136,Z1136⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5801,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u16 Z355 16),Z4800,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1328,(R (R Z5309 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6356,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3026 124)⟩,⟨⟨Z545,(R (R Z4921 u20 20) u84 84),Z545,Z545⟩,⟨(R u29 Z1483 29),Z5459,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R (R Z6813 u4 4) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u16 Z788 16),Z5036,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1624,Z5620,Z1624,Z1624⟩,⟨(R (R Z2486 u80 80) u108 108),Z7113,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z5192,Z1177,Z1177⟩,⟨Z1950,Z5862,Z1950,Z1950⟩,Z2780⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4827,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1353,(R (R Z5345 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2171,Z6668,Z2171,Z2171⟩,(R u124 Z3089 124)⟩,⟨⟨(R u44 Z569 44),Z4952,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1499 93),Z5502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R (R Z6836 u4 4) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R Z908 u17 17),Z5067,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1736 u33 33),Z5661,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2526 49),Z7570,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩⟩,⟨⟨⟨Z287,(R (R Z4752 u20 20) u84 84),Z287,Z287⟩,⟨Z1204,Z5229,Z1204,Z1204⟩,⟨(R u39 Z1978 39),(R (R Z5980 u4 4) u68 68),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z489,Z4854,Z489,Z489⟩,⟨Z1389,(R (R Z5383 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u44 Z2199 44),(R (R Z6740 u4 4) u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4975 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5536,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R (R Z6855 u4 4) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5093,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1765,(R (R Z5704 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2575,Z7735,Z2575,Z2575⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1117,Z5127,Z1117,Z1117⟩,⟨(R u44 Z1832 44),Z5746,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2617 113)⟩,⟨⟨Z331,(R (R Z4780 u56 56) u120 120),Z331,Z331⟩,⟨(R u93 Z1293 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R (R Z6024 u4 4) u68 68),Z2067,Z2067⟩,(R u124 Z2986 124)⟩,⟨⟨Z518,Z4903,Z518,Z518⟩,⟨(R u124 Z1443 124),Z5437,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2249 44),(R (R Z6773 u4 4) u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3258⟩,⟨⟨(R Z774 u80 80),Z5006,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z6909,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z5159,Z1143,Z1143⟩,⟨(R (R Z1920 u97 97) u103 103),Z5810,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z363,Z4806,Z363,Z363⟩,⟨Z1332,(R (R Z5316 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u44 Z2138 44),Z6429,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3031 124)⟩,⟨⟨Z550,Z4928,Z550,Z550⟩,⟨(R u93 Z1487 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z6820 u4 4) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u16 Z792 16),(R (R Z5043 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1637,Z5636,Z1637,Z1637⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7163,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3613⟩⟩,⟨⟨⟨Z262,Z4736,Z262,Z262⟩,⟨Z1183,(R (R Z5197 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1961,(R (R Z5874 u4 4) u68 68),Z1961,Z1961⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z4834 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R Z5363 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2182,Z6705,Z2182,Z2182⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u16 Z577 16),Z4956,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1503 29),Z5510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),(R (R Z6842 u4 4) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5072,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1751,Z5674,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z7639,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩⟩,⟨⟨⟨Z291,Z4757,Z291,Z291⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨(R u39 Z1989 39),(R (R Z5988 u4 4) u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z496,(R (R Z4864 u56 56) u120 120),Z496,Z496⟩,⟨Z1402,(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),Z1402,Z1402⟩,⟨Z2209,(R (R Z6750 u4 4) u68 68),Z2209,Z2209⟩,Z3181⟩,⟨⟨Z671,Z4982,Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R (R Z6861 u4 4) u68 68),Z2382,Z2382⟩,Z3496⟩,⟨⟨(R u29 Z1050 29),Z5100,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1800,Z5716,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7740,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3763,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1082 93),Z5106,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5723,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7770,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,(R (R Z4764 u56 56) u120 120),Z296,Z296⟩,⟨(R (R Z1249 u84 84) u120 120),Z5247,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2002 39),(R (R Z5998 u4 4) u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z2967 u60 60)⟩,⟨⟨Z501,Z4875,Z501,Z501⟩,⟨Z1410,(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),Z1410,Z1410⟩,⟨Z2235,(R (R Z6758 u4 4) u68 68),Z2235,Z2235⟩,Z3205⟩,⟨⟨(R Z719 u80 80),Z4990,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6873 u4 4) u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5137,Z1125,Z1125⟩,⟨Z1856,(R (R Z5770 u56 56) u120 120),Z1856,Z1856⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z347,(R (R Z4787 u20 20) u84 84),Z347,Z347⟩,⟨Z1311,Z5297,Z1311,Z1311⟩,⟨(R (R Z2079 u103 103) u120 120),Z6084,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z2997⟩,⟨⟨Z531,Z4910,Z531,Z531⟩,⟨(R u124 Z1452 124),Z5448,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2260 44),(R (R Z6794 u4 4) u68 68),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3264⟩,⟨⟨(R u16 Z781 16),Z5012,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5602,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2455 16),Z6981,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5176,Z1148,Z1148⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,Z2742⟩,⟨⟨Z382,Z4815,Z382,Z382⟩,⟨Z1343,(R (R Z5329 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2146,Z6484,Z2146,Z2146⟩,Z3051⟩,⟨⟨Z559,Z4936,Z559,Z559⟩,⟨(R u93 Z1492 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z6826 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3324⟩,⟨⟨(R u16 Z797 16),(R (R Z5053 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1655 u80 80),(R (R Z5648 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z7373,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨Z276,Z4742,Z276,Z276⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨Z1969,(R (R Z5962 u4 4) u68 68),Z1969,Z1969⟩,Z2831⟩,⟨⟨Z471,Z4842,Z471,Z471⟩,⟨Z1369,(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨Z2187,(R (R Z6720 u4 4) u68 68),Z2187,Z2187⟩,Z3105⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4965,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1508 29),Z5525,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R (R Z6847 u4 4) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5083 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1756,(R (R Z5689 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7662,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5113,Z1095,Z1095⟩,⟨(R u44 Z1820 44),(R (R Z5734 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),Z7796,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z4770,Z300,Z300⟩,⟨(R (R Z1253 u84 84) u120 120),Z5261,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z6010 u4 4) u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2973 124)⟩,⟨⟨Z506,Z4888,Z506,Z506⟩,⟨Z1414,Z5421,Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R (R Z6762 u4 4) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3209⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5575,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6877 u4 4) u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3533⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3855,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1133,Z5142,Z1133,Z1133⟩,⟨(R (R Z1869 u68 68) u108 108),Z5796,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u124 Z2668 124)⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,Z5305,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3018⟩,⟨⟨Z542,(R (R Z4917 u56 56) u120 120),Z542,Z542⟩,⟨(R u29 Z1477 29),Z5455,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R (R Z6804 u4 4) u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3280⟩,⟨⟨(R u16 Z785 16),(R (R Z5025 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z7027,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R (R Z5183 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1946,Z5852,Z1946,Z1946⟩,Z2769⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z4822 u56 56) u120 120),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1348,(R (R Z5340 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2156,Z6548,Z2156,Z2156⟩,(R u124 Z3083 124)⟩,⟨⟨Z563,(R (R Z4946 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1496 93),Z5498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R (R Z6831 u4 4) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5060,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7517,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨Z284,Z4749,Z284,Z284⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨Z1974,(R (R Z5974 u4 4) u68 68),Z1974,Z1974⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z483,Z4849,Z483,Z483⟩,⟨Z1382,(R (R Z5376 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u44 Z2192 44),(R (R Z6729 u4 4) u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4970,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5532,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R (R Z6852 u4 4) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5089,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z5696,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2556 113),Z7697,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z1108,Z5121,Z1108,Z1108⟩,⟨(R u44 Z1826 44),Z5742,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u39 Z320 39),Z4777,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1286 93),Z5267,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2039 39),(R (R Z6018 u4 4) u68 68),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2983 124)⟩,⟨⟨Z510,Z4897,Z510,Z510⟩,⟨(R (R Z1437 u20 20) u60 60),Z5432,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),(R (R Z6769 u4 4) u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3235⟩,⟨⟨(R Z771 u80 80),Z5002,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R (R Z6883 u4 4) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1137,Z5147,Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R (R Z5803 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2705⟩,⟨⟨Z356,Z4801,Z356,Z356⟩,⟨Z1329,Z5312,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6384,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z546,Z4923,Z546,Z546⟩,⟨(R u93 Z1484 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z6817 u4 4) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z5038 u56 56) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1625 16),(R (R Z5621 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7114,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3594⟩⟩,⟨⟨⟨Z244,Z4733,Z244,Z244⟩,⟨Z1180,(R (R Z5193 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1951,(R (R Z5864 u56 56) u120 120),Z1951,Z1951⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4829,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),Z1354,Z1354⟩,⟨Z2172,Z6672,Z2172,Z2172⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 Z571 16),Z4953,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1500,(R (R Z5504 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R (R Z6838 u4 4) u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3413⟩,⟨⟨Z926,Z5068,Z926,Z926⟩,⟨(R Z1737 u33 33),Z5662,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2528 49),Z7633,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩,⟨⟨⟨Z288,Z4753,Z288,Z288⟩,⟨Z1209,(R (R Z5231 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u39 Z1983 39),(R (R Z5982 u4 4) u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z491,(R (R Z4855 u56 56) u120 120),Z491,Z491⟩,⟨Z1394,(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120),Z1394,Z1394⟩,⟨Z2204,(R (R Z6743 u4 4) u68 68),Z2204,Z2204⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4977,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R Z6857 u4 4) u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3491⟩,⟨⟨(R Z988 u81 81),Z5095,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u39 Z1770 39),Z5710,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z7736,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z5129,Z1119,Z1119⟩,⟨(R u44 Z1835 44),(R (R Z5748 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2626⟩,⟨⟨Z332,Z4782,Z332,Z332⟩,⟨(R u93 Z1299 93),Z5283,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2069,(R (R Z6026 u4 4) u68 68),Z2069,Z2069⟩,(R u124 Z2987 124)⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨Z1445,Z5438,Z1445,Z1445⟩,⟨(R u44 Z2251 44),(R (R Z6774 u4 4) u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3259⟩,⟨⟨Z776,Z5007,Z776,Z776⟩,⟨(R u93 Z1583 93),Z5596,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6912,Z2435,Z2435⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,(R (R Z5161 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1924,(R (R Z5812 u56 56) u120 120),Z1924,Z1924⟩,(R u113 Z2719 113)⟩,⟨⟨(R u16 Z367 16),Z4808,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1333,(R (R Z5318 u20 20) u84 84),Z1333,Z1333⟩,⟨(R u44 Z2139 44),Z6434,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3032 124)⟩,⟨⟨Z551,Z4930,Z551,Z551⟩,⟨(R u93 Z1488 93),Z5474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z6821 u4 4) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3306⟩,⟨⟨(R u16 Z793 16),Z5045,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1639,(R (R Z5639 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z7244,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨Z263,Z4737,Z263,Z263⟩,⟨Z1184,(R (R Z5202 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1962,(R (R Z5954 u4 4) u68 68),Z1962,Z1962⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5364 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6712,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4957,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1504 29),Z5512,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R (R Z6843 u4 4) u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5073 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1752,Z5675,Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z7642,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩⟩,⟨⟨⟨Z292,Z4758,Z292,Z292⟩,⟨Z1230,Z5238,Z1230,Z1230⟩,⟨(R u39 Z1996 39),(R (R Z5990 u4 4) u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z497,Z4869,Z497,Z497⟩,⟨Z1406,(R (R Z5401 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2215,(R (R Z6752 u4 4) u68 68),Z2215,Z2215⟩,Z3182⟩,⟨⟨Z696,Z4984,Z696,Z696⟩,⟨(R u93 Z1536 93),Z5552,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R (R Z6862 u4 4) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩,⟨⟨(R u29 Z1051 29),Z5101,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1801,Z5718,Z1801,Z1801⟩,⟨(R u49 Z2586 49),Z7742,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5108,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u97 97),Z5724,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2591 49),Z7775,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z297,Z4766,Z297,Z297⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5254 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2003 39),(R (R Z6000 u4 4) u68 68),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z2968 u60 60)⟩,⟨⟨Z502,Z4884,Z502,Z502⟩,⟨Z1411,(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),Z1411,Z1411⟩,⟨(R Z2236 u108 108),(R (R Z6759 u4 4) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3206⟩,⟨⟨(R Z720 u80 80),Z4991,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5570,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z6874 u4 4) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5138,Z1127,Z1127⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5775 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z4788 u20 20) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1315,(R (R Z5299 u56 56) u120 120),Z1315,Z1315⟩,⟨(R (R Z2080 u103 103) u120 120),Z6118,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2999⟩,⟨⟨Z536,Z4912,Z536,Z536⟩,⟨(R u124 Z1455 124),Z5449,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6801 u4 4) u68 68),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3267⟩,⟨⟨(R u16 Z782 16),(R (R Z5017 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2469,Z6987,Z2469,Z2469⟩,Z3570⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3880,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1149,(R (R Z5179 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1940,(R (R Z5843 u56 56) u120 120),Z1940,Z1940⟩,Z2754⟩,⟨⟨Z383,Z4817,Z383,Z383⟩,⟨Z1344,(R (R Z5333 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u44 Z2150 44),Z6489,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z560,(R (R Z4939 u20 20) u84 84),Z560,Z560⟩,⟨(R u93 Z1493 93),Z5493,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z6827 u4 4) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩,⟨⟨Z883,Z5056,Z883,Z883⟩,⟨(R Z1656 u80 80),(R (R Z5649 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),Z7376,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩,⟨⟨⟨Z277,Z4744,Z277,Z277⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨Z1971,(R (R Z5964 u4 4) u68 68),Z1971,Z1971⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z472,(R (R Z4845 u56 56) u120 120),Z472,Z472⟩,⟨Z1370,(R (R Z5371 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R (R Z6723 u4 4) u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4966,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R (R Z6848 u4 4) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R u113 Z2553 113),Z7663,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5114,Z1101,Z1101⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7811,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4771,Z308,Z308⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨(R u39 Z2034 39),(R (R Z6012 u4 4) u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z507,(R (R Z4890 u56 56) u120 120),Z507,Z507⟩,⟨Z1416,Z5424,Z1416,Z1416⟩,⟨(R Z2240 u108 108),(R (R Z6763 u4 4) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3211⟩,⟨⟨(R u16 Z729 16),(R (R Z4998 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1566 29),Z5576,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R (R Z6879 u4 4) u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3856,Z88,Z88⟩,⟨Z1134,Z5143,Z1134,Z1134⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5798 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z352 u103 103),(R (R Z4797 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z5306,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z543,Z4919,Z543,Z543⟩,⟨(R u29 Z1478 29),Z5457,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2312 45),(R (R Z6805 u4 4) u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u16 Z786 16),Z5027,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u16 Z1620 16),(R (R Z5613 u56 56) u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7103,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5188 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1947,(R (R Z5858 u56 56) u120 120),Z1947,Z1947⟩,Z2777⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4824,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1349,(R (R Z5341 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2161,Z6572,Z2161,Z2161⟩,(R u124 Z3085 124)⟩,⟨⟨Z564,(R (R Z4947 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1497 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (R Z6834 u4 4) u68 68),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5062,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z7518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨Z285,Z4750,Z285,Z285⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨Z1975,(R (R Z5976 u4 4) u68 68),Z1975,Z1975⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z486,Z4850,Z486,Z486⟩,⟨Z1383,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z1383,Z1383⟩,⟨(R u44 Z2197 44),(R (R Z6736 u4 4) u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4972,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5533,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R (R Z6853 u4 4) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5090,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z5697,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2557 113),Z7726,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z5123 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u44 Z1829 44),(R (R Z5743 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2615 113)⟩,⟨⟨Z328,Z4778,Z328,Z328⟩,⟨(R u93 Z1287 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R (R Z6020 u4 4) u68 68),Z2043,Z2043⟩,(R u124 Z2984 124)⟩,⟨⟨Z511,(R (R Z4899 u56 56) u120 120),Z511,Z511⟩,⟨Z1440,Z5433,Z1440,Z1440⟩,⟨(R u44 Z2246 44),(R (R Z6770 u4 4) u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3237⟩,⟨⟨(R Z772 u80 80),Z5003,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5586,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z6896,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5153 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5806,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z357,Z4802,Z357,Z357⟩,⟨Z1330,(R (R Z5313 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2133 u97 97),Z6392,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3029 124)⟩,⟨⟨Z547,Z4924,Z547,Z547⟩,⟨(R u93 Z1485 93),Z5462,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z6818 u4 4) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3300⟩,⟨⟨(R u16 Z790 16),Z5040,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),Z5632,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2490 49),Z7124,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩⟩,⟨⟨⟨Z247,Z4734,Z247,Z247⟩,⟨Z1181,(R (R Z5194 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4831,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5352 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2179,Z6673,Z2179,Z2179⟩,(R u124 Z3093 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4954,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1501 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R (R Z6839 u4 4) u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨Z927,(R (R Z5069 u56 56) u120 120),Z927,Z927⟩,⟨Z1749,(R (R Z5668 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z7634,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩⟩,⟨⟨⟨Z289,Z4754,Z289,Z289⟩,⟨Z1215,Z5233,Z1215,Z1215⟩,⟨(R u39 Z1984 39),(R (R Z5984 u4 4) u68 68),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z492,Z4857,Z492,Z492⟩,⟨Z1395,(R (R Z5389 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2205,(R (R Z6744 u4 4) u68 68),Z2205,Z2205⟩,Z3169⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4978,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5540,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),(R (R Z6858 u4 4) u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3493⟩,⟨⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R Z1789 u33 33),Z5711,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2577 49),Z7737,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1120,Z5132,Z1120,Z1120⟩,⟨Z1845,(R (R Z5749 u56 56) u120 120),Z1845,Z1845⟩,Z2628⟩,⟨⟨Z334,Z4783,Z334,Z334⟩,⟨(R Z1304 u81 81),Z5284,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2071,(R (R Z6028 u4 4) u68 68),Z2071,Z2071⟩,(R u124 Z2988 124)⟩,⟨⟨Z522,(R (R Z4905 u20 20) u84 84),Z522,Z522⟩,⟨(R u124 Z1446 124),(R (R Z5439 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2253 44),(R (R Z6775 u4 4) u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3260⟩,⟨⟨(R u16 Z778 16),(R (R Z5008 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),Z5597,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2452 44),Z6914,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,Z5164,Z1145,Z1145⟩,⟨Z1930,(R (R Z5813 u56 56) u120 120),Z1930,Z1930⟩,(R u113 Z2720 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4809 u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1335,(R (R Z5320 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u44 Z2140 44),Z6440,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 Z3033 124)⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6823 u4 4) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u16 Z794 16),Z5046,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1650,Z5641,Z1650,Z1650⟩,⟨(R u113 Z2507 113),Z7253,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨Z267,Z4738,Z267,Z267⟩,⟨Z1190,(R (R Z5203 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1963,(R (R Z5956 u4 4) u68 68),Z1963,Z1963⟩,Z2787⟩,⟨⟨(R u65 Z447 65),Z4837,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R (R Z5366 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2184 u108 108),(R (R Z6713 u4 4) u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u44 Z581 44),Z4959,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1505 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),(R (R Z6844 u4 4) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5075 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1753,(R (R Z5676 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z7643,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3679⟩⟩,⟨⟨⟨Z293,Z4759,Z293,Z293⟩,⟨Z1235,(R (R Z5243 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u39 Z1998 39),(R (R Z5992 u4 4) u68 68),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2942⟩,⟨⟨Z498,Z4871,Z498,Z498⟩,⟨Z1407,(R (R Z5403 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2229,(R (R Z6753 u4 4) u68 68),Z2229,Z2229⟩,Z3183⟩,⟨⟨Z714,Z4985,Z714,Z714⟩,⟨Z1552,(R (R Z5555 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6869 u4 4) u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3501⟩,⟨⟨(R u93 Z1070 93),Z5103,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z5719,Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z7747,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30651 ok30651)
