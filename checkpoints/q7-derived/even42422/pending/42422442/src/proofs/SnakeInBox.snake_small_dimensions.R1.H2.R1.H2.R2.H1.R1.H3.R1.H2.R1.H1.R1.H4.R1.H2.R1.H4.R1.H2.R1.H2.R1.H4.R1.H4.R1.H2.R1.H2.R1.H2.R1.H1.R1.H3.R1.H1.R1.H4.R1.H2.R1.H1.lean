import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698305241579536) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 131951999451166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 972862741059141644) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 666610815545278478) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 711647908646338576) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686701) (lf 7822203208151649861676) (lf 7583686701) (lf 7583686701)) (node (lf 102762974726248130400632852) (lf 828752501791981604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 9076861015148939018260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 112162266251316) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 1153059506604736582) (lf 1826971) (lf 1826971)) (node (lf 70927023841393) (lf 9076689887159191650340) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 123158993305676) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 9076770970644182138950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 900815587817930792) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925323) (lf 891797947900542990) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1062927584633421838) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961376916589078724614) (lf 1008885487810969616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7583834129) (lf 7896125292435443646508) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151126) (lf 1107975678689460260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 7969822184643240591382) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 112162400469046) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1130534362850115672) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686273) (lf 9076843009546522525732) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552459918) (lf 7084324430306089467934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 1099008059235991632) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355786375) (lf 954857689941966892) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1008911876090232872) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 1130504671472320532) (lf 16040681615) (lf 16040681615)) (node (lf 132507192090799) (lf 8560027921910960783380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480967) (lf 95667175669776) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 8855256906177794457646) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1130534359494672422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153003976569520150) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 95667980976156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 8855392024062220468288) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1108015261108060268) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 8560262118987189125158) (lf 3211529) (lf 3211529))) (node (node (lf 6509797393) (lf 8855247890182446678046) (lf 6509797393) (lf 6509797393)) (node (lf 581699) (lf 891797947497889800) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 972852292208951304) (lf 16040927463) (lf 16040927463)) (lf 3514795))) (node (node (node (lf 13422952585) (lf 15033720928) (lf 13422952585) (lf 13422952585)) (node (lf 7449468943) (lf 14227767336) (lf 7449468943) (lf 7449468943)) (node (lf 12396644407632368042000) (lf 747682760361295894) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8657969263) (lf 8560181044298291658772) (lf 8657969263) (lf 8657969263))) (node (node (lf 5435957261) (lf 9298023783451228373008) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8855446057362144362542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687700) (lf 1130538758749208632) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345000124) (lf 8560036937906308562980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 466965) (lf 9371810766343270563868) (lf 466965) (lf 466965)) (node (lf 1548349) (lf 9372081002112122585152) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 7305577260705321746440) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 9076770962947600744504) (lf 3178789) (lf 3178789))) (node (node (lf 98967590576290) (lf 7896107270340352737310) (lf 98967590576290) (lf 98967590576290)) (node (lf 15503794375) (lf 1153006725885853704) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 9445795890026731372552) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3187075)))) (node (node (node (node (lf 90119) (lf 734173611149213724) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 1062934733606715404) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 6789140487533087719438) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 6715326490739862650896) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362461201) (lf 98967589650476) (lf 4362461201) (lf 4362461201)) (node (lf 121510599237781) (lf 90170356006948) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 6125057705276382412822) (lf 7986913395) (lf 7986913395))) (node (node (lf 3557007381) (lf 139647641436176) (lf 3557007381) (lf 3557007381)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 138004279394384) (lf 2056395) (lf 2056395)) (node (lf 70927023743041) (lf 1071946878650286116) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 121506572181645) (lf 783713199668396062) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 138552156323916) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 9076861042636729712710) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (node (lf 7046766601) (lf 11677319208) (lf 7046766601) (lf 7046766601)) (node (lf 12249052440094493458444) (lf 972862741193359374) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9298240007368016167116) (lf 6789077440436839301140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96216999387275) (lf 7084324422609508073488) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124835160998084624) (lf 117659287601196) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 122610110881991) (lf 1130504672680280102) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 9002839852772854530070) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5838921751) (lf 954848888546983964) (lf 5838921751) (lf 5838921751)) (node (lf 3825639465) (lf 9371954895824997842998) (lf 3825639465) (lf 3825639465)) (node (lf 16980353237) (lf 1062977065811017832) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124345024) (lf 8560118003799113007142) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 4362330141) (lf 8855211861385427648542) (lf 4362330141) (lf 4362330141)) (node (lf 1581121) (lf 698134917183275016) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 7969822176946659196936) (lf 16443547813) (lf 16443547813)) (node (lf 3342673) (lf 8707908156658962727000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 1144019866924613672) (lf 103915460010125) (lf 103915460010125)) (node (lf 122059348295822) (lf 137998642053140) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 747678907372978196) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 7896071250339426730030) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 1153012774474874918) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8707908120375079010326) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551422750854) (lf 98966515908636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 8855401031261475225664) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1153059509289091182) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 9445777892120896274470) (lf 3244301) (lf 3244301))) (node (node (lf 6510092305) (lf 7527091324072197799966) (lf 6510092305) (lf 6510092305)) (node (lf 125358554317000) (lf 972862740790706184) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577847527) (lf 1098953083654373384) (lf 16577847527) (lf 16577847527)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 5829873768000938803216) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1135024762163740712) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 1130512368188047382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194665) (lf 972858889278717972) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 109960827043856) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 972886381565771846) (lf 761931) (lf 761931)) (node (lf 70927023792239) (lf 9445480653445977653284) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 5973155861) (lf 112160655638556) (lf 5973155861) (lf 5973155861)) (node (lf 4094009373) (lf 8265105225299742343240) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668568) (lf 8707529810309797806088) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 9445777902016500924472) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 8855355976573503766558) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1130484879725854732) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960214593576) (lf 675616915288408076) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 810737553593761820) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 900814488306286632) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147913) (lf 1098963530625744908) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 8560027918612425900046) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 86871082516496) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020234769) (lf 8855301941074556616748) (lf 3020234769) (lf 3020234769)) (node (lf 14832803989) (lf 1044925283906158628) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 8560027923010472411158) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 6641539521041959993372) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 138004682096720) (lf 6510321741) (lf 6510321741)) (node (lf 70926889394241) (lf 8560262117887677497380) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 990895282651873420) (lf 918821190502776862) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 123159530176596) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 9076536749378697986056) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1098997064119550032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 123156241842216) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 1008905279020367912) (lf 11611234443) (lf 11611234443)) (node (lf 13758980237) (lf 1071941932995690510) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 8559964871516177481748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956871) (lf 94567664025616) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 137999850012710) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 8707754997987748134934) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1144000075715117084) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 7822338327135587500096) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 1099005862830047336) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 891803991053746214) (lf 3162371) (lf 3162371))) (node (node (lf 794655) (lf 7084333437505344225310) (lf 794655) (lf 794655)) (node (lf 141300197744825) (lf 1130484879457419272) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 9002839845076273135624) (lf 7986815079) (lf 7986815079)) (node (lf 3359063) (lf 8781713156148537688168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751602697) (lf 1080962877555081268) (lf 2751602697) (lf 2751602697)) (node (lf 846771849111306380) (lf 13422362664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978770662473870) (lf 1130533258775068692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 828743700665794580) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973577) (lf 7084369458605781860368) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447589) (lf 9371810776238875213870) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 138001057972280) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 8781713111068560949270) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5972877333) (lf 7379562406379015110684) (lf 5972877333) (lf 5972877333)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 9445624779629170049080) (lf 3326223) (lf 3326223))) (node (node (lf 1368227) (lf 7527136360068471586846) (lf 1368227) (lf 1368227)) (node (lf 15302557900) (lf 1062934733338279944) (lf 15302557900) (lf 15302557900)) (node (lf 16577781927) (lf 8707836055084459556872) (lf 16577781927) (lf 16577781927)) (lf 3244399))) (node (node (node (lf 24740957888523) (lf 7379400270195359711248) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 1144037459110920232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1044920335768289302) (lf 14295916691) (lf 14295916691)) (node (lf 8657969257) (lf 1098959680724140052) (lf 8657969257) (lf 8657969257))) (node (node (lf 79724123619464) (lf 112159850332176) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508503) (lf 7822284277342989189172) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1062958374113345606) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 8560118002699601379364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5973155849) (lf 8855392004271011168284) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 9371954905720602493000) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 6789077433839769534472) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 972886377069412422) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 116558836432926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 747682759690207244) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 6789149493632830849036) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539325)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (node (lf 3825541157) (lf 11543085096) (lf 3825541157) (lf 3825541157)) (node (lf 128107668906121) (lf 698140415144149006) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091621) (lf 9076536752677232869390) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828892453707914) (lf 810727101253877776) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583670289) (lf 8265042159511796252716) (lf 7583670289) (lf 7583670289)) (node (lf 65426915254343) (lf 1071946881670430756) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 9445471638550141501462) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 98966516703378) (lf 7895918118056491204636) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 7896107283534492270646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1130531064315183192) (lf 8389369933) (lf 8389369933)) (node (lf 141304358904033) (lf 9076770951952484466724) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 86441664369572064459407374) (lf 10603528222) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 139652339056726) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 747672310303211528) (lf 15906709733) (lf 15906709733)) (node (lf 3227975) (lf 1071984262045827152) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 783720904101576748) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 900819985864507432) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 698140415546802196) (lf 15906480269) (lf 15906480269)) (node (lf 13503584177088541573222) (lf 6125057704176870785044) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96217938911371) (lf 7084333429808762830864) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 8264952088618760306734) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1130531060959739942) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365750) (lf 1044917583902015510) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118208171532423) (lf 94568469331996) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 112163071557696) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 1153059508886437992) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 1062940778772955174) (lf 3318163) (lf 3318163))) (node (node (lf 237585) (lf 95668115193886) (lf 237585) (lf 237585)) (node (lf 1153027620231151800) (lf 747682759421771784) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 7969885227341442498568) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 9003083094431732973676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 13690830888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 1130537656821645332) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957263) (lf 7527136352371890192400) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 8265096203806836424750) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 1130533261190987832) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852565098911132447113276) (lf 6789149506826970382372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825393673) (lf 8265006121918684200988) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 9298239982621621616704) (lf 1400987) (lf 1400987)) (node (lf 8657838161) (lf 8559919828922833928200) (lf 8657838161) (lf 8657838161)) (node (lf 3490077) (lf 1098979471933440056) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 8855301933377975222302) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 1098963530357309448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 9445777875628221857800) (lf 62129454227529) (lf 62129454227529)) (lf 3195253))) (node (node (node (lf 42334217707533) (lf 8855139796094808195088) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 16912449576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771796639890) (lf 1130538756467507222) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363565) (lf 8707908119275567382548) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731932296) (lf 116557896908816) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407757334) (lf 9371810779537410097204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 7969885242734605287460) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 8855446047466539712540) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 9372081006510169096264) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 8707538817509052563464) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 1098987168514834502) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 8855446048566051340318) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 891797947766325260) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 972854491232206860) (lf 7449976939) (lf 7449976939)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 9298239963929923944478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1130522263121756172) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 9002677718788222386190) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 6346391609265000529936) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362461225) (lf 7895990184446622285868) (lf 4362461225) (lf 4362461225)) (node (lf 14564368595) (lf 1130504672546062372) (lf 14564368595) (lf 14564368595)) (node (lf 140753663541480) (lf 9445795896623801139220) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8265096207105371308084) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 118757658394704) (lf 1728715) (lf 1728715)) (node (lf 70927023841377) (lf 972867685371740196) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1946329101) (lf 138548935098396) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 8707908146763358076998) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 963865983540641832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 1130512367651176462) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 8707908115977032499214) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448974183116652550) (lf 1080943082922639376) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215908652483279650832) (lf 8265060173910305767468) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 119311441748167) (lf 1153011674963247140) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 8560117995003019984918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080563219) (lf 783712100156768284) (lf 2080563219) (lf 2080563219)) (node (lf 3825655849) (lf 8855401025763917086774) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 1130537661385048152) (lf 16980386013) (lf 16980386013)) (node (lf 141304224555201) (lf 9445777891021384646692) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 7527046288075924013086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 138554572243056) (lf 12819226783) (lf 12819226783)) (node (lf 1941733) (lf 9445480638052814864392) (lf 1941733) (lf 1941733)) (node (lf 3178833) (lf 1108015258624950352) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134610055) (lf 1080958479508570156) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 1080969471201902632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966907023) (lf 891797948303196180) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 8707601874500905631764) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 9297942718657935556624) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1130537658029604902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 8707836062781040951318) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 7084360458003596869660) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 116561118134336) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 1130538762238869612) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 9002983976757023670310) (lf 3227913) (lf 3227913))) (node (node (lf 532497) (lf 98966650126366) (lf 532497) (lf 532497)) (node (lf 14295867593) (lf 1130512367248523272) (lf 14295867593) (lf 14295867593)) (node (lf 16577798375) (lf 1044909887320621064) (lf 16577798375) (lf 16577798375)) (lf 3178857))) (node (node (node (lf 1006739467) (lf 1135030262339436640) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 1008923970718318632) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716465226405969936) (lf 1130494776001740822) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211025) (lf 8707754996888236507156) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957261) (lf 9371810759746200797200) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647496) (lf 1153059505665212472) (lf 119311374647496) (lf 119311374647496)) (node (lf 9445872513899808129212) (lf 8707610890496253411364) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 729109) (lf 109961632350236) (lf 729109) (lf 729109)) (node (lf 4094074925) (lf 112163608428616) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 666607517010395144) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 8707908139066776682552) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682631049378) (lf 109961766567966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 1153059502443986952) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 666609716033650700) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666974236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 783720896249823272) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 1130533258238197772) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 7305649321597894688782) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 7084261372214724771856) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834159) (lf 7527136367765052981292) (lf 7583834159) (lf 7583834159)) (node (lf 16443449557) (lf 137999715794980) (lf 16443449557) (lf 16443449557)) (node (lf 16577896691) (lf 7305649325995941199894) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 711654505716105244) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 129752774836304) (lf 1663131) (lf 1663131)) (node (lf 70927023611969) (lf 1098968476817162276) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 846763051944411276) (lf 819741997224230942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 139651667968076) (lf 4228309039) (lf 4228309039)) (node (lf 1089999768121016482) (lf 8560027915313891016712) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3506487) (lf 1044953867785797712) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 1134996726899245086) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 819754091852234792) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124497688531386380) (lf 1044920335231418382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167084) (lf 7305586274501646270484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 7379472327789397770256) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 891803996086911014) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 9076626829067826954262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 1008892084880736284) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543145) (lf 131953610063926) (lf 4362543145) (lf 4362543145)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124213952) (lf 8707691956389057855526) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 6509813789) (lf 94568603549726) (lf 6509813789) (lf 6509813789)) (node (lf 532537) (lf 1130480481410842632) (lf 532537) (lf 532537)) (node (lf 1876133) (lf 8560117987306438590472) (lf 1876133) (lf 1876133)) (node (lf 3391829) (lf 9076843038133824847960) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 963880277192015912) (lf 130304812884133) (lf 130304812884133)) (node (lf 130855441318030) (lf 1044920335634071572) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718443) (lf 8707610881700160389140) (lf 17114718443) (lf 17114718443))) (node (node (lf 9346855575561) (lf 7822230214356251344912) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 8265006131814288850990) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1153059504457252902) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 8781695096670051434518) (lf 2056427) (lf 2056427))) (node (node (lf 188437) (lf 7084369465202851627036) (lf 188437) (lf 188437)) (node (lf 1564851) (lf 117660629778496) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1130538762775740532) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383))) (node (node (lf 303139) (lf 8855256897381701435422) (lf 303139) (lf 303139)) (node (lf 14228750536) (lf 1130522262853320712) (lf 14228750536) (lf 14228750536)) (node (lf 16040911047) (lf 1107960283043332104) (lf 16040911047) (lf 16040911047)) (lf 3342697))) (node (node (node (lf 11476787339) (lf 702640709391581200) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 1080987063388209192) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 85222218137622) (lf 5839167571) (lf 5839167571)) (node (lf 8657969261) (lf 1044916484390387732) (lf 8657969261) (lf 8657969261))) (node (node (lf 663569) (lf 9298059812248247402512) (lf 663569) (lf 663569)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 1130522267014070342) (lf 680011) (lf 680011)) (node (lf 115457138711704186634616894) (lf 7305739405685070168100) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 466953) (lf 9298077833243826683932) (lf 466953) (lf 466953)) (node (lf 8389107757) (lf 117661166649416) (lf 8389107757) (lf 8389107757)) (node (lf 140752589652184) (lf 9002677715489687502856) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 9076861034940148318264) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 112160789856286) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 698140415009931276) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 738667310071709708) (lf 132506789404873) (lf 132506789404873)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 864780749122306076) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 918828887084204072) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143177) (lf 1107970729880502284) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091627) (lf 8707601871202370748430) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907479523466) (lf 9297870661063897497616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583670313) (lf 105564659515436) (lf 7583670313) (lf 7583670313)) (node (lf 16443416725) (lf 1130531060825522212) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056519836713138) (lf 8707601875600417259542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 7084261378811794538524) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 138005084799056) (lf 8389402717) (lf 8389402717)) (node (lf 70926084087873) (lf 8707836070477622345764) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8117414155484147122316) (lf 963857187447570462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 131955623329876) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 9445471630853560107016) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1108004263508508752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 131952334995496) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 12080021544) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 1130534357884059662) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 8707538824106122330132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938927759) (lf 9297933711458680799248) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 972868789379727398) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 9076689879462610255894) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 7527046286976412385308) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416630964) (lf 7896125303430559924288) (lf 12416630964) (lf 12416630964)) (node (lf 6510338135) (lf 1130537662458789992) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8560181054193896308774) (lf 3187075) (lf 3187075))) (node (node (lf 4362330129) (lf 7527055295275178770462) (lf 4362330129) (lf 4362330129)) (node (lf 141300197728441) (lf 698140414741495816) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 9076626821371245559816) (lf 7047274567) (lf 7047274567)) (node (lf 3424599) (lf 9003074085033454960744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899086345) (lf 12080930868) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674276) (lf 954875276826345512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1071941933398343700) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 7969822183543728963604) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898505) (lf 7527091316375616405520) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 1130522266074546232) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658419772) (lf 9003074039953478221846) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188425) (lf 7527136358968959959068) (lf 188425) (lf 188425)) (node (lf 1466539) (lf 9298167925027583557696) (lf 1466539) (lf 1466539)) (node (lf 70925010280529) (lf 6789032397843495747592) (lf 70925010280529) (lf 70925010280529)) (node (lf 3424537) (lf 972878680488017976) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 7822284265248361283614) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9002983960264349253640) (lf 15503777959) (lf 15503777959)) (lf 3285391))) (node (node (node (lf 42333143932939) (lf 7526974222785304559632) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 16107044904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1062934734277804054) (lf 16309215443) (lf 16309215443)) (node (lf 7584161873) (lf 1107966880113098772) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724123619464) (lf 9298077826646756917264) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 8265006135112823734324) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 8707691955289546227748) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10330573028832359645192) (lf 116558702215196) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953559197) (lf 131954818023496) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 7305586267904576503816) (lf 843843) (lf 843843)) (node (lf 3326247) (lf 1044943972181082182) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 8855401012569777553438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 828739302619283468) (lf 128108541542600) (lf 128108541542600)) (lf 3359103)))) (node (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 1135001672419213352) (lf 2751766537) (lf 2751766537)) (node (lf 1044953874296258696) (lf 738675560569667598) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823949) (lf 828740402130911246) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453732493) (lf 819734300642836496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362412049) (lf 8855337969871575646252) (lf 4362412049) (lf 4362412049)) (node (lf 48934106488855) (lf 1130534359360454692) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 7305658333195195957270) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 116558702747794) (lf 8264852999531353325596) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515577) (lf 8265042165009354391606) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1062968269717995608) (lf 6241755165) (lf 6241755165)) (node (lf 141304358904001) (lf 9445705833427346587684) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 855771350710796430) (lf 1144001175226744862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 131956428636256) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 7969741112153366380552) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 1108013059601662032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 963870381587218472) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 738675560972320788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567834670) (lf 6789140490831622602772) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671480971) (lf 7379481334988652527632) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1062940781927301158) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 1062931982679932950) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782210711) (lf 6641611578635998052380) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 9298077853035035983936) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 1071986464089030764) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 1071947978161913894) (lf 3449251) (lf 3449251))) (node (node (lf 532509) (lf 7084360459103108497438) (lf 532509) (lf 532509)) (node (lf 140750441922748) (lf 1130494775062216712) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 8560181037701221892104) (lf 7986798663) (lf 7986798663)) (node (lf 3375457) (lf 9076870070726705397868) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9664798854) (lf 13423108168) (lf 9664798854) (lf 9664798854)) (node (lf 1433647) (lf 1135019264605519912) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130538756333289492) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211053) (lf 9076626827968315326484) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140957193) (lf 7822284257551779889168) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 8855392014166615818286) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441764553) (lf 1130534360702631992) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224719085) (lf 7305658340891777351716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5972877321) (lf 8855301932278463594524) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 9372026958916594040896) (lf 2056363) (lf 2056363)) (node (lf 106390194929471084095537232) (lf 8707502788712033533960) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522845) (lf 1107986671322398776) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 105563719991326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1130537656016338952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 8781713103371979554824) (lf 57731139051561) (lf 57731139051561)) (lf 3277173))) (node (node (node (lf 42334217805837) (lf 85771570872336) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485289) (lf 17046683688) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 1153059503383511062) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 9003056024455457079316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1107994370387132486) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 8560181053094384680996) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 123155772080156) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 116561923440716) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 8781325793804024987656) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 1107994367903793222) (lf 3244337) (lf 3244337))) (node (node (lf 819750800901554310) (lf 123155906297886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 1098955282677628940) (lf 16040960235) (lf 16040960235)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 864780748316999696) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 9372026940224896368670) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 1044920335097200652) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 6051207674188580175886) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 6420178585559972954128) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154452497) (lf 8264925065921484406828) (lf 3154452497) (lf 3154452497)) (node (lf 119311307530389) (lf 891802896575283236) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663525096) (lf 9076897043945958047764) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 9298239956233342550032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 116560312827956) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 138003205521488) (lf 2056403) (lf 2056403)) (node (lf 70927023841345) (lf 1044925280483409956) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 85837127663780156267462668) (lf 139648446742556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 131955086458956) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9076843028238220197958) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 864780749256523806) (lf 1105927) (lf 1105927)) (node (lf 3825541129) (lf 1008901980485435432) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 85221681266702) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9076842997451894620174) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879765196806) (lf 9664004112) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11216124825265393434640) (lf 8855355984270085161004) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804250415315) (lf 1153059504323035172) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 8707691947592964833302) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691241495) (lf 810733698323644444) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 1130538760896692312) (lf 15101304989) (lf 15101304989)) (node (lf 141303419248833) (lf 9076861023945032040484) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 253981) (lf 7895981169550786134046) (lf 253981) (lf 253981)) (node (lf 17114325167) (lf 139654083887216) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 7305739390291907379208) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 1153051255569743952) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 12885426216) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 1130512368053829652) (lf 16040648847) (lf 16040648847)) (node (lf 132507192058031) (lf 9002749779680795328532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353871) (lf 9371729694952907980816) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 7379562416274619760686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 1107976778201088038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 9002983967960930648086) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 7527082315773431414812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 9371900858127027437632) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1108016360619688046) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 8707908129171172032550) (lf 3293449) (lf 3293449))) (node (node (lf 794641) (lf 7084369466302363254814) (lf 794641) (lf 794641)) (node (lf 15369609417) (lf 85221278613512) (lf 15369609417) (lf 15369609417)) (node (lf 15638257863) (lf 1062924286098538504) (lf 15638257863) (lf 15638257863)) (lf 3211625))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1080981565829988392) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755344) (lf 1130504671606538262) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 70926084186217) (lf 9002902902068126203924) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 139273) (lf 8265042144118633463824) (lf 139273) (lf 139273)) (node (lf 9002839869819446395028) (lf 9298167915131978907694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 108862053679174) (lf 123159866687688) (lf 123159866687688)) (node (lf 9335178535360133824700) (lf 9002758795676143108132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825377289) (lf 7822338307344378200092) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 7969660047360073564168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 8781695115361749106744) (lf 3227941) (lf 3227941))) (node (node (lf 125355869642914) (lf 7822338308443889827870) (lf 125355869642914) (lf 125355869642914)) (node (lf 127008023060679) (lf 698136016963354636) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 8707529812508821061644) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 810742494416699432) (lf 3825541159) (lf 3825541159)) (node (lf 128107668906183) (lf 1071941932861472780) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 738668409583337486) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583686673) (lf 7896071249239915102252) (lf 7583686673) (lf 7583686673)) (node (lf 14564368533) (lf 972867689868099620) (lf 14564368533) (lf 14564368533)) (node (lf 16443662547) (lf 738672807629848598) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 6346391615862070296604) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 138004547862608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889525345) (lf 1107975676206120996) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 990878240020267148) (lf 864777994169024542) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 8855401042256591503444) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 1062968266563715152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 94568939094056) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 954862082686615592) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802504204) (lf 1130531059349127182) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855504637150434525356) (lf 675621313334919188) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365063) (lf 7527046280379342618640) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1130512369261789222) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 9445561710542689075222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832446984211) (lf 1080949679992406044) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 9372026953419035902006) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1071984265065775208) (lf 16980353229) (lf 16980353229)) (node (lf 1157564758318907584) (lf 9002839861568947552294) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 253969) (lf 9297933719155262193694) (lf 253969) (lf 253969)) (node (lf 8657575993) (lf 698136016694919176) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 8707691939896383438856) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 9076861052532334362712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 918833290969448500) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 1008916274136809512) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528078) (lf 1130531059751780372) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040943791) (lf 9002758786880050085908) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973581) (lf 8855247882485865283600) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 8855301942174068244526) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 891813891691561016) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 9076843001849941131286) (lf 2072701) (lf 2072701))) (node (node (lf 1543675913) (lf 7896026204447548293148) (lf 1543675913) (lf 1543675913)) (node (lf 1564843) (lf 9371909865326282195008) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 1153059509691744372) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 891813886658396216) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (node (lf 15302492360) (lf 1044920334828765192) (lf 15302492360) (lf 15302492360)) (node (lf 16040911015) (lf 1152996279988125704) (lf 16040911015) (lf 16040911015)) (lf 3195245))) (node (node (node (lf 7453250302387237781643) (lf 6346382602065745772560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 15033172008) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 137998776270870) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 1062930883168305172) (lf 7584194641) (lf 7584194641))) (node (node (lf 79724190736521) (lf 7822338300747308433424) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 679963) (lf 1044943975603830854) (lf 679963) (lf 679963)) (node (lf 115457138711704186097745982) (lf 828752496758816804) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 729097) (lf 7896161312436369653788) (lf 729097) (lf 729097)) (node (lf 8389107741) (lf 123158724870216) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 9445399573259522048008) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 9003083065844430651448) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 9298077834343338311710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 738675560435449868) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461640) (lf 8707601870102859120652) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 1008900880973791272) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270217) (lf 1130538755796418572) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873101) (lf 8781388847497343172622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095555379338) (lf 774698303698042896) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4362444817) (lf 9371810775139363586092) (lf 4362444817) (lf 4362444817)) (node (lf 9003002018649834406036) (lf 1062939682415673380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 9002749780780306956310) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 7379409283991684235292) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 138005219033168) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 8781623046772594769956) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 1008893184392364062) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 123159664394326) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 1153040260453302352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 1335336) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 1144013269854748712) (lf 11745452171) (lf 11745452171)) (node (lf 15906611405) (lf 1107970730014720014) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 9002686729286012026900) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 6641611572038928285712) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1130522264866586662) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 9445624760937472376854) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 8264916049926136627228) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886417590) (lf 8265060184905422045248) (lf 12886417590) (lf 12886417590)) (node (lf 8523620447) (lf 1108013062084804712) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 972868784883367974) (lf 3195139) (lf 3195139))) (node (node (lf 6509813777) (lf 8264925058224903012382) (lf 6509813777) (lf 6509813777)) (node (lf 106115624304824) (lf 738675560167014408) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 9445561702846107680776) (lf 7047274535) (lf 7047274535)) (node (lf 3490135) (lf 9076861061328427384936) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899282953) (lf 1135006073083625524) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 963882476215304232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1130534358286712852) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 8560117993903508357140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139279) (lf 100065222246416) (lf 139279) (lf 139279)) (node (lf 101716973625493) (lf 7822338317239982850094) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 1044936279022436408) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 9076861016248450646038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 466967) (lf 7822284264148849655836) (lf 466967) (lf 466967)) (node (lf 1466523) (lf 9371954901322555981888) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 7305541231908302716936) (lf 6510288977) (lf 6510288977)) (node (lf 3375389) (lf 1044936275599687736) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 7896071241543333707806) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1071941932593037320) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342703))) (node (node (node (lf 24740957921293) (lf 7822122127965194256400) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 1135039055815114792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1130533258909286422) (lf 14430134419) (lf 14430134419)) (node (lf 8657969233) (lf 8707836061681529323540) (lf 8657969233) (lf 8657969233))) (node (node (lf 9731948684) (lf 8265096187314162008080) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 8855301945472603127860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1071965573368102982) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 9002839860469435924516) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237595) (lf 8265105201110486532124) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 138551887888456) (lf 16980123837) (lf 16980123837)) (node (lf 876579) (lf 675614716265152520) (lf 876579) (lf 876579)) (node (lf 3457325) (lf 1062958370958999622) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 828747552983023628) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582792) (lf 9002839847275296391180) (lf 131957033582792) (lf 131957033582792)) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 89620801191966) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 819750793317302312) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 747682759824424974) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 891790796914212878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 864770297587630096) (lf 1171471) (lf 1171471)) (node (lf 7583834153) (lf 109962706092076) (lf 7583834153) (lf 7583834153)) (node (lf 65426915254295) (lf 1098968479434702884) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 9076545764274534137878) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313360530) (lf 8855148809891132719132) (lf 116560313360530) (lf 116560313360530)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 1130533263338471512) (lf 8389369885) (lf 8389369885)) (node (lf 141304358772929) (lf 8707908128071660404772) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999886538786652302) (lf 6420241643651337650206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 9298240000213807661152) (lf 12819292335) (lf 12819292335)) (node (lf 1908965) (lf 8560036922513145774088) (lf 1908965) (lf 1908965)) (node (lf 3342663) (lf 1153049056546455632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 900814494413422636) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 1008906378532012072) (lf 7315234853) (lf 7315234853)) (node (lf 16040681671) (lf 1130493676355878932) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 7305649324896429572116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 7822203192758487072784) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 7084369475098456277038) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130533259983028262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050110474928310) (lf 1098960780235767830) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145159) (lf 7822203199355556839452) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 9371864829330008408128) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1130534364192292972) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1107976775717748774) (lf 3514795) (lf 3514795))) (node (node (lf 794653) (lf 7527082316872943042590) (lf 794653) (lf 794653)) (node (lf 140750441922744) (lf 828747552714588168) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 8707754990291166740488) (lf 7986798631) (lf 7986798631)) (node (lf 3408225) (lf 9076897092324469669996) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576454) (lf 14228414548) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154436111) (lf 1008922871206674472) (lf 3154436111) (lf 3154436111)) (node (lf 62127843385361) (lf 1153059503249293332) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 9445561709443177447444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 8855301925681393827856) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 116559910174766) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 1130537659237564472) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719037) (lf 747687703466000420) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5973155863) (lf 105563585773596) (lf 5973155863) (lf 5973155863)) (node (lf 2056347) (lf 138551351017536) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 5534689829625983565832) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 1153022668267192376) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 9298023791147809767454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1107970729612066824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129453998121) (lf 9003074032256896827400) (lf 62129453998121) (lf 62129453998121)) (lf 3252619))) (node (node (node (lf 81000834017446539126980612) (lf 9297861653864642740240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461229) (lf 1144052852273938472) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 9076843000750429503508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 8855446040869469945872) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7822338320538517733428) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8707755005684329529380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 9298167905236374257692) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 117661435084876) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 9002686722688942260232) (lf 1876131) (lf 1876131)) (node (lf 3309873) (lf 8560262136579375169606) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981531652258) (lf 9298167906335885885470) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 85221547048972) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1152998479011381260) (lf 15906726091) (lf 15906726091)) (lf 734172510832263184))))) (node (node (node (node (node (lf 548869) (lf 10939924496) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 138549069316126) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270279) (lf 1130531059214909452) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 6125057700878335901710) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 6641539514444890226704) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583686697) (lf 7896017206044386557996) (lf 7583686697) (lf 7583686697)) (node (lf 14832836821) (lf 1130512369127571492) (lf 14832836821) (lf 14832836821)) (node (lf 1990771) (lf 9445831925420820168724) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8265105214304626065460) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 127553751547984) (lf 1728667) (lf 1728667)) (node (lf 70927023743073) (lf 1062939679261327396) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 103914386137229) (lf 774706000279437342) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 9298239989218691383372) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 738665111048454152) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 9003074066341757288518) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 1008895937332641822) (lf 1006706695) (lf 1006706695)) (node (lf 7046897705) (lf 1080959575597105192) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 137998239399950) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9076861011850404134926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365067) (lf 6420241635954756255760) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161132302352) (lf 112161729380396) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311441748119) (lf 828753601303609382) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 8781478923887937257494) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838725143) (lf 864776894657396764) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 123157516910646) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 1153059507812696152) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124345056) (lf 828753596270444582) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 2080612369) (lf 8264916051025648255006) (lf 2080612369) (lf 2080612369)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (node (lf 2007269) (lf 828737103596027912) (lf 2007269) (lf 2007269)) (node (lf 3293521) (lf 1108016358136594512) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355835527) (lf 864786796906020910) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 1135012667535654952) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783528134) (lf 85222083919892) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114734831) (lf 6789149498030877360148) (lf 17114734831) (lf 17114734831))) (node (node (lf 6420178585566483398790) (lf 7084360451406527102992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 7822284274044454305838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 9076770944255903072278) (lf 2089211) (lf 2089211))) (node (node (lf 963870386419851398) (lf 8264952078723155656732) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 8265105220901695832128) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130538762373087342) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 9076843010646034153510) (lf 3326217) (lf 3326217))) (node (node (lf 794689) (lf 7379517371482252951582) (lf 794689) (lf 794689)) (node (lf 15369674953) (lf 137997836746760) (lf 15369674953) (lf 15369674953)) (node (lf 15638257831) (lf 1071931485487497224) (lf 15638257831) (lf 15638257831)) (lf 3228009))) (node (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 14362001448) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078722576) (lf 891797948437413910) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 9076689878363098628116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957257) (lf 8855337954478412857360) (lf 5435957257) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866671304) (lf 138001997496390) (lf 123159866671304) (lf 123159866671304)) (node (lf 2089087) (lf 9076545771971115532324) (lf 2089087) (lf 2089087))) (node (node (lf 5972860937) (lf 8855355975473992138780) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 116561655005256) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 8559955857719852957704) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260709) (lf 9003056044246666379320) (lf 3260709) (lf 3260709))) (node (node (lf 125356406513826) (lf 7896125284738862252062) (lf 125356406513826) (lf 125356406513826)) (node (lf 118210990497927) (lf 698139315498287116) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960348811304) (lf 6789077436038792790028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 783715955829489692) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 864785690750451752) (lf 2751782921) (lf 2751782921)) (node (lf 119310502125705) (lf 1130534357749841932) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 7969732108252646506510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 8855148803294062952464) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362444841) (lf 8265006130714777223212) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771093) (lf 1130522264732368932) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 7969732112650693017622) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 6420178592157042720796) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 139650057355316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 130852286480464) (lf 1810525) (lf 1810525)) (node (lf 70926889525313) (lf 1153011673150914596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 990895282651873428) (lf 900806791724859422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 117661971955796) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 1071975465952673872) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 105564055535656) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 963869282075574312) (lf 11745468587) (lf 11745468587)) (node (lf 15906480331) (lf 1062934733740933134) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368015970476) (lf 7969669061156398088212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96216999387271) (lf 8855211853688846254096) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 91269867634726) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 891795194960723990) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447049751) (lf 10469310492) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 109964048269376) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1130534363923857512) (lf 14832738461) (lf 14832738461)) (node (lf 1157563658807279808) (lf 9445561719338782097446) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 532511) (lf 9371720695450234617886) (lf 532511) (lf 532511)) (node (lf 1056833) (lf 698139315229851656) (lf 1056833) (lf 1056833)) (node (lf 7449944167) (lf 8781478916191355863048) (lf 7449944167) (lf 7449944167)) (node (lf 3490133) (lf 9445831962804215513176) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 1008905283517022260) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 1080973869248479272) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783495310) (lf 1062934734143586324) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718439) (lf 7305739396888977145876) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 98965710602256) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 105564793733166) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 1130512370469748792) (lf 6510288983) (lf 6510288983)) (node (lf 70926889558125) (lf 9445777883324803252246) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825393685) (lf 100066027552796) (lf 3825393685) (lf 3825393685)) (node (lf 1564827) (lf 8855446067257749012544) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1153059509825962102) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 9002902921859335503928) (lf 3293455) (lf 3293455))) (node (node (lf 1351843) (lf 7379562407478526738462) (lf 1351843) (lf 1351843)) (node (lf 15302557896) (lf 1130531058946473992) (lf 15302557896) (lf 15302557896)) (node (lf 16577781959) (lf 8560262102494514708488) (lf 16577781959) (lf 16577781959)) (lf 3162479))) (node (node (node (lf 1155085) (lf 6641530507245635469328) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1135030259721961512) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130522263792844822) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153425) (lf 1071938082557263892) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 79724123619464) (lf 8855355968876922372112) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 7527136372163099492404) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 1130531063107223622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 7969822192339821985828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 729145) (lf 8265096193911231774748) (lf 729145) (lf 729145)) (node (lf 12953559221) (lf 9298167929425630068808) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 6124994647185017716744) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 9445831945212029468728) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952419553314) (lf 8855392005370522796062) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575462789254) (lf 1130493675819008012) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131957033582820) (lf 9002749775282748817420) (lf 131957033582820) (lf 131957033582820)) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 1080953531236483100) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1080958476085461032) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 1153059502712422412) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873069) (lf 9002749776382260445198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891648401546) (lf 783705503087001616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583834157) (lf 7896107278036934131756) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 1130533259848810532) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 9076536757075279380502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136348821) (lf 7526983236581629083676) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 140754333728848) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 9002983975657512042532) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2080563215) (lf 1080950779504033822) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 131955757547606) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 1062977062656868432) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 138549404860456) (lf 4764917767) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 864791188308672552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738445) (lf 1153059502846640142) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 9445408587055846572052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745239183) (lf 6715398548333900709904) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1044926383417786406) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365782) (lf 972859988790345750) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100615985488007) (lf 8855211860285916020764) (lf 100615985488007) (lf 100615985488007)) (node (lf 12886417588) (lf 8855355995265201438784) (lf 12886417588) (lf 12886417588)) (node (lf 8523604055) (lf 1130538761970434152) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1044926379995037734) (lf 3219847) (lf 3219847))) (node (node (lf 6510092319) (lf 8855220868584682405918) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151800) (lf 1130493675550572552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 891787498379329544) (lf 7449927751) (lf 7449927751)) (node (lf 3391835) (lf 9445795942803289505896) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 1008911880586788928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674252) (lf 1008918473160097832) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388905489) (lf 1098963531162615828) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 8707691946493453205524) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 7379562399781945344016) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 8265060175009817395246) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 1130531062167699512) (lf 6510288969) (lf 6510288969)) (node (lf 114852675792889672121417788) (lf 9445795897723312766998) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 729111) (lf 7896071240443822080028) (lf 729111) (lf 729111)) (node (lf 2056371) (lf 131954281152576) (lf 2056371) (lf 2056371)) (node (lf 8657838169) (lf 630578719991365640) (lf 8657838169) (lf 8657838169)) (node (lf 3440925) (lf 1071957873766563896) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 8265006123018195828766) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1130534357481406472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 9076842994153359736840) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 8264843985735028801552) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 1144046255204073512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 1071941933532561430) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 9002983966861419020308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731948680) (lf 8855391997673941401616) (lf 9731948680) (lf 9731948680)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 891802891542118436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 253979) (lf 117658213859356) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 7969669054559328321544) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1071965570347958342) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 9298122870339612098590) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1130504670935449612) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033566408) (lf 891789697402585100) (lf 131957033566408) (lf 131957033566408)) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 864786790262095912) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 1130494775464869902) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 972855590743834638) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81604190059559036492267526) (lf 963849490866176016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583637521) (lf 9371846803936382615596) (lf 7583637521) (lf 7583637521)) (node (lf 65426780905495) (lf 1130537657895387172) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 828744800177422358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116560313417877) (lf 86871887822876) (lf 116560313417877) (lf 116560313417877)) (node (lf 3825655861) (lf 7896125297933001785398) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 1071975468972752984) (lf 15101305045) (lf 15101305045)) (node (lf 141304224686305) (lf 8781695104366632828964) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999903581552459926) (lf 6641602572536254922782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 1071986461069115472) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 918828892922937388) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 12214255656) (lf 7315234829) (lf 7315234829)) (node (lf 13624729743) (lf 1130494775867523092) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 738671708118220820) (lf 16175194347) (lf 16175194347))) (node (node (lf 96217938911367) (lf 8855220860888101011472) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 8264961095818015064110) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1071947981182058534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 1107967979624726550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 819742003734659206) (lf 8264925057125391384604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 8265096213702441074752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 1130537662727225452) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1153012772662542374) (lf 3178761) (lf 3178761))) (node (node (lf 4362313745) (lf 8264952079822667284510) (lf 4362313745) (lf 4362313745)) (node (lf 140750441906360) (lf 1130504670667014152) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663)) (lf 3490145))) (node (node (node (lf 13422895238) (lf 1080987066810892384) (lf 13422895238) (lf 13422895238)) (node (lf 7449468967) (lf 1080980466318344232) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 738675561106538518) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211049) (lf 891794095449096212) (lf 7584211049) (lf 7584211049))) (node (node (lf 139277) (lf 105562780467216) (lf 139277) (lf 139277)) (node (lf 6936804533563976614036) (lf 117659421818926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493385) (lf 1107986671322202139) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224653501) (lf 7969741127546529169444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 172041) (lf 9298023790048298139676) (lf 172041) (lf 172041)) (node (lf 9224227824150015983770) (lf 139650862661696) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 6789068426640514777096) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408159) (lf 9002983986652628320312) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 9371810767442782191646) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 1130538755527983112) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960349040712) (lf 9076861008551869251592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 9371648630159615164432) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485265) (lf 7084333445201925619756) (lf 3154485265) (lf 3154485265)) (node (lf 12544200349672429731860) (lf 1130494776941264932) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507124990184) (lf 9003074038853966594068) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8265060178308352278580) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1153030366660919366) (lf 2056415) (lf 2056415)) (node (lf 2105473) (lf 8781541981979301953572) (lf 2105473) (lf 2105473))) (node (node (lf 1269899) (lf 131951865233436) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 8855446073854818779212) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9445408580458776805384) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 8707836089169320017990) (lf 3375413) (lf 3375413))) (node (node (lf 1035923583015338118) (lf 9371954882630858309662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 137998105182220) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 9076861010750892507148) (lf 15906726059) (lf 15906726059)) (lf 774708755769425936))))))
set_option maxRecDepth 524288 in
private def p29133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12641ed5135874e44ce2a7819ea2631f242f2512f891a046a896c48f05b20472895c7b90ee142f62e486f1217a161432a51298b1e1792255c4ab094e1432887c5e5000f415c3e1400580923b740258ef70b7e010c706800300020014003825d221e07c40ca87730f221e741ed84970932050c1838f0ca24f05b478145758aea15c4892c25f03e1448e2c286a4898b102c1e744c3898613ec26251218d16169c2c5511f815603d288ec5a7091641927fec2f31ff937ae00f801b1bd5446e2dd849f07b544663dc8744a22f00f402f43178b9e01041f74315862a0d2c18b511581da43527fec1cd1ff9444e0a180b500b944460e682ef042a07cc83b85e6a21f073412e81f1013e44363b7910b8fba1d32884c4af07dd3ff62da803503e50ba620c806085cb0ba41a182e494fb147c29e85628f6b01343da4a718a7e159a37ac54b0c8e1bd2537c3a51ff9051e0a387110e1629f20a3ca6f0e0a29c20a1c147001e050a0f0c1cf03c1441e1958af6a20b1074224510381f60462880c69712e51abe28f84df0ac51aa6357857b0d5118ce00980871f9d18be31985790c5d1f5e291871f0acd1dd63eb8774a1ff16cc2f250fd8bf6195287dc68b0d4d43e62d386a6a1ef0d1c1a08543034143d605d8018a1e718d422350f18b120062877c0fb028143b62bb90eb8af21952874c4ff0891439e0b781631ca143963c887caa1c700e4870c5e521bf1ccc3e150dd8b6616d479841db8396008412081daa1b703ec08e50d980ca031a86bc5450a19435603280968d7b1b1c362872a8d771aec2c086bc9fb305ec7ec850ca173044c85c49f9835a07144fc50d38ba2080a85dc1c5217543462909042a06f06e481b50cf872e400a866c1ad0372247a864c4f12191432e29f8563219313d422350c78a3e14841e850c587a216ac12950c3838a070c5a8456b868a0d341dd45698ad613c42b450c18a4a410a85fc2f50ff21e263ef8788a17b172437886b8a17706b44fd50b98a56063a7ffc3a31ffd42de35c86b7061a12fa85ac307097d420e84187c2a1671f0c3f0879507b942c60d690af8386276a856c1b9038625720c8c179032142ae2a185629227070c0d681b9122542a60e290a7837225ea819c1c5206542960328094a14705fc0bc8094a14311bc34947978f2e1f663f187d8859b0b3408c509f83a608c400c5071805a41c284ec2ef03e5426e1cb83b4a13300b400f9070a12f1cfc399c7330f2a0f6284ac5bf07b30f041ec47db8a0211223e9c3c100720f6a3b3c7670fa61f6a849c1d10b9a162a848c6f307621ca239cc7710e721e6c1ee508f9f921cfa846c103094e11e2845c4170bd9422629f8448a10f173401f81fea10b017c030803b01e9420e399879507b142062419064a0ff015c3b1c7630fc61d0283ec7c70ef71f743bd507b8bc641e60f890779f921f0a3d3c7b90f4d41d63f087769bf7037c6fd5073a0ae1e8a838c3c107b241be02b87950fc21cfa836c40307ea2f0a835c22f04e1337666e82bd18b141a601d8448a0cf1fac3d6c7df0f59419620a83cea0c7162c36486910a1941860d48880a0bf104c2f6505d8b8217ba82dc3c107a941663b090578fc21e5282ac1cb03b524564a881af1229414e01e805ca0a3057c0a9816b1c51413e01d904d80821122368c6c10da1412e0229046987330e45d9814b175d30e60af815318711b4e36083670da541262e085eca08f013422450418d924102822c22f06bd410e29f8562a0831a34286503f81f6046a81ec54f074e1bea81dc6c70a8e1ad437c46a18d421a742c544e986d6183c36b419f82f6067a216c5fb0e6d10ae21584e9085940e61cd86faa06f06b448e50358e022e82819c1b903862562371c52d0dc51cde36286e10dc61a2c2d0858a877f073c2d482d703cd0ef61df834107791cd600587370e691d4e3ef8752a0630e9437e502f8b3a0f22816c1d106060802815c65f0b5e179a814c59303b5409e24784e0a04b0abc188502389260472810c0130281407e3f087c280f301d44b480791271407607d81448dfb1b1c37e501b839e006280cc46d0a1930ce293850c8f9f1f843e74c31986630c42865017a0261f1280ac5ab0799404e3f18762a02303f41af406d82fe01b2807c6c7040617342e886fca01b1744100500b83a2080a804c101027d401e07d813e8e7b149439e500582260062801c22f04ed4006329844c9fff15340bd80c503413fbe0bc8fee9ffb1b1c2a586530df53fee0e885d304053fe61b983ba8e931f743a44ff786ea0eea7f6c1791fd93fd62918ff386f63fc636286e28f6b174c10047b18fea1ec23d9c7c10f691cee39d87b28f171ed43e0878a9fd305e47f44fef8a5e3fb61b981909fd70dc47ee47598a5e1d627f4c531070206427f3c7810fbe1faa7f2c22f04e517de2bb86b88beb17d42bb85f69fab0da47ea4fe38fe61f927f0c37107693f7e0e981d506bd3f7611782569fb7107c2864fd98206067a7ebc46b09413f5628e860b0dad3f4e1578fd1845e0ddc1af48718376070c4384fcf832206341bc811c9f9b169c1e74fcb8ec23f263f0876a9f8f03ec00c4fc582f606827e1c46d09291f9e3f487e68ebb1fd43ae47f38fea1fca7e0c36f07691d660bc80910e7b0df40c840778e7a1d6203ac075154e01dc458407580ea01ec478418f82f2063a7dfc421088d) (ReplayFast.packedGroup 6 0x16348b58f069b0f16cc1ec42a79b0e05b415347b583a21ed205ec0bd003146be21c8628a35b0c0c80e512589360f6a2bac6710bcd0eb60e69124854f0a9c7818d87075a361c8d683f11e0646042ba43ad895e0eb28d6cf03054e361c0028229080e29423dac3030f6946ae2da913ca34f01a428642a7854e3c0a3bec0db00ad0a9e6c38ef7005a00141fe85b3078208a41538edd23563bb43be849707b61e6c3ca87b90fc21dc43e4873f22920bac19991a51e160b6471f801d23411df66c3877d0ae946962c890fe8efb469474691ab1dda0a9c76e8ef71b0e00b400283fd0b6608a407d848d023a0b64785859121fe1f0c3f0876b229244f41758e0d0086051231dc68b0b4e18ea153cef71b0e00b400283fd0b660f0411481d123563bb48d3849707b61e6c3dc877d234a3a34024830304020cd40fd85cd0752096c0728f090cbe0a9a82fc5d120bd469e8d58eed1b0e46948d38e8ca35705ac6c351a98ba612bc20383eea34f0c0c024814501f615d28d2c1531b0d46860728056a33f1b3c5d150e58e8e43942f15109a1ca1d1a818c65320613c160259108890b12142864443888614323f1c04b09760fba3e8c5270929001678286f700091ce61f8805e800b46840128ef707823c140028d87007a00fc01d8e8d1dba38340e685bf0fa217042e18f091e1a098c24f82f30e711f460028d8722de3c123a6c76f0fba1d343c645f984ba16fc0e683c10bf21f443ea87dd0f221e643b7875107ba07d409780a48bf317e432d863c800b3bdc00283fb233e3c0a3e6c7e30f991ce639c81f4889f1074286444b889613f422751a19dee00141f891a11e060fec02f8d868e971f843a551a38fba1f428d0c00507e2017c6c3919f9e0a44fc2ba519da0ea0a928bbc1cd22ed466e24584e2a30f43bc8c35183819201728a5c719228f15042b3514382c23bb23c6c19701490bfe0ff80b700c1080e3fa878d067d00167828203000a01046c3804b1d1a450c17f42d38b8a452a002c2031e0a3bdc8a38005007e3b7401d803d1d1a00948c48e0d1d1a09742df81cd083217d40a58e3f230607d417582f306660cd478682d30b8617cc2bd86b9231f0e6c38d83baa283123483240059e0a080c8a38d87231e3b7477b85bf2336010c7068025041e034489e876b0fc21cfc02b9141000a3c0a89ec1cd041e44f28cdc3ad1b0d466609483daa32f14fc2b051958d161ada8c7cd8700920eb28a3d147007a463a8a3d1471b0d464e2cc85fb0cee18b21ebc3c107ad44e601c9139229146460e887b4a31f3a340aa8eeca2cf00e48b35139a2721dca101c2031b0e3c1420b805ea31b058c71f518b82c63c0a8c4c1571e05461e0b08e3ea30b05bc781518387821dcc3c8879d07b6125c8c0c48d09c545fe8858798a2fb14ac0c6517b8b8617ba8bcc35304e145de0f882a720eb41d43b55175868a09c28b9c395061e0d0c1da51718b8e45be20b86f484070394101516d8a0612f28b5c43907a145a61698336a2cf44dc895909ca2cb1074226509d839a42728b1c4970d7544262e2840d2211458623a84c0a2bf0bf41af515d87820bcc88d9149225744ac3cd515b8b3210248abc439079910de21b84310a19452e2ce914aa2ab16dc1ec514d805a44da893c54b0df91d1636d8728897315b483842039e0a12e410146f78b8a102437ac59d0be512e61128eed0972083c76e463b89260b64355457582be38fa25cc5c7205a0eb60a98e8c85ff056c78142039e0a18ec10186f51e0617142ba8f0d0dee3bb417f8edd039a00ac2de84b90e8a1ee43b8915c85ff3c342cc8c8b03a208042f782ff0cee19f41d6509d8b7a42722bac6f51e0617142cc91271dba00ac25c87470e8a1e443dc87d50ee210242f686570cee3c242dc857504be18f28a5c4090bd9449e2e281d10dee3bb482fc30504011bde8aa86f58b8a10341f784ad1e1a166464585ed0cee19f437a8f091e1e1ba45bb42039e0a080c76e8ef722a2450489342039e0a171c0e8863b0b32322c1018eed040217bc18282ff0cee19f478683ad8dee3c2478786e914f5080e8aa8f050b8e074431d8ef7005a16648a080570e8a1ee43be914b05d6080c12d905f0cae19f415383ad1e1d452e77b9141229645342098b1ca29b0c348a651518b7e41c2891d1230c5118ee782863b22a23c0c8ab8edd005612e43a287b90ee2102401581cd0b8a0fbc8ad8f0d0b7a45760f8915d04be3c228adc4bb22b512e62e28c8b1912015c0ad81671bd63a3471f84090b3a0f3c1e683ef08da124421884b90a194576222825d1c19455e8a88f030b8a455c776902d22b7056c7465159816e03da8abd15122ab05c47815153888a03da8a8c5c5081a0fbc25791431d19453e0e685bd05e607ca8a6c1591d1918ee7838f051dee18ec893514b9e1a16ec8385149839a16fc0f9513b8b8e40b231dc02d2282015c3a387910f3a0f0489d8edd0c763c3488d8e8d0b8e40b48a3c16b1dd918ee016914100ae1d143dc87470f221f543be913b1dba18ec7469147060a056477651478b8e45160e882008c77171c0e8902d061a12c477682030d76096c37391451e1e1bc478485f90cb616dc31d51458cd60eb4153513b805a44ec8a0c01d2281450e0a691419c7e44fe246859d08260f3a89dd13b00ad44f612e81f0a2771d1c89cc7910f3a425289bc3c10b76)) (q (ReplayFast.packedGroup 6 0x3c0a2fcc0310bf11fa602191128fc316d488847df82f23f3a3cac5b50f291f762da90788f8316d483b47bf83a2403a3dcc02723551ede015913c8f5f00e48ae47a58782446a166c0fd05991b660e5902889d31b0427441dd8d821b620c2c1cb03b905d60ba8184833305dc0cc41f5839a07d20f6c1cd03d90f6e1e083da83e307340f841ef839a07ba377c6c30ddd1bae36186ea8f271b047ea46d58d821b521eec3c107b91b5e36086d68ddb1b0c376475b8f261d6a3d0c7c10f7d1e7e3e087ae8f231f043d047518f221d423a3c7910e8d1e6e3dc879a8e9f1ee43a747818fbe1e02277c7e909dd0cfe3f4833e8f1f1fa43cf47858fea1e12398c7dd0f49002e3f0800a89df1edc277433f8f1e0cfa005c731001540360bc917c9ff700cc8aa4fd38a4a42aa53ec4d914f93c3e01c91489e170fec8a64f078d9242820edc59503b53bde01c90948dc71b143714eed872e3f8276ec6c720711cf60bc873c820b05f408246938d921a4a11bc1d3046d1be636386f88df71b1c37d41ff83a207fa0fec1d103f9062e0bc818a831b05e40c6419382f2064a0f3c1cf03cd078e0e781e283cb073c0f241fb83a207ea370c6c50dc106760bd819c834705ec0d1419b82f6066a372c6c50dc93836024900c9917152c81847e38b9e1f8a644c04922750f561d0903a85ff1b1c81e426b809a3fea0a8c353069a0c42002cc8b000a0a9c64482ff007a3f4c77b8151006600e47068edd03a20f5478582271dda0c0c0fd80b304d609948048f0706bd3c2e15382ff1e1300f402d4f0786660dbc19a4f0383a2050c05981fa87ab407c1f88fd31dee0f0400285b31e06125c1ea879b0f721f242a2815100723b740e880331c1a322483d85e7225240ac2c685910cae19c47838f091e163c3c36d85cd088217ec314858b086a4102781d0531e06407c20a82a6a0a73f4c77b815100723b740198e0d054e0bfc01e805b016a43bc0a1830321cd407e80f8545054e0bfc82991c91e0541ee2d983c1221e0f52829c49705fe3f4c77b81510066383401c8edd000a16cc1e084c907f20f543cd87b90f9243fc815858d1e1209bc1e790d308da12f280fc2ff1fa63bdc0a880391dba0a9c01e80331c1a444c1818eed203e02d48c3501f854e414c17f4fd3854e102c153911705fd3a3605380188fab15bc31e42598a56047212ac255068a09623b9c4f508991d36324867e85ff0a9c3a6803f0ee63c0c17f81510f97103c02f42ff854e1dcc781874d007e07447468037005e3bdc70685d3081e0bfa3b9c1571d191d367468edd006a0544153840b006a054400285b5039a08443a68e0d088a3c2432f825f03e21dcc3c887cb0faa18f42b785e08e9b001410882a7006a054402085b5039a460c12e874d03e13c3632f85e09c7f19243414795842241ea3b5c0b701e90c5e20784ad062d15d62fd8628890f13c40f9c4f5089106862d991d5203e43fa0a8c4871e06463415381a1000a08440a88e8d007a3bdc2d984871e060fe483c8f0901f647543f087c30aea17942f39129234a3c3c2c686571e0e3c2c36d85fb092618ac08e916b231505460028ef7090e3c0c1fc81a102a205740f9915d1c7e3bb42c88f0d0c763c2a243c2a7000a3bdc7e983f123b606842d98c8b191208448418e3f23be1dac2f086710cd23c3c78385a321020f3c1e68487085e1434255855d09c91dae8418e3f1fa60fc415380051dee477c01e805d0b6606848ed90b304220f043e187e10ed61e548a482eb07ba00f41f88497222542ce0028211039a472a843c5a322ad420e0d0800504223bdc7e983f123b616cc1e09181091a125c1e785a31e0e19a485985e09fa7476c0d080051dee16cc1e08211210507ce0e685b3078243fc3e187e10ed61e548cc81f284030e747e941a1854e3b7401f87391dba080471f9143210e0a9c01f805b191246240d08e8ca10f47143cd87b90f920a9c0028ef70b66322c64491410bbe4774787916905f6197c78442fb807e074484385cd04ce09b417d5169876645a28a1ceed228646128c5c377213e09428a1ceed1c7e001477b85b3078245048e742019dba001477b85b3228647143cd87b90f92462c76e800523b6177c153803f03a2001432f8f090b9a080418191df82963a328eec6710009471615391d91e1a00fc0e880051dee16cc1e083db2236125c7468303040207ec2e691c51e11476e15380050b22447478551d9807e417a8ebc7910ee547560e683c10ed61e540f983db05d6125c0a241a183a20c0c07d901d200e07ec00c8549014e0e8c0d051d3807a017407d903f0032023429791d1883e10ea17dc20105f60d7a8e7c22721054506153858d228141e610881cd2056097c83c4575842215d28e6c41d0875472e706825d03e21dcc3c887cb0bc219a478385a322ae03d28d8c5c9236141ee0e6825f0cbe41ea8e4c415222d471e2fd8fbea38b096c1538143032a016c06480b31c1a45543cc910b0149437e2d990dea0ef085484e90770bc940360e8830d2019470e00385e2a383074418285d103f946fe20e84468c6714bc319505f83a2417a3d5c7e90f5546f624c8b6aa24b0f0489251bb820611e28dcc0ff0a1946de0e6826303e146d62c885e4a36707340f95083a10643fa84bc5b3212d46c637886b68197032c02b50d38092074418690d2a2d700142d990ff2252) (ReplayFast.packedGroup 6 0x1c20c85c71dde07fc05283ab0896093c78d8569077a19d43248b4e849f171c0ff8267228a0e7412d8c8f191a00cc33d824f1e3216ec1ec879922161cc4017846708c23a3c336842506123c4c1af85990bf61b7c31440a583ea00fc00385c703fe096c77f84e508323bbc703803307e23c7c3cc910b01493c7e01983d90b763c64127ce0d02aa3a3a003ce07006600140fa803f09ca0fc40038c9319223bc481d805b01ea3c7c2e681ff228a0e7413391691c1a0c24790835f0b760f643cc873108ce118432b913b0cea10941278f230dbe18ba78fcf1f229245547fd503b9c0e00cc0fa803f09ca0fc481d83d90b5a16ec8a28f21061a45a281dc03303ea00fc3cc910b207617340ff825b014b06c405240079dfe381c2728033082a00141f880071ddd461624983d0800f089c003516982aa3a42780cfff0285001e0038f109dff139478081f5007e3bfc20b815702c63a448d68e409dff139478084171dfd3c06703800509ca0fc478051298ce6001281dc3d308953c0606b915c9df315fc3144e8b8ce617a2703c4e51c0e4812033c067046d381e0fa8ef91e023bec7038c891d153c060fa84e508223bfc3da91689dff05bc7784ef989ca07d400280d90ce61e3401f83f11c0e476478085b1000a13248ed84671d161e8c39883030f9e1f1c8a281fb0bbe173412d856f0c7a3bfa703c16f1dd51e3620584e4805f00bc3c641f5800a03ac0fa84e51c0e38f620a8e0e9c270e641dd4e07800a13941f881f51c0e102c7058e130aaa460a709c6730cda198c7088e13241238520face3d000a139406b81f51df2105c7704ef980660fc42d9867307b21e6439884670aaa105476f41f589ca105c27283f11c7a001477b879d23ae1e6488585bf01ae00cc12e9141014a07d4108918a83eb07d40524e3d89ca38f42058eda9c7b139481d841908223be474584e5207600f420884191df2058c8948e3ca03f0e6480f503b89ca0fc4002840b230907d60ca903b03e9482e28f9042a41317042cc86770bdd46168c29208a0ef084483b5209a0ee3bea903c55908cd481620a840b1df1480e77b907308c148062cc85eea3ff116448151fd8a421582745c1571d1547d61a28190a3db16442ef51e18b1e199c2ef51c58b460f428e1c03d21dd0bf617e8144a2d3055c748510f8a7e1aba841c691236141de8be86731f92478258cc3d90cba470a51cc7c313c3415c77b49c78a9e3f123d3c5fb224117e623387a70bd1139677e84e4822b045408244e589ca28e48e78e0b1c0e445c70285f91dee1e643988061019200140ab8b191c1d139651c91cf222e271c74481571dbe112c24385f523da13924e3c9e1000a445c2fc8a3920ee3bdc3ce91d70b7e00cc8c489c705d609740fa50779dee1e6439880610192420c58cc5f509ca195c8e249e19472473c88b8e8b02ae45a477c49c7938e27840928b18938f04a409389c6947317e488b90771c0a381c70882111471292e3cc90570e621f0c5255079891a0f3a83bc005222e17e48fd910f005e018406480f520ee065c0ab91f51dc241e476f51f5805e3bdc3cc910b04ba02928e2c55108cd292e23185e3084a47d251cca3923e6263e5258127131d28e6525812914714696020805ca01f09740f845f98bf2403c8e2518d8b3a0f328b4c14b230238f2818c649089517e68078005222e17e4818918ca29b13f42b35031a302052c818500f808245ac1f7857722d217e60028efd0bf2453470791cf07e6382a77ec03f00bd1d462e185f28bf3001488b91fb201e0184064859d079a10948d280f5210e1d441f98edf1e2617e478a85c10be51d460cb802f000a3b6c8ed8efd04ba19b405284650ea21ea28fdc04100bd47e61b9818ea3ef0e640cd50839d1e3a242aa9082a3eb16341e640078b6619cc1ec80070bd1443e8878e88a0ef461483b510f80623a2c7488211221d47ce1cf819aa3e301a404a51ef856204128f6c53f0cf6159a8f5c67b0bd946562e19194a3d3074400c51e783a217348a2801923cb0ad40825081a1023bc41088ed8a3c713f42b151e18f8617a62f4856d0bcd477e2a1819ca3bb168c8e651db8aaa3be28eac4931f99473e0208fcea397170422551c5889617048b751ab8a9e068a8d2ce8f07e63a2a8cccc85190e14328c6ce9107ea3a2a8c5c1971d2146262a6819ca30f00f481451859df6084476d50779df6382c76d90770b6a45f47e487c30bc6163c8438efca307455477b517d806209742da81f08f4f1e9c3e4516b8b960fba8b4c4e50a7e113420e83cca2bb00cc2aa91578b6619cc1ec9155a0e6119a8a6ce0f07fe3842886c03104ba07c488680a4a29319cc3318f1ea28744ac78751418066443a84ad0951ded44f62d183cca0f316cc3399078a27719cc3368f1ca25303ec814511b89f6140c2245113a1a617d2888c07f0031443e77b85bf04ba4252869c725077942de1cf90b38a863f12850c5250319403e8078ef907ea3c4284ac79d23ae07c2841cef70f321cc423386570be94206113820d1dc11dce821853f0ee541ee2e681fea0f30f643cc873108ce154427250778ce63bea829c51f14e140f629f9104a0770bac0a150398a9a0e9c7e250319c820fd471e5029828205141cf901f8a9a3f12807c3ff07e63bea7eac5d307dd3f3e2e283ee83e7410c29f81f29e07174485b47f58092))) (q (q (ReplayFast.packedGroup 6 0x3eec0178fb50b5e2c6626180e920e112462d78b18805f07bc6ef80e509223e2478f8fbb09223e24261802f1c163d2a017cfbb09223e242db81ef1bbe00bc2618d431a82011478c90991e4912460f78ddf092200a40158ed522ee3d2a248c49122fe3a02248c02f1f46011c0f78ddf1a8635049069207003e006c7928dff0b3e10241e790151f9e1244218918aa41b07bc6ef8401227e3eb2903cfbb1f46198c26181ef1bbe015c3a1873108c610948b4c59d21c5110e21f8442875b16e41d6402f9f7607bc6ef8e2704c203449038f6b22d23f243a5920d1e9632240175169a40e3dac90981ef1bbe034401384c30e7e015c0f78ddf1e3e3e248bf8e81227e45a47d6521383de377c00f801d1e4a3a04908c59f241f0b540f3520d8b721eda902c2bf2409481e0f78ddf02e205947d6913f1d0148162cb8184a3db16dc00d80dd20e147ae1578312a3c303ec0cf51db82da3eb28ecc1ef02d6377a8e9c59d2397104c2f951ad80ae423c0f8424984923b528c1c5c5081a17ca8bfc1ef1bbe05340b38ed51e0a3eb28bbc1ef1bbe32247828f6b02e23eb28b8c78d1f1145a62008fa2a2bb054c76a512580923c62886c3010669438e20483cca0fb174c0ff4f1f83de377c3c6c3f71f45130e0f78ddf0986086c79245f183de054c6ef44c383de377c2f88f6b0986083c7a545f183de08946ef44c383de377c1148fb50b3e32240f38ed505aa09260a68e8083df350c6a084c303de3dac83e85f11e3e103c20c8fb5043a08447928f4b007e016c076878d05a2092278fc5f100be010401f803b1e9608141088f251f6a167c8e585f28be3130c2f88f890f9701043e545f1898617c42d985bf1f6a3d2c20c8efc8be341f426185f11f6a106417480c901da017c88b8e27007e3b540cb910d1e9517c678f85f1007e00ec7a58e2722fa3f243e190e28be317c402f50e39f46421633983f50bc541f6261841521093c6e39884629e2700ec076805c9d1b008411d905483df07bc7da84c3227e05847404e15806a0bb48d941ef9e263d2c10684c30b6a3a347c4840f1e363c7c2f087c31f9245f470a8e27006a111476a8fbb095e097c0f782eb0fd13c7e2618591223a3ef270ac5b522fa07c4713825f1c293a3674684c3223a3ef42c88f131e9616d410690e29e27130c20a8efc952f0b0c51945f1882a130e261840b0be1293615285f9a0fa17a22f8d1fb0987130c7d68f890be23ed41fc8f13019203b4713915d1f45130e54b84c31e4a29340f383770bf1293626185ab1e4917e654b8fdd04ae3eb47c485f11f6a0fe42d98a4d1dfa3d2c1088f1f1c4e00ec84f8fa30ce617e42f44f1f8422097451045f19f123eb48b48fa31a82350c2618f251e3e3d2c2cf8a4d1f123c4c0648fad0aaa460c32b86630be217047dd4f1f807e3c6277fc59f03c92a5e2618e8f1e4929367c48f1301923eb47d18a4d1c4e00cc2aa8a96949b105c7da85b31f4619cc2618f251e2616ac0f281e706ee01641f88fad01da095c84f85f91e3e17a22fcc7c320ae07d476a80fb22ed130e7898fad03ae17e40768fa31bfe0954010823b149a3e241f984c3082e3ed410e85930ce61b642d98a99a0261f142f144c39f5a3c4c2fc8fa301da075c12a8dff047629347c483f30aaa00ec261883d15323b540b18e81169e29f48e983ca949b102c2228a4d0b3a46348bf83ce949b3e8c7dd86631f6a19fc1ff8a9a8bf33e8c77f8ed5224a389c7d685551e2603247d68a4d00623d2c8b885f91f69293678980c9152e00f48d68a4d1f6946b678980c91f5a17e61ff86730bf1468e3e485e8949b3eb46a18d410b3a46341e78527083a410c8c58fcf1f120fcc526518b88da435a54bc3f10816105c7c491571f69130e0908fad1f12130c24d83f3152d45fe29391cc89f713ec2b1517782c63a028b4c3f31f45455633991499472178a789cf091e25449610e820504323ed47a58c891ed54256018825d0b6a45da124c24903c1416e24d83f307b540ee2e091ea9e3f00ec1138211043a3dac7a58f2509ca0efc7dd8fbd0cbe47b278dc6731f453c662e3859f1e2b45140ff81e704020792789ced51dff055c7d64eef8b56079a091c123001500be0178ed49d1f16ac0f24e8d87ea3e8a71ec545097938662a6819e862b0c6c18a82ed147538562228fba9c2303b402d4e0f8b6a085c0f847878f0e0bd2705c5bf0072097c84a4e098c4619fa525c5b307ea292c1ec4e0784de17348054b4f81f63a3487744e584de41ea244c0190262031a242c4890909001e00380eb000907d601b9124800f001c0fa8e0509ca055c70744e5882a13923c6c2fb089507d6003878d1c1607d427280051c7a0fc45a78e111912381a5a7ce0d1c3212642aa85bb007e2d3c2e691450606381e0b78e08969f385432e915520b519be21286288c7b0e541db40d7855e0b7a052c5d103fd001e00280d703ea001c8ec8eff1c0e00cc01f84e507e2029420c85c719123c640ff8e8f04b618f2052ceff1c0e139420a80a48c7b00bc8bf87a4849f14042858448814b00cc00283f11e2216cc1ec879920ae1cc43e191e11e26168c0528f1b0cde481a052c0050b6600cc1ec90570f864784789879923461cc433985df08c615bc2c884251e2e1b6c0528f150bf619e431440a584c218f2003c00501ae3bfc703800507a607d401f84e507e2) (ReplayFast.packedGroup 6 0x1c8c7f848eb8a4a0dcc305860d11d61c8c5b252578a321b5a92ac1f70665494e3488478a28f14948a352518a46493e3918a70a49b49344f1524b93c6492c926c1a512c5492e4f1924b139e2dca8a3c71d228d492e0d88b6c91d7181c305860d1fe223ac0468b64a49314945384f258a3e3c923cfc07702e91e0e0468fee89db0b1c3bf878304061e7c2768480a48f183c28c81dca48b0e047f852438a3213a2920c697244d48fe3548f6e8f5b1eb42405233884648ca91ec6a91f5d48ee05b82708dab0d9c34b86d4922b24544f144a18f6612828d4c37f235148e62908562a46f08bc05b8653074a09da91ac6370dd948ce055806ca46313f421d522f8ad2158c2a08728a45b168c1e7522b8e3215a2914c5410e2a1592913c367205a1b528d4c523235148962e681fca447011413b521786fa485a910c7f30dd9487e3248272a43b11c4082521b83ee02bc13851a98e3e46a290cc71f0ad1485e2928ed4a42b16940f3521386e23f1a906c39b06e21c5c1dd520786e23ed2902c46d097d480e0458fe8a3b7022c0c551d98a4629c28e7c0450031389e2bd8e26939f14944e751a98c423fc28aec7ef0f42156a48ac1a5036224548ae8b6d23523b544b151a98a4a258a8b8c2d90d5145760d688e8939f1c94538491586e20df448a81bb034a273a7a5c3a31e95442e3598b96a05b3f9c1634fed85ce0d4c1294fc787361c741dd4fc1822e063a4c0c60f13013ed61cb83ba9f5b0e5c13b4fa38a4a47e27c4c6b30dd53c9629e8f249ed70d8c28a807b021e05d27a5c0b321653c9626c85649e3f171c0fe47b38f661fea78cc6b10dd51e463c887ee925b24b40d289969dab022c0c84e9b84a23a0611986289c4f16143144e07872a0cb47e04ddf891e1aa20f1c59f03c535ce2928fec9adf14940c84b19963235cc01c80371add35ce58c8d97006a35ca58cc029005600b474d478d8822473a2f8c0431f8d13962df81f089873a3406d907e81430114703402f803e036c83f91a28007000c0178445014107be2da8593034319cc2f140a19f123e8c0508f25005e000c1248f4b0b7e06840f78ddf003e2c620d0c003005e111478f8f888143000c01781ef1bbe02842229170814300bc00180a1088a3e22050d21303423ed490880a0834307bc6ef81a102d63daa0d0c1ef1bbe068416a815f1d0106862f88ed5242613940f78ddf005e000c1248f4b0056130c07d81e70b1a0682272c1ef1bbe000c021915c8493011427240d38b6a1792050d1d91ed5000e3c682491e9607bc6ef8e27004e46a48168fad227e3ed40018f25003e3c62001c2491e961e348d4902d1f5a44fc7da85b5091a07bc6ef8e27004e16ac8989079079e10947c483f11f463bdc069879920e2480c8858003036202828d4c78d04923d2c0f78ddf0412084c10b8f251ed648447da502d83de05b46ef478d9d021e348168fb4a2ff16ac1e7502d84923d2c0f78ddf042e007471380271e3303448be877122323c6402b478d83de377c00e82491e96389c013902d1e4a08248bf8f890b7e0344807877122321e3402b44698aa611a2816c59f005e17040f78ddf003a09247a58e27004e083c068917f1f1216fc3db85f320471dc41f8911900ad09261248fb523b23dac64491a89f7b15247e242db8b563c52124c1ef1bbe00bc2e682db1d0209246a181651ed509260f78ddf05b609226a1c04920590b6e90381ef1bbe08a471380d1005e17340138d431a8246a402480fb03fe4514136826706060c241af8f6b05b63c9400f859300ae1d048099205030a3ef415d902285b70b6c0f0837d22050b762d482dd03cd46a62f88ed4a0f3101c83c51a38b263a32898c5ab07a13eee02b9119234537fe2d983fd003e164c8724a99846e0d7a301c603046d1df62c285790d55179e2c985af0cbe2a6474640cb8036009c065418981f60b5408e402f805e17c476a81ef1bbe0624012802b005a3d2c7c491a923b5062689881ef1bbe06246ff801b09861df2017d1311f7600bc7da85af098644643e48fa30cba179a872d0e500ad481e0f78f191bbd44c60f78ddf005e3c647da44a98952128c2864189805e3ed40f78ddf03123c662018fa2831300bc7da81891e4a164c7dd85af09863c64903911922613c6678c8f8903de377c014802b1daa3d2c0b587b51ed5481e90384c303de377c906805683130624909ce8103de057c6ef4189839e481c78c8f891f7600bc7da85af098607bc6ef92131c4e0194023801901f63b54014920d00ae44643e481891f4619742f1859122ee3ef20c4c1ef1bbe3c647c481cf2426389c0238065003203ec76a8029240e130c90680570e861cc407f8f191f1200bc7da8fbb1a8635042218fa3031219742318425214948369068fa2a427481c0f78ddf004e3eec0178fb50b5e130c32f826101a2015c3a191190ef61f2415285e3047216440f082dd1f79098e1318e0ea40f3e8c903920d1f7600bc7da8fa30cba130c33f88a2a41b07bc0738ddea40f3e8c0178fb503de377c00f8f25003a3a048bb8fbd0b22032478c8f891f7616bc261865d0bc61f1c398846308ce109480a84070aaa3eb28bbc5ab09260b741e8808f03c5426624683ca9e333e8c0f78ddf005a3eec0178fb50b5e130c32e84911e32039c1ec858d0b2200743cc8fbd1d021cc42498463084a0f4278cc1ef1bbe)) (q (ReplayFast.packedGroup 6 0x32fc63e8c610cc608ec3f18a9b0dfa331433e8a9f0dd233222b7c17f02fa406c00d80570e7e1d0c3e7877b0e6220f46578cbf18fa198c11d84c308ce0aa454d856f0ada19f431c870b199120f600d80570e7e3f240bf817d20360eb464c823b107a0062400c67705a51d26004835902fa0d1c0bf8c05179a341c65b80db041e1d24696901b04a2324411d8d4511291d26015820f01b605f40bf866304be0eb43b7877b054a08ec80d8c908d3b05f40bc82d5023116be1128cd48397142c28084508247086c1128c80819b007c00d8bec805f00b48378f0a8013076c01785fb00120fc41ac817d068e0d54283817f0b46406c128812317522ed45e2823b004208748d183f507fe038c3b28bc117921d242e5844522d62eb407984ad019a1ffc212858b079218c434e869282470d1c1ac817f02fa002480d8251005e0fc40bd84050452100c1fe92971a062ff46f5800519ca072c11d91a3088a45ac3b080f3184a12bc400888300c6009c0918c6a805f05f40bf901b001205fc0bd802f17522f545da8bc50cbe08ec10e91a301c61d943bd9075054a2eb412d807d81f2031a017c17d02fe08a4201929717fa343c002865f0476468c3b2877b25120a92004c07d0452002494b802f18022ff433992b325262fb42c9801f256a44643e485e30b5e16c46068c35095a101c8b5402f82fa05fc80d807d252e002494f802f25724ab461452b980fa4a5c94f802f00124ae4646402f8452142c28084f90a0e466401785e70056009c67a8cab04923082614c229005e179c0138d1f088a30a295cc17b080e23aa956c229005e179c0138029255a31dc2228c18a56b015c01492ad17d54ace0be817f20364aca94fc01b253d4ace5f68bf91bff00b46ff52878a161404223512980721e526a2c44501e517a610e91a280fb2ea40be817f00f900260be817f00122ea403ed01b176a08748d190130f8a05fc0be901b176a087495940098452076c1ac817d068e05e40bf901b04a200245f68593003e01f43e29013030a0aec0ad816717d6440c5f3407d8bd219cc5fe40098b46002406d817f02fa406c114807d22321f2489485e880fb006c0be817b00ae05c40ad802b1902317c9438c7c8013036c00d82290476468c01785e70eca1da48098009005a1d2488c87c500fa17a421286570ce618b495a85fb19e930d61148c13194200bc2f3802d004e351467d844518694ade95b85cd0b92331295bcd450ba232fa95acbfd1a1e032c2228c24a56717a43398bc4a56317ec84952af87be23aa956c17d02f612bc0a052ab8b621792878c17d02fe43c2954c50b0a0217042e28446a54f15fc31852a5961a1c1458752a385de28aa950c17b11d54a7e1149282819b018c066807ca1cb00b4334858f04520ff42d990e4a53b100c2228ceca53703e44565299a0261de294bc0e901b62ff2943c303027d4a063bd83ab055149fe5f3814d17d541d613080cd054934ee2e381fe9863097c2dc802b054a41d40f8483f895a0c4a0edc17d02fe406c0ed834706b2095c0be834f02fe4a1c41f91e904e520fe618817d02fe4a0493f883f1a76097c8f48cba907f4a0441f817d02fe109c687928984be47a4657527fa50205f40bf8c0d04be47a45f84c31986249fc6044c31847608fc64a4c1d983a098412e8cbe983b142c28084f90a0e307412f8c3083b705f40bf901b069e0d1c1ac8257250a076c138928902fa05fc94c929700314a665f88be517da097411e9280a52f4a2411f834706b2095c944882d250a142c27c929908764a5a0edd289068e0d6412b92850a1613e421d81db252e4a665f8820504222fb477f8c04a52f05f40bf823f107e109c80d8caf040a00120edc44502fa05fc94b823f107e109c80d8caf19ca006400285bf007215f40ed83cd0ec21cce1f88732a52f05f40bf929317da08f494ac82d00314a4e0be817f20354a468478056907f05f40bf883f00314a3e9458417251b4a34102821b17714a3663e820f17694a2e945821d042231f2945cc91040a32da944c34706b2095c942817d02fe302465d8019039e325411d820510594a1e28584f908754a160be817f23d14a0e2d99070a50305f40bf8839003149fe11e8bec8c37433444881a510f5185630a861b0b1540c61ef80c5206149f60e981d104e149ee0998139003149e611a82768c331864309858aa4ef0e7c2a4813b033d49d62998535169949ce2c085770d5549c61cf8137033549be1cc83a70e5923ae47581af13c5419e05883eb0895120628b869703ba419c240526d89521122935c3810dc1120623584cd090123ae4758b2ea48b14c492252618a624982934c54b0df13f9e1a292688d5b363478e82171dc516167f382c884f31614356427584f20d3413a5269816e192413b44e98a22457427452678dfe29c2932c08d1fd1498e29185410e2a159a930c381031d0636046818ca4bf1c942b44b658a462d9292ec53d0ac9496e23a8104a49f0fac882524d86ea3fc2925c3750e460eea7b5c04503f52dd68c8844a8f5b1eb43f54b63872614ec376491587361c5c1dc47f1884601b23adc5a503c90da61b48f6b0d2e1d6c3f8924691d7278c48a924b249a06b40d88b6d11d22a742928d730f06451c4758b6316ee0e4c29d924f16ea0dac28c87010dae1f943f986ed050218d456980b7089649668fd80f696cb) (ReplayFast.packedGroup 6 0x1cc39a41ed9976011400440cf82562f4403780ce8257027c617806f18a5027e04f8bd1013a142c0378501089201040ed409f813a142c0378501013e411c004409f9976083c037809f019f142c27c843b07ee100c67891691a51027e03180cf004e32ec04f8c730036032c005c73f04ba002a04fccbb004e027c0a480cb0e7e415c77b8cf103da3f248d982eb025507b62da85bd1a52350420487e282930fdc201840119e234a47828d1a82571cfc82b817d02f63bdc678804b255e052204fc20f1975002e0e6874b1f9207c40f6809f0ae604ac0054c538076076a621c3f7253930d62e783ee97db163c10b85e29107242438588de903f207c4418bec985314741b686d697db0024023928697cb06944124ba9809a41f203ac07510f5207e40f8883910603d45d44bd987ea455a5d4c8830cee2084004850b0a02248c15190471071248e28585012099220e33b8009008a00ec1518839090205e40bd80f9110221ac421c1a9113921060be8179225d20e61078229196d208624088a4903f142c280844c8fab17a494c82a48eb70894653474f87ee47b2151c34706b20a8c12b8ba917a208fc28584f9178a10ec261c427154d0a8e151800909862eb402387d48973097c8ce83ac854700242618bad008e2f040228bb90b7e010c5d98ba9090200445e682110546097c5ea8bc507ea1ebc5ee85c9097217ec8908bd90b22455225ccbc5175212042858359068e13e412b8bd1087608fc213929a85472eb45e68045177208440128047178216fc0f8876f0ef61d6c5e8817902f612e4151874f015e22040d4886a8e9f05e40bd89890352248a261c0090e9e2f040258bb3009a2ee412e834f013a0d6413884c28eb708fc33482a48e9f02743ed44b9847212e2261c09d090205ec0778197110912e611d875b1769120600480e501be03545d4803b17c90b4e2be801880134a1400441d78cfa17ba051c10d090100261ac834f03ae0024139817d02f205fc0bd801900e320840d2880e801301c4420834706b24a4c12884c302fe05ec051881f018e2fe4169864901c622bc004867319d9028e03881db09864a4c1a3835904a22104004928b01450b4e285850109f2141c5fc823b2331075e0388841068e0d6494982510986076c0eb800925260d1c1ac825105a5075e12d928b03ae0b4e25c82d318fa097c64c42d384760b4a25ccbf104be3032169c4b9153d075e0bd817f018e028e064850b0a0213e4283844517f24664676823b0bd219cc3b2877b05520ebc67f8a9f0cf2210a038c34706b24a4c12881db110601c460e80a32516075c63e825d1835028e28585010cee0b4c22440718986220c071834f06b209c44208347252609440ed850b02f2140454f8839101e08ec0388c8518fa306c018844d01461d3c3b8880118fa4a2c8be8c90953f05f40bf8018910705f40bf801909860d3c1ac827117e22f9406c825d01ea200a420c3d325264a1c004817d02fe210400c41d78476075a420d28b107b05e40bd880b034a2072004c1db00121664954867721151f6e28583d30fb5207e1ac834f02fe05ec063844504e5130e0be817f20362ff41ac817d068e05fc12880050476006425cc17902f6207c0d2880c83af05f40bf929480430f4c943400983ae2f140108ce509864a5c2858501088e11240048749049232ba004c021001212e40ed83f10f451d261079150898705f40bf901b0199075e0eb84250012008425c81db0a160d640be83470a0205fc80d82510e91075e0be817f0986075c80d8bb48fff02dc07941d7868e0d640eb82510986076c0048021097216640be81790ffe2ebc94386770b82464c2f683c302351ffe010850b0a02111c1a3835903ae09445d4823b03b6002401084b90b3205f40bf85fb0cee17048c9862b0bda0f0c2098bc90032210c420867508fa2f8436d8bd88f4716643ff44c383b6002401084b90b32130c1f883f70f4633d43ffc67720911e8e285850121e5130e94b802102fa05fc2618bf90f46086c3ff47a382fa05fc3d187ffa0362fb23d1c02d003e015c39f9057250a3bdc5f844c389861e8c1a3835903ae094494b817d02fe006407c87fe8f470084285817d0a0213e4283817f252646643d191e925191e8e016801b252e015c39f90570f451f5628585012412111a3e7c5c70bdd15be33184628987130c39f9057047600842b792930f474a1477b8c7c8e93464c223456f847615ba261c23b0042130c016856fa5263212261c23b00364a5c00480210972015c1078225098632ac6428ccd19124844633814d1885130e149823b252e002401084b903b605f40bf84630f46415c1ec85b72036482464c44b9980a2f346838ced252e00b41fb801b02fa05fc80d8c91043612e4261407d97ea05c46004021a50a05f40bf807d17522f145dc80e30ade20f45ea825f0b72198c80d8bb5004208ec15287790eee404c3e787d520a915be0be817f0add01f60be817f00fa15be80d928c80fb15bc03e8bf100564a5c0be817f203620f40668c0d0c73015c84783ac8adf01f45fe87490802300489f8f0524fd01f62b78749107a01f468784010c7120f63a4880103b518e668f913f1e0a314c0a68c7680fb0d640bf850b0a020d3c0bd863504e601f4226456fa52e1d240ed835902fa0d1c280834f02fe406c2048251100215bc0158029195e)))) (q (q (q (ReplayFast.packedGroup 6 0x421c1e88099214608e412680c91922007c0688cb703a204bc00c8ced004a01140248057185631c43a0873f2026415c82a8ffb0f4a165c6968d35256e07b2068c01f0192013c01580570e821cfc8098fc920aa0eb42b685971a5a1edc6988c2b0916111420d402980c6013c038817902fe075c014801f08720a9a014c1d70052034409783e681a300a4097802903ae03440be817f203600146878caf0b26076a068c123004a013402380d1195d0f9e657802b02461114068cc2501a24a443dc41db80561e520ebc06300e210e401481db00c6048c0be817902fe026485182390192075c36c87692232015c01283c1907a00620ebd0a3019201c40bf81790132093411c812f024631f4339802b0972015c64c873f1f921ee40eb41db8052018c091807102f205fc000801f025e03a43398439013208e41268c7d0972076c83b81d7888a075a014c063009e01c49438029003e007421c817902fe02641268c3b0b46421c1e8848d08350a9e04c824d054d00a6038817902fe00a406483e6805300a41e08ce48053048c07485730e82015c016802b004e00a46108cab18ce0284181816b199915ce80980e9009e048c038850b02f2140427c850702fe168c21c908707a2026420d848b0472093436c9199193a00b42d9859100ae4424842446388720262228c17902fe0f9e21c809487b71b6482c83d88783048c94141db82f205fc0658c9883af05e40bf8c1b019710e4126809880c7048c0048063019601140ed81d707822fc46558cbf23da32ba1e0c1230012032c02281db00c6075c1e0804307ce006c00e8bf917d60f6c6068be7225205642c88bf50c7630421f3c009004a120409180570e7e3f24707825f024616d4240907119e90f0600480250902301465b8d2d003618e20edc00901960114031848107ce076c6768c05196e0b4e00d874883b7048c03180cb03b60f9c16980710bf600240218045004a0044240834709f20f042d9907107b2006c3cc85a317fa0f6c39886730b9207bc39b866f08c50f060918063001200942408ce50ce60f02169c00900860114012825b015e11446768cab05a6383a228c009004a12042288c05196e006c2df91ac88a30024012848108a219cc45142d380120094240877122320b4c02b445197fa32bc00d92911c1d0f9e6218d0707fa33921edcc0517d62fc460983fd0f5d076e00480cb0086076c169c01b003a03345f58be702b21a745fa41db82461204004802500c6032c022865707820b4c0ed8749196d0f066768bf919ca006c2018fba85d314041a783550a0e1a4c36d86f885a716cc1fe8481024641c20f7c5fb0de219e432a41ed8f4e34c20ebc1d707fa076e1fb8d0683af33b42018ce48197093c031c009009e048c02380f31041002e6128c6b17fa32bc065801b00c6002a065c0cb03d9048e038812303ae20e40ed815b001201340e5c12303ae076c0ad8009107201140e541db8452086c64841cb83ae142c28081cb08a1075e091807305462f340ad821d1769072e09188390b9a072c6a18229043631c464885a503ce0b540a68c4a839708a42d74123a412048c0ad800900e60a8c0eb81ef008a01340e541d783b6170c16985990246056c00481e70a020d3c283920922f61d440eb881f0df60cb435d83e7239612fa169c12302b64824004804b0a161404021845083b74aa40ed41ef841e1d6a0edc3550a0e048c77f859903ce073c2f786170c46162c349869f2261048e2cc80730a1614041a7928d0b8e048c5da8219177a32240eb8be124122f540f786fb03b6460c22341db97ba2ecc28085070982076c5e4412380e64a3410d81230b8e075c6518c8918be1664280834f0a0e48240f78c990df6328494391830982076c64641d78b32075a0f7c359069e4704911905e83b712743748b98839b076c0e68bcc83db054c5f541db83b632dc1048c9083b7085c1118c7c839b2ee41058bb482b7169412681e48293033c224412b902a069c41340cf81da002204fc17d02fe0b4a039c073013e017c54f81d1251d027e2858501209d01ce28585010b4a0794126904f001101c6685850b0a02027c2248073013e30bc1ac817d02f20d3c0bf817b025e010465d801904e209740384073813e033c0398c0906b20d1c12980f7025504be0be817f03a2013400c412d84a604aa06ed07f20a9027e067807318120d640be834702fe094c09580ed17a20374023801903a232ec04f802b019e325410d801f00e630241ac834704a604ac064817b11d6015c20491191a521f240f740dd82fa05fc67880dd197607448e740dd80e630241ac80cf068e094c06e812b82f205fc04940dd819e32540398c09019203b45e8801f07ee1d22067c17d02fe406c06e80cf18e50376095850b0a02112401d815317a1033e0958cf101ba033c65d8043007a30bc5e8820f228104ae0258c73008e30bc0208bd101ba033c65d8359069e09c412e820f1442101c0ad8d1a81bb03745e8809f880610040a48d291a3631cc89f809e81bb4a4c1f880731812010467883f507e634a468d8eff231a023c17440cf8a1614048259292813f0534627407380de027c61780cf03da04ac5e8820f02562f4406e809f185e01bc0ed801b0056015c39f90571f921d040e6850b09f201bc21d817902f6011c0218cf118e60f042df8f0f07b604bc09689911216) (ReplayFast.packedGroup 6 0x2ebc0cd4c13977e089c5e74c11807a04fa606c3df181315142234c0586a60942601c5c30d7130060f583231b292ff601e814497f31e240eb4bf584ee09c42e68bf1807e45122f2c3f10bc91e8e16a82508c3b18743d14bed899a3f5a5f5c6470d052f9e5b684d517211f6e29587da97c304a435981d6903f207c5cf47678ece1a6a4e3c54f074e271a5eec6b50df92f665d78fc497ab1c245cd4bd18a8a11a237dc6470df52f2630f86e2977b0f7c2254bb98a9a19240629164976b075448a4bb389e248c2119c6cb04660d7a5d7c0c121e91bee2a586fa817b030c05e4bad82fa0ac47e8498f817e263a5b2c4cd17212a8e1908b26938f1efc02289c694430e84893499186a60d14170498f81720062496c1e505c1217e42f858a9247182c55149158562006245dc1110031227e022914490ef0acc1af483d8026051241cc6910b15209e01f81fa846f01ac11b482185960d7a40fc70f173520062a783a70df91f6e08b819288a314ac22847b9873e0d7a30bc3790c2d1ede30492568f4f18fc321858a8f4b0de40c747a386ee077c11782528c831904322858a819f16fc06740d981b22f623cac5b517d900be1fd802e89230fd4248476f842242523adc5b321091d2e1c8923485ef14cc17b4025835a00923a4c591255500862cb802081470d9c05145e7843a179a3a1c2231bfd098e015826285fb040417e47418062403a21ac53b086910261c684088e6b14fc8b246e98a7e47f236ac521239907be2e481ee89cb00e4272469d8a2e1b52337c375122918e61b592468c4f0df476a46178a563f022d7c523245115ce108917c8adb00dc3d24555873242ca2a9c5a7230913e61ba8b64893714c49354481882e4632234c04d1fa9118e04b819088a3063c0c88065200910d61c986ea881314dc7c443e78b9e12cc1f743e39806300428643db827647ca1ebc41d0a5a189c21d43c18e423fda1a7c5430e4a159a19dc54d05f302d47e242f789963f5a174c54f074e1be2153c64705fd0a8e7e288ea849f09cc13b8065239d07d6297819083db0e9c8d541db885e10d428641d785f20cec17b41498a4e10748c54123807a4072067c1f522563852066c1270252273203ec5a1224500960d281b110ed00861618184801701c4005807d05460084012915b1781009601287da804301f40058021054601c4066841b210d0336005807d178a2f343398025175a0364151812300e205e40bf812f177209748be876f08721dec04c823905490096005807d019a011c5e080211792010c5d9849b008a2ee42df85010a0e12fc012812300e213e45e283f31c16416c3d78bd50f3a2f748eb85c909ca096c0f7856117c2154c5ca40cd8042002c03e8bc90a0213e45e285630aaa05f40bc817f02f6006440a81a5104d01f6066807d019700ec067407d80e201f449183f1019501f60668021024601f40be817f078101f61ac8501069e141c0bd804100b200fc01e8271097e28844c7807c819b01c4066845100110336010812300e214042838041007e00ec01e84bf019a114424040cd869e0d64138817b112e220444f812700fb318412e8c188043033403e8041081e008400440d1811e18a2066c07d080e002c01082a280fb002c038807d019a421c15140cd80fa01c4285850120d2032e843800880fb105403e80cb0016048c0bc817b179a2f14339892c80fb0334005807d17722f0415183f1024601c45e285a30872382c1e88bd509be19e45f0855914d901f603e812300120164410407d80e2142c280807d01da1122066c0710a161404066803f0012052403e40cd8196002c1518bcd178216cc0e883f1024601c40be817902fe168c21c801907a20264012848d047209345d78bb500460f6a065c41300e21e8c943407d82f205fc04980298c460252005c0710052002c1f887a3250e00a4038850b0a02032c004804700fa1132065c00b07e2008684380708017032c010800b00e2421c014841302da33a2065c00b0052456c038407d8b8a166433b83e30bd9002e065812300420024240800b00fa00940088071005216645fc801b00ae1cfc7e4824f008a32ac1d68cf50bf619dc2e0862901a2162a065c12300420024240800b00fa01c4014859921c5002e0128ce5025e012c023800a80fb1094004848100e200a40278359069e032c03e812f008e09c407988bb1002307203ec009004a12040108029024601c45fc87a30036015c3a1873100f9032e2128009004a12040108029024601c4204841317f233a400d80570e7e1d0c7e4873100fa17041278045008632ac63380cb19fe075c8a78cfa819719d4234407d8ade33d2010c0290042006c00e80cb019a2f9c89f921100f9032e03880290042007c0659087082605b464640cb80e205e40bf80ca804300840ed8071005216642fd8677235e076c0388029054e00b409180c900ae1d0480983d303da16640bc817f0e9241c42b6846300e217ec0918239049a41548498c7c854f05e40bf80950c4e024a0f6c5c10cee17ec2c490f101a303442fd834709f20ba4378873683b7002401483d32542093c0218045005a048c24080570e7e415c016874907ae318424d841319650346285850101a219520ebc50b0a0207bc068c0c30891018e086810b10dd00a6038806300520fc484340298052018c091807102fa05e40bf85a30872)) (q (ReplayFast.packedGroup 6 0x286a370c7230dc133b628f84d91f8530ae1568cec97930dd43908bc88f5b1a7434b87ac97ab011469d419987260662349c179059613dc61540d98e162f52019c03301b118ce0bc86328043008c01042b985721a4a8e7c3590016181c1a38256a397007c002424f993a093a8e2c54524d90c560908314969f010c5a74489808612228e0c37911762ed41734f37843a081479b51af87d21f6a8d5c0b501ed455e25791569e331fcc78c48218a8a208230ac1d10c29468e17c919d836206f448f51998c2e0f2a8c9c1b11331461617091d505bd460e11382250432362a006c00d013145f62d383d0a2f7122c171516d809243ba8b4c4ff0a1211328adc545097d455e02583eea2ab174c2c55151887247128a0ce0d097944be11182091e6d30ae1bb82d5185544ae2bb83ee86f70dec372512788461122891c34b06820b82890c02b0fc143d60098096a1e703fc08d50f1840a086c6cc50e3839e438a875c5310dc91f6e27f8509088d1a7e1bc87da8bcf100c2f3411588e20452159c2b30d3d1ee60bd87b89827304c112822919ad438e0e9825293130de445d8bb5131142fe303800a8c2b174c30a50a78a623fa40328462a14716741e750958d662d2a012d0a9004a2242847cfed2117154485d5085838a41fe0de887aa0ef0b9c1578334a0b3071482c506f85de28fa77bc0eb1ded416644881ab10f5365661d90590422089c6ca5059987636741068daa9b3703ac0728dc09b1341646cd82051b11416610d820f1dbd3fb60d8889085cb40541724f07883a1bdc22341158562045276cc57d0b0e18c262fc577254d1a7e34f8f06820b0d2c0824b679ee23e2c1fe8dc0914f0ddc7f64821a2da111a1e4c5a307910b46453907684570b44410421596ce085476c820b0446317a10acb670456085462f4ed99b06085c76c4b6796ce4164103821f18bd416679482091b552d9e7788ee10426362a44ac353068a0b9a26bc1c72099132e2658b4a89a7134c26b8b66852322541484b8fa0b21c6c53fc1c7122b06c44ed48a986f205e47ef891506bd0a4614888a9171e283a148ca7f143e0a4445c4895a0de22522c0c5810aee1a9283ec4d313e107d604681f4a0ef26344d8827b13412e3e13d827f1139132e2658b429313064c00c84f30209261e85881b1038e222a453c8a7131209f44c348a785060a3c4ce489b86560c8444d4897899e134c5c74895912a229c1478896a0df0a54144829b1415418e92188b0a0b7133c5a5483d801a20f282cc1c720b1225613e82831129416638d8aad209922a6142827b115141360e288dea01f14ac3134ffb873e0cea556c0b5207123f680783731bfe23f482688fe91fb23f480783731f6a3fea47ed00f06e637fc47e8fb515c22ab4826c08b1ff2412e1a682512093485412b4aad94d609ec556500fa01e25ea823c333077940b60d289a6a03314a435086e0a01f3f4417c81a513f5400682e85c121d53fee5718281155d3f5e3a58fe30f6d3f564fd81a512f50be62a6839905f13f466ff88fe9f833f8c36b47378a621cda2d4c5a90d4d3e2629581909e1700ec02e42e9874e05e436383811fbe0ba2782c3070661378e6ab8df902ce378a77bc0e501be355a76acca317f920e641c850c9bff37fc8614e1586e2384a6ffcdff2175383e1b783ba9bff2e748534325864a2d426f5c3991c3137661058dc28ddf0e34377496f821225ba0eed02d03b93506295918a9a5b173c831433f845a0d8c19f4b9d86e6384a0eec36703b92e0e009811c96ff04749304ab18702384a491c92317062ac43068b9c92472dfc304892296ff2dfc5564d298a9a05e47ef852f083a3f645ec4d1f86fe0d7a68dc1030a19343e2d2862885eb0c7c17a46d38fd61b4a347c68f0d4d33365a88ccd164d1a4e23b8692818b0e8c062927c9a17004c04a4d078d2e145c086922699ff1c9c90346ef8a6e1bba67dc3df083525be086896e99eb0d9c3db4cf18aee1952676c129196d33a615a831299ab0dc41dd4ccd863a2c225eec3a117b933262e2858a998b15341a08fc48c071a2c93986b884d309a43014cbf868a0ed265dc10d1cb132de1c686b3217e1022659c22f04a6079e2cf81e6995f166c2f785810d4d227e2e3889e995714740879240994f166c3534ca3801e016a1dcc37b18a60ee2496c37b125a1b923c8c37b0d4614a4372442b88561e449214b7f8c1e2dfa650c41d2001310e0628c4296eb2dd413a4c9d83a607441394c998842462a377c6b30ddd193632686510b1532562cc85ef192315fc3154c8d826e04c400c48778d9221da642c5cd2289207e40f8b508a4f149c80c4c5398a6126a301c06b0c050bfe6428b9e85d314c492282e90bf60bfa642cba10e0a2d42640c46d092a136c8434c7d88ea14325ecc54d17b131de30b81790a5e18cc639c8bb0f4931c629b86b3081213342358129094131ae21180968f730abc3dc492d85c216944964c67808604fa37dc39b0df531861cc8fc493ff173c35c438f871e0e444ff4c5f9b2a36041108d9c8df71c6c37d4c5385b24982627c53124c20b643724aa39546313c52042e985d20bfc2e48736985709340c942cb86ee0b2c6154c4f86462c9a621c64904e930ee1128229041e3ca2617cda304223762615c24706bd30962a68c20805300a41284c21833e010c7e24c1d8fca306e3f984089833) (ReplayFast.packedGroup 6 0x2fa490783ec8b1f49ac2e48eef0b1a2eec5ef821100721f845df82d717b628e43a44089a4d616b42d5858d0a1213fc0e78607011212443ca8bcf0cce163c2ed8bc3088e17345dd82112291176e5e7835b06a21afc2e58bbb0cfe2f5c13982110bb51e56747860706b60d2412b87950a1213fc70884488f2b3a3c20591a5011e4052248c2a324d5116e22d8b84818f17243ed40898c0e031c04443ed980e2fcc60a912117ed031e93580c7252e172c33f40c7a4d634940634115841e3302063c5ab0d92073c3d3867e81130224027926b018e09343368d25083604521f0c49914c90a8e94b8d24818f022402785d70cce031c08ac5ab0b1a141480a917f149e304c1df920f0fa1031e2eb8089009e49ac1f0841a8123483c24a408981d20224333809104520a8c08a8a6b080e3c1c45180b523250226151926b018e17242e68091080e104c044858d0d8e33bc65c8d370cda083c53b8a650d6644e208ace8f0c0e0d6c1a482570122137c898808f054649ac06385cd080e104c27f84f70d8a1b1c2b3928b0e520ea407383ed0cce04521f6ccb90cda083c45142a3818e16ac36481cf0f4d045608a8cad0452124208ace8f047216343ca82170f8e1dec15440c78122101c3ed40918a12181c80a8e8f09ee10ec047858d01ce23a2044c60724d63a3c2c6850909fe0d4427b8505039e4a5421d808f011202448bf811507da031c15143eda35e49aa08ad26b1dde0fb42578115203519462e987da81233a3c94a850909ee181c21d8089011e49ac27f8505039e101c04887db018f1724263927b008619440634091a52a137420384131d1e142427b860708760244044808f24d613fc28281cf253e4a842e484c724f60092950c4ff06a2175425881a300494a7e93585ab0d960d6c36484ff06a2141484985d104ee131c024901b026a07ea94ad01509b644c2884c2170b6a03a43399108a507097c8364e11807638421f1c50909fe13dc28283e2a4ff089c66951ad888a0a8a874c25b04be2ea45dd506d841e036c01591ac9e1b18243058aa69a1f1b2c3628d0e9e0f142487445f98e0a17e41544d258b821f6a675c67b0fb52f2e5e58a7287c734740ad83e2998f424c3ed4bcb8bd6162a524ce0b1a79291e88b92288cbb12646634147828e1972513c6c90d8e174418286b88ea713fc1a892288cbb29245208703148d05ce3a981728b1b0fc480a858d09fe49ac2e08f068b1b289c32e858d252a2f3a513c65d0b1a1ce68368bc707fa339a32ec739007613fc2c685090891176667592831a3116361f8858d23f617622edc25f144d16362c6824da52e073c2d586bf19723a3c107824c8b1b100c202858d0bb6085c0e785ab0d7e32c22edc1cf0b5649ac35f85cb1962344493585ad1e1a00ac3e18fc907a6309a2c6c3f10d9614241ae84ff09ee073c2c685db0d7e34b4658835106ae3bbc8bf927f05ae122c1888cd320de34922ecd29707e22f3c74790150cba176c2c785d917a6188c539465d839e16ac35f8bbb24d6172c5eb84ff09ee1b2c284835d1a5a2f7c94b8bcf178e0fc48bf847b24d616b477782bb07fe19745e5848b17b61a2434d87d90f8a08442f0528197ae2eec1ad835104e608449405297839e167c664528184be2872632c6c90d8e173c632483fa32220fc2345155a5021f1a78dcce70d7f1b2c3649154861b1b2436385d1061a1afa3adc6c90d8e174435b45a98d921b1c94b456da4d6172c660865f09fe073c2d584f70d9614241ae8d2d198e100c074816d196a16a42038cc3202a1d242128f1b0f8d124665885a9198616441fe802d24d612443ad80e919821f0c3e485c920ae4464663856d00ae318c00e8c3f05aa4a7624690da93ff1b2436389fea5372f1c1ff8bcaa53319cc5e352978b9e12b435b5163a4d6068493f84031d1506868b184030341458e67385cb1e1a3442613c573075a34446738445184d16a636486c50b5144262f1910923d91f4e39f905722c61f4a2d4c2d70b514a5694a8cee849b08e4935802b0b9634bc94b8c07049a34ac684865b01d212e294bd26b0b9634bc11c802b01b612e43318d08a4db1b2436386b70d72125c175926ca52b0fdc684526da2861f4a664c6cb0d92332286fc3fd005a437a5f4c01b003a2fa262ac5ab0d921b1494847c1a4d616ac365850906ba13fc27b81cf1a5a172c3e08d470cb2000a3e0d26b0b964a5469e8cc10b1e00ac3e0840524da4a1c0b28c54a52b196432e8d0ca2f745ec8bf529189161a92936cceb24da3482632c4ad0d7d0bce17782f318c94a2e1a483510d8a1b1c1da872898071b243638c02a513123c35252878b5641e2942d28512ba069c46f5285835206cc43d49d794fe275c0d781a512b1275e4eb81bb12354a0e1fa8d04a4ff1644689527d996200e4673526d8b9649aa3f4c40f095e1fa2935c6cb0d92073c2d5858aa4af40ac7458d108dc30dd43705247847a4152479c5a719d923be47989050c1e23ba479c60d0c1623ca91ac37303150f7601b849f07b948c62908a70a453067c47552278a860e640cf4c33883a30ca067c207019d488e33184b8a3e70bac7e48f0ea3db00ac10780568fa716fc3e951e9800a3d641618e509f87055c6b8421f86e63e22109c2131b1a36b41038d9e84273f0c10f82131dc53f0e77982091e5507fe01f81fe9a77003c08d4a1b8c1a))) (q (q (ReplayFast.packedGroup 6 0x5a463681711892048c5e341158112034c66880911a0a045416e81691891045604480d319a249ac2d6858d1a26045411391b4822b02242c6926b1dde0aec0488d051a26164408a8d110f8a1f6434d86891a2a173c2e88ce7225232c2069c0910112341477782bb24d616ac747858d09ee141416b920f1a261254624913108fa12446848591022a382406941158b9617342e48ce724fa0bbc68a40d39726298432f82111a22173465840c78cca467a048c0910112031c684409181223bbc1a48357082644fc8bd40c78112315468985910bae0244044926b0b5a3bbc2d5858d06920d5c34a82e3250e12346739065178e304c01690e08123022493585ad1dde16ac2c686cb0d920b5c0489093018e344c688859101a6197c2ef40d381123bbc16b8d13018e49ac04885d11a2a164434485d319ce16ac9078c49057616343e287c90fb2446434d847b20ca2f1c114801d005a4682063d26b0122171c0634091811249ac04882a31a11024604880891a2a3bbc16b8d130d1232c415d858d0b22084406987c50f861f6434d847b22fe101c4f08ce6818f022468440919dde0b5c93585c90b86173c044858d19ce344c6588d091a22164489440899d1e04540448415202a017c030803b011e03d2044d26b0112173c0634089a4d6163427f8505011202445338a5107ca12f2048c24d012249ac169865109710b4e048824d05a649aa044c091049a49ac04482d30b1e0224048824d0b56073c1ae86bf09710b4e2e684b881130f8c1698115011216ac2c686c9039e29442c7840b07860d741f687a71a1d0f8e126809101123a3c11c858d0d8a1b1c68e83e324fe19cc071858f14e629ec53c8d210bf219e4693409185a616ac27b8505077e02422c7c56d0c6a04542c6840b234a45a42b7c0b511d515b631a87da87db33cc24c800285a704542d586cb0d92131466382d286bb33dc6a384991a410b4e2d58115098a1f6c89885ab022a419412680891d1e0b4c68e8cb50c4619cc1088a7285a713fc2d58115098a4194282926b0b9212f4898824d01123a3c1a886c706ae0b4c1f6835d241e0c4433984b914e6299c51f8a7b0c461acc00142d389fe16ac08a84c520ca141493585c9097a093436481cf0f4e0b4a1f6c4ff0b56045426290650a0a12f4898824d01123a3c36486c508fa1a941f644b98422089c654435d988a314462d835d187d0fb667c8d3f1a96330c1aec6230ce612641088a6485df1a2489b87970d350b4e3398a5f171a084432e8cac849b0454044926b1dde16ac74784ff06a213dc2828167049a105c20a8d2b19de34640ad8c0705a60efc90786931a661254626913108fa188c177835d0b9234dc25e8499030625b21aeccb906b60d441398d2f0cc6097c56d42ef8d961b2466342d3822a093420b84151a32059c677926b0b56163436586c919ae0b4c6638cb885a708348b38e0b1a6e1724697424d822a06860b3850909fe41a402f4167881647ea08ac0890b5604540b3920f05a60684126926b0b5a16346798cef188a056c2e085c7003a2fec67b92831959068616985ab02ce483c77782d7022a022493585ad1d1e08e42c686cb0d920bbc6798cf9188a056c2c8801d17f603a411486732212068465687c721261dec67b82a520ea053412d8c2318d20c0c7b542ef839e16ac35f82d302ce08a42b6926b0ce63bbc16981cf0b561afc11480e909fe13dc365850906ba34b40b382d7022a02242d6858d00561f4402b91190f92458a169c11501123a3c11c926b0b5616340e78bd31786056c94b86bf0b962eac5e78bbb0ce62f5c071821121d229320b3c11524d616ac365850906ba13fc1a884f706ae073c0b38bc3177e4a5c35f8d2d0b962f3c5dd831117be0bbc9404167822a3a3c11c926b0b56163436586c901d2059c2e385d32126304c6778ccf19ee19cc8aa902a82cf03a408a8e8f047249ac0b3824d19de333c65685c1044a00ac9118cf682cf03a408a808924d616b42c685d71826059c0ad82d317f6333c656801b0ce641b401587e104be33f42e48cf685a7175c074926b0b5a3a3c11c85ab0b1a1b2c284835d09fe0d4427b8357039e34b42e583110ce60fb42ed82d319b64a0c65442d385a6330492b8a4d0f8e09843bd8c1f055205640b2889b02e2318c61f8cb5095e2d3a169c02b0fc212e46a341679d1e08e49358cf319b232f42e587c1005612e469e411587a61b2c36485ab198e49ac0b381152532198c5e785c117ad04560b380890b1a03a433986630ade34f4660811502b60b4c451456fa4d616342e08d2b1972056c1698c0682cf1634935858f0baa03a404485ad02ce17042e48d2b1972056c10785db20e1059e074802d24d616b42c687d3197233043ca822507b232a43cc92110e6230fc2b78167084a32d420990148fa702242d58e8f0b1a1b2c36481cf041e382c69e8d2f179640543118a4e8bab0f4c6928bce8b1f16342c785d517762f5c1088e0a8bab175c1e9926b0baa02242c686c7005a08a43ca87d301d2015c00d88a302b629223e9c73f23e61f4a451ce0b181d1e560448cbd1982056c3a78bf28b1f175c044926b0b1a17242c7802d04521e5465e815b01d2176c7dd4795805a49ac2e480890fa200b42c680e90f2a47b23e8c5d70b56163400e85db02b6000c62887e1241e33623cac58d212d176e2d5858d0036) (ReplayFast.packedGroup 6 0x2eec63f8cc10bce2fca1d5c0890b6a13041d58bb719362fbc201825f003641b21d5c59304760eac5d544c19422282c201825f17ad12660448c931a122f3c6038d2f19721f84074823b18610ede044835b0692094484387948757100c00f9108862b34545138cb0861b08fc5f740a58dee029402542f1840a086c5dd41a18b3a40ea067cfff11d5029667585f4809706843638a7b019e34e402580a509fe141417885c318060c5418391d3097d0bc6178804b1a0213fc282830d097a131c8e483aa861b0c3453343ab97c60fdc68b430d819e34e40258d01014a02246528497061a332c18a8d4f09321acc6938f0f0eda404c8cd91811a9a008462e43158d921b1c2e186b6861b125c644875b17ed0bc60678d390d961b241788d490b82167418642f1809615b2067c04b1a020bc40528315144e332c0678089194a164c0258d0124da17248948d48862b012c680831517c60ff40448ca5019e164c86f90fe862b033c88b8d4f0096340463d8efd19960bc43d740cf81120874652404b8342012c69380cf1a7217148e940cf819e353c0448ca50b2616c418a8c5d0756404c3e28d170ce6178218ac04b1a4e142427b9079091a168c1e5843b0096349c24683cb062a0d241a88d1708062f8c020805d011a0cec5c683bb13ad0c5627f8351062a48a21d5c089194a008c36486c5030a008415d90f91a990c560258d27019e353c0448ca522ae12bc2bb919b20f2353462e8749202e0082186c85b0b15012e26480cf1a9e022465284ff0a0a1bdc69c8593061a4aac3e18fc9009631ec2608ffd08d2332a025c0cf1a9e1bdc69c8089194a164c18692ab0f863f243e29013009605b45f1404b809602940448ca50f6a332c02e85730bd230dc0768c16861b1bdc1db40cf819e1bdc69c40cf8b52349c1d587e30ea502960528be302d6338a052cce3011232941ad835106ae0864052803b007e00f461b8271199631ec187825d05da2872052cce3019e02940448ca50d921b1415d82bf194e3532052c0cf014a02246528ce304320d2436486c506ae0c342cd87c7194d0c36044834906ae0b8451940cf99c602940678089194a1b1415d82bf057a35346ef8c5c819f029488e8d39014a033c18b8d0101120d241ab82e115f60bc61fa8d16819f353c0448ca519c608641a88357019e32a466540cf814a033c6808d390112329467182191a2e0fd452840cf9a72353c671835106ae174c8ab8c7b06260bc41358d170ce638fc59540a5819e332c0528505061a11a427f9117098102960678ccb03a20c3435f83150b3202942fa86490d010c5618a8d27076f34e41d5c3ff1a2d0c56671834906a20edc1d58b2e861b1b2427f86c70a0a0c3478184bc861b349c68083150ea60c348de8d4e862b074436586c907f2315469c40cf9a4e02246528ce3158a31ec18a8d0118c6033a18ac35106ae07a418789ff18f607a46938089194a338c10c84ff0a0a353c260849d06292b160f48089194a338c10c835106ae2b143f18d4f19530c448374ac599c6349c0f4834906a20edc1ad8d01195a32a46a4827304be318c1d58ac4995b07a46938ce309fe0d441ab8505062212f4091816918b932a60448ca5043217249368c6387e6345a62dc5770d6d06860448ca50d961b240d08be30446082469c8ccb03a231562e3859d0b1512ee07f8fd90682063a0f6c1ed0976112a3eac21d04761f52628c6c50d8e1ca2622c083003130fe8288d5f029635c21f1ca33064e29121f0c3e307c130562658c14984716949584c1f97161c2c59c4c15967e13345a3490d836206f44864c0f81660e8c8014bf798f6127c6a74be98a4a499a5e5c72914e12e3627b84ff0acd2b6e2a78a4e949b0e545264a77865a4092535c5350e9529961cb8fe494bf022c1284a4f8e2e3b72526c32d23d529265248ef3044a3632524c219043636b251cc2fd06bd28b684089e1843208741028f2892db02dc13a49298432369a492c089047a00123cac35b0f29228e87880048f5b145c235810d0f591f8610d8205043a36723eec67b07751f4e1cc83c08fa302cc1ed47c7a5120b7a31ec36f0c791f0679182111dd115c605985708f333f045b14797868a0c0c13847958112094a370c08906b60d2412946d786e60ed2352c39b0e2e3fda34dc0b32071045610e81148d27022478a465183ea480c32846658e421976310924c8ca318b492241938702064a31ec32d0c790636297818c8c471cb46ff46119dca083c6c745ff8e3a15a22fcc21d040a3d022efc3991f79176e1cb906a8bab14942b245ad8b2a491a2c7c52324b916361b8918e87bb16ec1ee457f8a8e14322b8c3a31f89124629f850c88fb17ec2ff827687db15dc2bf862c87cb1d042b8861087c70434084892887c328b4085892481bb00b400f80dc86bb164c2f142ef86e63ed2171c36b0c16144c36b42d786e61142169c5a10db643ea151c67f04aa2a6a126c5dd140105c61de83b506ea1c9a08ac2191ea9034e2fd8cf10c51024629186e08113141427f86c90d96163474785ab24d602240488d0501a6334408a847b22621244684822702e2174c84985d119ce34447048d15097a197c1f04171849a13140b88bc6849b32c41138ce724fa459c3ee8d150b92344208ac08901a633440488d0524d613fc1a883570a0a045468492970b86171c25e831102ba)) (q (ReplayFast.packedGroup 6 0x42440c42bf857e0ef441a85870afa07440e78a2d07563bcc1028f2a857f07440e782bf145a20d215fc3bd0b0e15f42c483ab194e160c2be8017039e04640b082bf0e92204420c81bd0bda434c427474982de39d239cc69710b90afe72b8e7f057e390a398c011002a05e404980088db3074c0ea837121c642fc1af46bf87320dd47ef46b9843608146d0464f8c9e071c0de88128c9f20540dd88568c97192c0b1816d02de357a325c64b1b5205846b2464b82d6057c729462b8c56192c0a9815f1c5d192e3158d65029635da315c16302da055c6ae461582d6054c750402986e2074c0e780150052438a2f4c5870afa1d641be862921c5179e40d860b10190bd635982f48bc317840d481b30ff9178640981a7100917660bc86c507023f7a1abc8550c16214217ac2ad05e90ade1ce822f04ee05e41be835f056a0adc1ab80850031171647788ad115e1824459435b84ee32744c7424f81120d6c3ca82510cf2093a2dac54507be44122d8c399249513be360851709dd10a621484eb08fd16a62a180a487130e8c859438787120e1c596869b1581166e05a91888adf0e8c059819a8adb0e8c17940e381c61be2282c0a70be112e61b985251ade12e40c744c38a9a13067e28c2108a112e691382c10aa912661cc8d28885b0f7c8ad4357845e09c47ee8c2304a10c3e2a0871d07361be2179c543216617c40cf42ed8c9e192c2c542df8606209a125c24704960d7a160c0650be1081e7e281b786820642071c5c9085a3fc2052c5210acd012e8a883d10b4e1b92013c04108160fbc2628149079900060258001014a009c07181b709720224284834909fe0d44363835705da0bcc3f19157095e0c442bb85cb089a1fa483c82df05520b045158207146a28bc20186b31a290bce17682f31962100c8fd8bba85e70bb425c835706a20c3c632849905e628fa24ccce102aa31e21dbc48d02390bb61ab83490e721b2427f83510d8e14141da91c90d7a0c3c17684c709c6123426083f5199e055463442ed8d721aec2bb8a7d20c90b8643888d7037225420dbc001014a06dc071c001014a009c0718efd0e723bf405285d70002304c52842bd9e9623aa071c5d306ae0d448ab883e804f000401380e3014a13fc1a892290bae445c60940e394a2009e00080a5004e0bb434a808906ae0d2417081d101c6323c15e84990d7e168c68e83b7098512662eb85d881c70fe41ff8ce707fe0bb434a808906ae0d2417081d10d7e168c071800509320edc54444c3847a2a22176c1d105da0fe41ff8d130b4e3c6a176cd2303a2175c2d386bf0bb1009e05280270546029400081b78972294206dcfe30869009e00080a5004e445c1a88349076a12e427f8357061e067c0db80db0986334a06dc0db05da31bc1ff8c6c836f13fc27b8a37131606dc2b18a3c89870ffc66844c199a231b40a78c4889330af41ff8498857b334c15f8d22840f2f7c0448bb7177e0d441ab8bbb0622081c95140a5814a0af224cccd1057e344a232c03d01f6051453e811c858302242328c83193e0b0461e446599ba0afc1618c40875719f431542bd800202246498cd704320d241ab82bd230a0eaa15ec08919260afc15e8d3323aa31321d5c08919260edc506823d0476301c8438d2a86bb24348168934862b022410e821118fd0c36044821d04522eda154c6c90d8a169c94842a3a536100c2028d0481bb08741028cb88003000428484ff209e017c00040db99620ffc65a402789fe0d445234001814a012c044802705460aa400080052276324c5db8c8701d2036a000c0dd0e72087418687c50f86404c82b86d90002007c6c38bc2861b08741868d0d19ce19a42d9835c861b087474540dd9a1234ac5e78cef01d2165410d83f701b90aa61db86cb0d8a168c31586790fb50a8e1db80890d961b1415185a3210e18ac32b8679055200146498bb7190e2fbc64d82290e9d0aa611d8c0717fe2eac5fd80e90e850a8e04480e3055203a41518c971a5633cc339874285470aa40748089047a19b46498c8701b708a40168a4a804f0294025808901b6009c15482a3192608f469542a981122edc11e8bd28547012c05280db004e038c339840301d20a8c473856f01ed0a8e27f8351235a19fa071c9251a19009e06d83d30112009c07180051a1a2f1c10e8593003e19a418a86d881c703ac0138089076e036c0718bb7043a19cc15184450cfe285a151c3b701ee22c2071c673080603a454d88ab22a619fa013c0e301b602246498d091a562f3c336859501d2086c00f90550eca1da43bd873122320aa415283a9004e109423285510d79009e1db8349079a0f2c2be8027185a011c03284510131009e0448c93003e086c074802704ba015c65c840108d2346426c86bc81c7036c1db850909ee10ec18680e31a1234ac5e78c070cda109c0748aa5115a351433f40e381b60c341db808907560a8c0718baa854719cc20180e90545038e339830d09ee142421d808901c60a8c20184c317a50c360448499061a325a24cc23d0476302a151c2a31a8a22aa1d5c3d3011200146868bc717fe165410e86690bd20c563b090131f921f141d583150b6217821d5c02b184d036e1db80890d961b2436285a3210e18ac31886570cf2185424c83ab000a2f1c5ff8d111962036c12f87d487570d6c1a88273098208441d544c18112) (q (ReplayFast.packedGroup 6 0x178653e874f079d024e04982390021176628f84e28b132e3c153420b8d5a082c7a282091ba9082e111820b1b3d161e1bc81f48b070234297854d016a081a12cc259031515f628f84df0ac114b631a92208a27144c8ae869c8a0b4234286442ba3224502185c52d0dc90c26185830906bd0b3e167868e856b0ad492d43a58b56483a18ac57707990b8e307842a85bb0e0487541b7833a066c27881b685b712348a842cb8596242c0dd898c859706940d78926822b0454002424b8112092a138c31f1855093e044912484571c1c53542138a3e084a0eac39514ed066629d819883a7022463f41d181122eda0e7c0891925072638682e2838320f404b412b81120b2a071d26b05b50376044822a81a30e541e0402986ea0e6c01440c588da136c21640298e2e038c527401785ba095200ad1330a0a40e2008c845002a03740084015805221140e881d3002a005c1a0837106fa487c0954017802e03140e981cf04a2022c2be884a818b074c0e78251002e022c42c81c3100d005e068801710963ed41cb824f0ea5005601488450bd2070400a80c50392203c0dc8802839317a41d240c5818a04aa0e0c5e903a2074c1a08371025609c405b85e9018b03140e0412b8bce211a008c37f0e62004206ec37f025500a642280dd0b0e00a442c41c18bc2179c412401183a60754008858283570d0419d40dd839e074c0da80d10053074c0e7837121c6181c0058029038206d40e487250cfa0be40e881d303aa073c06e835f076228b40d540dd81ba06aa0e4c1cf03a60dc48718029038206d470a83148383201c075828503820e640d6881c838307440e483bb0cf2344412f8cb080530dc40e080150bd200a40dc880680531ff4014828d102d161e14488068b071b1468f457d8ea61b840e88a65005219e417743a583a2074c0e7875306e2176c3708251087242921abc3a506bd06d61be8a5e81a3179c42c40158b0e15f40e981cf04a2034487140118382176441785d9002a0044901864e802306d40e080150b0e160c2c483a706ae49bc32a80108b1307042c440118a46004400b872d208616241cf859b016a0514257844a8c9f20cc14b882c836b0d040da81c123b2193a328c205043a3d222ecc341038200542c3857d0e72176490181f50c5a313c19b45d98e72070419a839f0b13162437181af101116265f288128383160c2be81d1039e07042ec85ef0b120ec451645d983821c8c35f80150126480c0d545898d8a072636c809283831afc1ba8315036b00542c3857d0ca10056403801510b21d2c0e488608257188487140158e96032400a86bf038216240da812a8b131c845e483750a62197423141c18e9607042ec81c5072e161c2c1857d0b122124146885e8ea70e5c36c41c18d7e1d2c09586bf036b07040da88088e97070c3a5474f89ba410a3a5c74b0e4621623a5c74b0936148c00b88591f460ef489691968e9720640df81a710b220a435fc17b0d8a1afa3a4cd97041636ea398d0bf21c51b8e0d488288d9f148485545ed8e320a9a2f3c1bb1031142e26e856887570ab4683435783a2074c1d1877a832714c40c9409381260e5c425884504f620d218ac829034a206215fc7010e9508ee24184368427137c8cb40938426160c2be85ef012620d4422834903a2074c13d884b0fba09ca109c093106a03760e881cf062a037464940938126176400a801103a607541ba835f00120264398800b0c0e13e40bd85d903a2073c109928d0357202c40e81ab1061084e00583750c0e1b8c38b8bc90022002428585010b0e160c0e881d301da09c432a844c812715f42c48213057e0eac422875306de0dcc1d986a70e9e0ea42c1857d039e005411d823f012603b41ab85f3083215a42f6875b039e076472281631e2d0d5e00a81cf047e024c064860703a21a143a483570212179c40b423b8c0e08ec367860b10ca1a142c1916e8d9f206c367851f034a20ac2a185668ea70afc0e981d506be074400881cf00be4a3c41a474f802e04621d5c84507560ed239cc1cf03a228b42c1857d0bdd1b3e40d81bd10c50eae109837310ce182c43290d30ec908fe11f823d1bdd0afe10982bf07560dbc36787388bdb17b441847398afa07442c481cf0d4e184441a46cf83a2073c42286cf106a08f46c9820f1dd11b3e367886687570eec15fc21303a6075415f835f039e0744946817902f620744058837105a06ac30588610e4a20ca15fc373057e005406480931ded0afe1d9837306de07442c481cf106a28b465381cf03a2184451685830afa00542f9880701f202641e1823b90ce1ce4429421380163f7c15f823b076620d42c3857d03a2073c51683ab04251ae61088d8a8c231ae4308423b86e620641b7876f002e0dcc08c879510a6211411d92311db108ee08480150e9e08ec3a94795802e04642c3857d039e00540d28795104620ec2d486310132213403d8dec8f2b073c0848e430e9e3b623bdc0b304e11dbe1b987648bdb06f440542bf80163f7c1b9836f0b0615f415f83b30bda17cc20c85690ecb21840de88188eb71d9440845ed80163f7c1b783730eb617b4422476d9c9a084473d47699dbe084478845ed802e046441a81d90bda07440e78e39042239023b2c1bd109d1d6e1b788528ea702646f2474f834a06f441485a910c11d267438e7b1c9a380c338876e8bdb) (ReplayFast.packedGroup 6 0x154441d872b037a06c44ae8b3d8d3e276a41dc5450dce15440de81b112ba276c05a833b0b3620ec1a0834d026604e417f87dd0fe2062c3b28837102e297c198923e966f2cdc3838b3c94973f141a68a4b040d2f6679b800497af1b2c64c4bc98452083c7a44bbf8cd23e9249ac9351d592eee500870714110ade15b81bd13050ade38181bd130907de2ed81f7056d094606e8250976f1b14294918a8aff1b1c2bf45478a8e2f725d7c41b1757167482e4b8f851a29ca2fbc57b0bed2e1e85c8a3696f3017401e804124090ad609a82b496df06c44e04a9b8a8a067c09986e2841b2a6c112820c969f1c0c5c3447d8aee3be212bc397045e0dc47f5825708fa18a259dcb2d1f2e197c7cf4b2d8cb619a47cc4afb82fa404235cce9b04a9014602886b8861b0c345e746b98fc21ae46c0420d841a366212bc2570b4a0942576c509181a0002564cb3b0e062cf2388cac90e261c445d14ac996ae1c345ae4ac596be1c1c5ab48c585062312176c1df05d9173e2e785c3083528d651a8a06958302ec8934aa582fa31f2465c41d088e4774176468d8d1a131a43ac4f32399018e03188750212232a54fc41b0b3a0f421abc6c7045e0d5a528c7bd0fce294254dcda7041e3c9a54cc68f107d2116297884494ef20cc3974a6f86fa063a32ccdc31b8e19646e24a6b8efa0b7240bca6b102e2c5251aca3513e10a26150828915d129ae40b8a6a88bf04f409a801888b7117c22d4a6b864e2bb252fcaf716ba1a5c5a1499193220942528c907119e1a7447c4a4f91f2241c34b88ce89df0abc18c4339867213ba525c4f500d9291e22184c6946f021400c40b98a9202e24ffc9ff1fda27fc8454a358d2e270a515ca070e1a2802513ca090e06281a50ec1b1111d28460d88884911b06c444648878362221a506d1ff11e102e61d18fc5033e02e435f49ff9316135a4c7c25104aa1664740498b8a920e642efc19f02661b8c2ef43ab863e0eaa44cc8b5050622622f3c5e71dd126261ca8cd492a3003c08e4935829a3972492c01301fa2a62486c89717291cc62a691e10e6123be00783ee91cf3ffc56446918d2246ea46bcbf90ff122ee3938ff89167213c7f746419fc61a7210ac061042915b6292856c84ef09dc0e188fa84ef09dc32048af881a1a0a456c483186522ae1cb8371045e457c7764877a45a1b52438c36f1f6919064bb81b911f5187638e923086b70cd4600427784ee27d40d688fa84ef21c425c8b4a817f08bc1be83a302f6187443b864104ee0d6c05f80b9175a13dc3e34201975a08040a24871972a071447d4867984a1d4a432c1251649218e207844a90c33dac0fd804923ed217e526916d03a921766b7880d873e203403290b290b749841608fe88ccb14c433248598e42215e62983bc901314841a7449987321b142a6849910123f1242ac71d14dd214e39282ee8df30e8435a86f890a302b47e248498e5e37fa37cc54b0df121162a48179083a16d428684750dc5068e2a486bf0345064e4248fcd108a064a427c087003100561d38014909b1524236852b02f206747e282070d7e0d448d344bb817612ea425c37d23b521268ea922d05b9211e0bc918b20ce108c356469f8a9220ea26dc4db0f22421c34f4845a2a20b7241fc1930a62320416e44db8a6211b4351811709b6125241dc531016a0674103807f0d7d00a629880288e370e6c38d8ff88df31be437e86470e5d204e23a8133022247ba014c54b005106de0db80ad815a029c00c44fd90720e7c295819b1f8a04c427e87dd102620da41cc0ad24e120de356900c905f02b4417455386e60e64260404b870214c402581930aa60f442d182dc898b010489584c4906b0e6432791f883af07ac0eb4833a26a3fa493082c1207120c629f85658a461c8c2b2482f814e1ab40c6482d8dfe00022b6c37d0e7a02142b6818e9057148c394482989ba209e1ef81f2904b14941be873d0582063a411c4f30859206e3928cd48ed3150c292856685ff0bfc3b487110e162e9a3b4c2ff10362d722fcc5f90ed1207612280dc90371c0c5af481986fa022c7ee4817863e0c8457b4815808e3f3a372c5230dc9204e3ee91f500d920465848b910d2e2e7a407c4170b3a12040a483ce8237342c08d480d8a86202e3ad819e8977153420e852f0dc612ec1a88349033e17c40c744bb82f212ec286449986e61262404c381214d201e107821b1dcd1ff63fe8b710e1a2de208cc019023204740428f88900b0df40c84803855a49023fec7070e022dba3f4c0b508951f8e29f91be8ecf0c1c19944c38ece0612008c011098500a60088028802b004400a42c180220b02176c01105d915b6008856c85e7004417942b780220ada260c011098112e600884b88fbb004488847db802231122f8c0110be10b5e00882d68fab004466447c7802231ca3d7c01123811e9e00889888f2b004441c476f802240623b2c01111751cde00887368eb70044646464d802219323a9c01118ed1d2e00887a68e73004460c473180222f6205ec01101791b8e0088bae88a3004422846418022190236cc011153d1afe008927a8c33004430c46ad80224012350c011169d122600884888d1f0044350458b8022162a00cc0110031197612581e4806b00d48a7464f89e2067a2f4c5250ac5179e10d8da28127083c6c94011812620d4008828f10b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e47fd8914958b06c44ec49b9929618640d889b905f22b12576c3990116189c91a84f1184240740cf4ac58a6a144408c8ac508b22bb4267855b0f761fcc5784aed823227d2562cb2b13e61024359827102521fe45b7873b0c2e0bdc4f749b98362252c30c82f90aa226e445dc395240622ea4a5d19d15da2b142678533233a186428882f9037a256c22c855b0f761fcc204894a957b3ffc55e4ac58232468c0de89568e731ce43db4a6b837a06c448c47df8d8a184e7f4861300fe1d6c2b746198fbe0464535861881df067409180ee94d702d47fd833b0b360d045354a99a12a2c52535c0f702462ff40c790b9098a121a3efc7df1229186630c87dfa34604643ef47c7941203344e686b31d8d15c605985710ade13c43e391f9124b048c07b4813836227d23efc1b10fbe0be4492839110261c841de8c531531204e0d88a070a66133c28881b115e21fec3d0855b08a623ac3fb87e7248626ac045900f246a03d407c8059102606c44554925872a0f0470384cf0a6606c44558a07201e249427489aa924b087c229864511d522ae50389f1071a270a3efc2f913e91f1e41c84fd02621f743ef46139fd201fc93083810a6205e41cf88390fba1ab43e389250c2629aa322c0b11589176e2b7857109fe02cc1d1817b0bb6400c45580490c8a45124a5cffb1295277e0d889de95e310244e64aed85f22d7a439c1bd038a21ca0dac60d16b104660da8fff02312b1602c80f6823304648474a479352183c5014a1d89d2281a0fcc1f90665284622c8a008233071c0d8811913b527fe05480af003127e6586924315111c4e304892081b3154456280d90e262e924c0ca090e16276a1f1c3e30652441a08cc1b5233a15444c08119036226e6500835793320a4c4d54257872e0ccc36b4119872e3fe4901872706e605e4045825106ae095c91a80fd015e04624d7c22f09b526060da888d816e19245de80f71dfa09d2423c99903b226aa10fc373043e42e43ee4251811609423f8c61706651e8e05b864916e9177e04c80f4846f06f40d88916836b1fc40da82370736177a11bc2370fe206d40d8919d0e3628041438998836b06d43d1883f838a23c23d3c1c511191e8e3f882f9036a1bb60d889ea836b06d44ff4513838a28420dac7f105f206c40da89b88a0715444fc8a1c836b1fc44c581b5072306c450441b5836206d41c8870714010e464ff853503621e8c288839108b208ac3fd87a10502156c4d5900f20f90e460da81b1140108de0d889b8836b06d411b81c5118108de3f88513036226e40dac7f1036a1f4c11b42d9838a21ea11bc1c51fda1fc40da87210aa20b648ce41b58fe206d428181bd038a0be45ce887a836b06c40e288910362282411b87f1233a06c451381b5072108de28181b50fe20e5411b8ff920b108de0d88a270aa208dc1ae827b2325140e3f8898b0a05177e2a485de8a270e642a4819f026602b46304503838a06c444887a703621e8c0da87f1141206c437f8391940e0e4429a81b102f215144d592430fca1fcc37686eb0c6a1ac457690670a2641f4274845311d60f7c6068bbd2192140c523900723f11e9e0e281b10f461bfc0da87f124ee224411bd277140e08dc4d7827b133508de1c8853506e60e541da927702f215144d592430fca1fcc37686eb0c6a1ac4576851320fa13a422982368a2714ac42391f8846f23ac1ef8c0d177a432411b850322be291a0dac7f10f4e38541de8cd5069a27fc0d88a27233a022c0da851305aa48d23d3c6ff13fe1fc40d887a30c4e022c80784f1246a20fc3d38399036e436c0cf47a793fe022c91a86ff0a26044407c80f5182200ec05587a68a2706c44ff900f20fa189c27a8512907f27fc31384f5201e49dc703907d0a2727c45038a0913861a7429a83910fca144c3f984530dda18d441f47a38fe2468c4ff476f8c1a2602301cff901160d341de87a32469136e1b9808b209206d20ebc32303ad0b6624d85310a8a3fe426d876f23f20e541de84e705b2047486d860322c12a667fc8395208d08de1348fbf046d20fe60689e28e730db41b389108e6f182430689ac856b04ec15a87388d1f1b1439b84230a5205e45eb83e907d61a3c41f44db8e4214c48fc876f09b5283631f8af0903f1c047eb445b88b6283232ec5a50cb91eb63368b2c8efb0df45c3473782f2350224cc2f909310e3626687ac85eb0e3417a468d8e22207a262c40b09890e1e20591a484a33bb41178397239e0dc412842f582520bd20f6c1ed10010e161c283868c3306f44ae44db87be15141c0849b248a136c939877d0c32436c39b868c8edf0e04298817917ae1dbc1c0906708a22a62578c64315e1136e26d804a92c3154426bc96109ad20fe356883e8edf190c3b78af18d1e19e416e4a9982f214c45eb86c50896211c1f48a989077042c57847f1838e20ea09cc0b50676166c1a6813302721f743f886be94971afc0cf481381561d92360c0f501f202c402f41b78a92204c0db807f015a1afc0ce44ed8d821a5c18f82ad021a13b20dbc549102606dc35f80ad149520ee41d9277122920ee2a8904d1076151459e81bd036225845ee89df162e0bfc5b080b50676166c1a0813302721f74103818b149614ac3b28b4507562be25eed04d03622ab44ed4b3d907641342a881bd03622cf44b0c961155a275a41dd04d0dce) (ReplayFast.packedGroup 6 0x2742229c1190022071c0d88453038a126422c88d915de11fc1388b10893306c40e3801113a226f413883c1072a2722229c45313cd11fe36292030c25116e59c84598e422ac2229c7d31665075e0e3801103ae2e2a0fec0111715075e06c81d703f90ba63fc873b17d9075e008811916fa2ce406c81190022071429a802911e2381c30b85711642102409486b30ff21e2439d8bed15aa075c52941fd836200440fe8b01038a06c4008827113d623c45908011056e2e2414cc38d16f507f608c827716660be44f340d9838e00a400881bd10e60be44a940298dda00460e380110dfe0a6401481fd08b2114c17480d888b307f4008855108b21c1c0de84d688b307f414c81bd12b5114e0fe82990e2200420fec02900221bfc5ce84530052004437f811908b238540fe445980520a6400881bd038a0be443f870710f1114e01480110dfe2e740148299002206f40e2897f0e1a0be443e43b985f209da014c3b9233a114c014891488a70a6400881b114550ee6008829903622eea14cc0110dfe0a6415382990df629fa176c1290d662fb215bc83909fa029c22888370d5a0d0c3ee875b24390a6617680110dfe04642a88299056e126c1dc8ab1038a15649308883204e1f7c35d8b5f20b62a647c943b98232004414c86ff056e126c2a881b10aae49844c090271ff20e540a186bb0f8e27d215bc011053246740de87d312b90a6637f855105fe0a641cc8ff9056d0bde1be808b08fe062c313811109e202b407742ed85da004437f82f70c4249140de8e1512b90bde00886ff0aa2385417f42ed85da004437f8621248a4672176c011053306c451342698516240a100c9b7052e2672008c1c70021035e14c8a92817f0cb406b4011838a0044134820111be02fc5568268840302fc2a781190aa207f410084cf05da1bec2a9862f09c20be42e2845b1f190bb610084cf0a66046405f81fd037a0be443e886d09d2116437d887884d306c400889db036202fc08c839b1026133c176919d04d214cc37d89ab14222872176c119017e0bb40148119017e204c29984cf05da06c437d850305ee0ee4229845911d62704501838d13de191410f43b9899e14cc0d88a1c85ef14444d6899f0ff626a2176c6a50df61262134c7170771080608c82f911f507f62a783a7184244d481c817b0d8e0dd456d866f04d228e2008c0bf0a2204640d88011040207f430b84cb098209dc44588db0a660e9c2a79039226a3084419812111c2162446e84590c12156c3dd87bd0f621f9c17b86d10d621a5437180bb10020ae417687ae898302fc0fe81b106ee022c0c5801513b5080600881b1017e04640fe837d040209dc463888b074e153c41984c111c20e3446d4201817e04648079203155a26ec4ea89d3071a27720fec1bd0dce2582008c1b1017e1b1c08c855107361634008856b0c3205e430b920d112e13840fe88910a9e44d4610883d040222a43df8765246a091476a8d89114907f61b8825115da022c36b923505aa1ae44c7857703fa17e44cc4619a34641fa2b5c58d06e20e6c0d8856b241a1cc447d8533099e18642814731a41a2bb43d0456b8b1a0dc41cd81b1037a1b1c288873111f621bc43c88690a66133c22c817b0a9e44d4610855b028a1ef408087e706be33d443e87170ad51cc62c687308023381c05f858d06e20e6c0d8851102321ce490687b711f614cc26785030a9e13040088a510ab5140e2888503110e224c3fdc45922ba33d23dbc0bf241a046417c87a193ea403c4554739837a21ec05f858d02321cc635282f9093306c40de851114d624744908533099e11648ae873888ff022c1be8805031620e427b8111213e1ee205fc1c7017d0ce686d8ce9023902fe0e28339017e237a1c8c39f03ed02fe19c80bf038a24220fbc73124c102fe19c8391038a046413b84cf036202fc0fb84991fd907de362811904ee199493081f707321cc20fbc3730a6a144444784590ab61eec3f98409045622244428395045e07dc57d80bc817f02fc0e287a1023209dc3db847f0fed1ede70387b68f43046413b8373038a423c1cc8618817f046413b908f038a133c29a85110aa202fc3fd8617116a156c67f87a0916b0e6429a845911ee15342358c61033e02ec090875b16561024250c6b309411e863dd87f30812381c3d047fb838a046413b908f017e0e6426783730a6a1444008855b1ffe1fea008c459002224123fdc7bb0fe61fec461822b12091fee3de87e70f761fcc3fd88bf19ea22d23fdc22b002323341c6801111ed1e86595822b116d02fe1cc811904ee1b5c18d87a1017e381c3db87f90f12235446088a503d62f823dbc40911a91e8608c827707320dcc30cc907119e0e3400888f889d729340ea8049028111fe3f39063120d0e468428339823218644a587a107222d345ad84cf0ff63ffc568833905022a5219cd275169a0cec1a0851108b2156c3de87ab0116403c19c818b168a13ac083847e86731f9c901900f16c22d143db846b06711fee3d089df07230be41c847a19296186428881190a6a26e457889c5158a11643d084cf0ab61eec3f9822b08122af23d0c8e708b214d4288855104561fec3d082810ab62a348078c14958b2cac5a484090d6609c409487f915ea1cec30b8bed1681271629a8511158a116457c84cf0362156c4e28c1b0f752be60d889d495e3)) (q (ReplayFast.packedGroup 6 0xc8c46847ab850e0a0c46e47a7802225ea3d2c43f09511b5629287a4852b023c36a40d7852a035c5ab47a180221aa44088f6e8f1f00447e8451180221442192c01106491e260088b6c8ab300442ac478781d637ea320c64108691e16008884885430a843c2870f0e0a2e923c2cb570e022d7a150cba3174e1c245ae429585420a54559477f8d52353239cc01114d91cc60088b268e3700445574717802227ea388c0111611116600884588e1b182c3048a8a8e170044571470780222e42381c01111fd16d600888fc8b0700445d0455780222e7a289c01116a1071e8ac85b50336017a0e2c08f1fd506f620e90d68177155c05d41b181fe0472008c5130022071c0de81b1038a25744ed858311bd0f5639783d48a271c0c17c851300211c0e0e2908f002206f42b8887a83b7076c4bb455b8ab62422194c03d02810b261b181d906520b22377ce8904223a42376c6d1107519be3378b5e8da304240868954817707d41a0818d011a02ea35cc03d01ed14de17c88ea8573410415c44cf8102133a20fc6b3083d043e1b2810e88a714dc22946a38a2e200a337c4971531165e38690348707225c1c1425184a226ba15ac39f0569134e2698be684630dcc84d419b8162066a014c02915710206040823089db0d9c276454b8a96232a261c5970985093612689e28c47426c1a286228c63211c318465181ee0b0407c4631821e27c2311c0b71f5906d630781b48c43087410d8dc288531e3c3d5842884030594100407987420c6203ac07900e90c76156831d196d18667ff88c083b7076c4c2441f91ae10220edc6b3129d02a624181da8107089c1128dc280db08d4054841f010601b2309cbf501ed16d605b85b48b1b19443e04589887203d22c3c3f71ef905665e48c2e829f05640a74585807e016a2a8c7650315144e0de81b10a26423a2a2c0b101560062227c6c70a96113a289c783123d0e2e032801885b302ac224419b8a8a493a0b2c165051609f44d4416593b20a044d04029957600a40b2851300221e0c0d881bd121d05960148165002215442c389d682cb00a44c3411393f22c02014c02905f2161205dc2b7105e044c1c5819a805300a405d82d88053071c05d80290dfe2e7457b40298176059401445858176071c57b41658176071c2b88af682b324d40b281591c6d15c62a684bb18c115ae0f08a2c85b306f40e2886e829f35fc6da814f1ad902ee05d8aad05b102ee0e381bd05b20be405d858712b90b660e381bd209a0e64008886705b1156e35988d4829305241e1800087172ff4078433f855a0e2c19f87868ab31c9c47e410f8d3a1a5c08785848aaf20bc4264553873e202a299cdad02be395a1fccdc316ce0fe46db4511934e14444df44e980b2006213cc5a104f218c224dc0d10f661bba23fc1230b350bb62e4858a81730bb417c80b924063f521c1cb6512190bb65a880b9240613a2101c08f07ad034629b82ec8173034405c85330e42215c10142c78c9225b20bbc0a924f1034655780d10a6602e40bb82038fa63f520bbc7210fa61c6c7fc853123f20bbc24d83bd0706041c34a831b17422c241b182ad058e1dfc57186c3045a080c0bb89fa81a3034459340b996a213a455780d124c2154c23f80b9016624942b7447f851e11fa2a9c55316a111fe565827b1481034629980d116a211fc274428f851e09f45124529873e20e40cd852901e911fe299847f0aa706bc4fd45338a662e6a2a7c3ed240114d629a816b02aa35ea29acdaf02a63a9a299caaf052629b2294c1310fb514460ec89948a07152c05b8ca0864b0c9458444fd86be099c18c44e9837625ea26bd1790631133e0588018864b0c945364231846248ca258c30f0e3a12c42b444cb8e464922260c5230e46159a103c3df21921d3a03fc5250a860cec2cd80b51ff60d04103818f00fe03ec35f8bfd2355128660e924289330db429b881e88b7152452544598c4629dc6ff43c9902a11321dcc7251c290e4628f849485ef48943414299879240bc342423786f21e9408887dd032108ae0db82f683ef0abc1734119816a03d206cc0c108a100461158011107d00a611580d9005202ec00888330f4d00a6008822b0052071c0e288d88053046411580d904ee02ec00880290a9e154c0fb422b80522ab405d41fd8252049c4e441f797120a6458041d783ae2514086896483af04240858afc817707f40eb8011023214d405d81f7045608dc0e381bd16662c444a984cf04e2114c9308aef08d6045c5984237802207dc05d81c7037a06c44a9839113a108ae3858b3683ef02ec008802904560e640fb41c98a521a8c49640bb8a6a075c008811908b2071c0de81b1038a02ec59989d112a623647fd8b11081209c409486b30ff22bbc39d861717da2cc205dc1c50022075c22c85350232072405d822b07720be4469840904e204a435987f911921cec30b8bed11d902ee0e482f91ffe0e642a68c61033e02ec244422b85f221ca0e4c1b10022075c22c8535023208dc3d389e703922724204827102521acc3fc89bd0e76185c5f689e4839327b44f485511176268c0e487e50fe608ac4d9872705dd11663838b4e88a7102409484a083af07f40eb80d900221c2c38181b108b2114c01442f58f0a0bd222cc6ff15922e744f6445388b2307a0ebc0111716075c06c8011038e06c4229845b10b2) (ReplayFast.packedGroup 6 0x4e23fdc19502731c0c17c8513037604e43d347a181721c0a324c1b911990e8e3d089210ff61e8417c8513036e03bc1d18649177220921d1c7a105f2144c0db80ef074619260dd880487471e8405a80f50f421fec17c8513036e02d441283a30c9249e404c47fb8f420be428981b7037609f449c47a18e061dbc0cac195037217c23b7d0c30e05097e796825f1ed9126617f872b0f41046681c83a7153503be17c8fff0ede248417c82bf1ffe046455680ef1056202c44487fb1136126442b40ef81de248604086bf0b3503be31384f10116212c7fd80b501dd1c3e00a884a8233023c08c42bf8172155a111c53b057d085e3878b888413085c79982091df5085e11182171db51806300843a923b24541fa8dce923700148978dd91b3124561fc858707fe0fcc6dd4587880610042c343f987f22d9c20283fb1ee5243e51a81af14bd13ee27984fa83ef0ddc0fb490d891a40fa482c4130be922ee245917c895b12b42038c34903f14ec40f432b865622ea267c8bb031706bc0dd891e81e30ddc045818b0222133c0784321864229123dec7bd037606944ec4487890e19ba480c32b06462c523ddc7bb202923260fe812513cd2166020840f22d50c861958321147d121e0dd81da81e303c41bb80810c4e062c3b28041090d20fe42c81bb107d22ee4ed81a512b922ce2d386e490f302b48ef430ba45a0f2c7e6830a90c313d48a6485f89ea478a361c1a712fd125e0d78b56870b06941c28803172e25fc292874f23310e160d68903035e06945c28385092e200a276c32d0285125e5ab871d0dfe20f44bf8fa3242e14e424b8195174a2acc1c984a124862cac3f28f1910bd0e160d2897f2492200a116c22d035e280219fcb0b021a25c2116c9031ff6240c401822d165625fc094832112062ab47a583a9242e125c35d8ae917262e9455986170d861acc585833119be0cfa116c8031ff621842668b2b070a150c7a58ba512fe2ba41d38525242e20cc6108ab3174608dc116851709da2c2a430c4cd08d625fc4018ffb16562fa4229485b86f235bc36a9039058244d241ec80316ae1e5e3918ba28edf1dbc43c828b11b105c639381710f2e0eea41ac7271c1d20ae1458825837620923b7c281052e202a337ca990cde2d3218ec789063a0a2c3b7477d8376258a3b7c2f9165d1d6e2b4882b0ac51c263368fa68d3f383c823431d85f23d2c34f831d158e06ec14b883512790c763ad8aad0efa1dbc3848f4b1ff6166c0908adf158606ec18e89410c2e2aea41cc5430d5d20d690b8a808efb1a7c7a58a7d15b91a7e3ad869f1e9606ec4a0469f8efa2ab441a865724921a7c39448359e962b7a3becaad0eb61dbc38484cd08d6114c7a58ffb15851dbe7a58aea8eb73d2c56747378e020e32327c71b03b21c422f8c7170ae301ac3d3454d8aee324225cca01140e18244f5431f9266182c4b542d78e6e268c30589ec855b291c4f441dd926e1dbc4b341c1824e04a44e541918e4a3ed2096c00925260d641a3800b0c0e04b20a2c31f055a1a5c0ee413785f21c0a035c98b00d500a646988c9075600a2035c2f900d637ac41e813706e615c42a681c10be2062a09bc3991c320dcc1cc806b026e021417c82771ffe12e480f82c10086051451b877d120222ec12284cd10c2016c41c84e11b1104de0c8864f09e23082035c3991c3204c409b9029026204dc45984b910b60b5c0359235146e44543ad45338a6605ac0b08d688eb713841c1864b065a20443548dd302be39da035c13705ae0dcc160819109ee436c03587648c9f062c0c8901d0c9d17c61cc8c610be2067a0a2c0850732116c8fc883509e21d6c610814502620dcc85c838309c2032476a8d9a92030e641b98179120231840cf81010be20d7c27b91f892030e641b984f109fe2bec8fc47b9873e1d6c70c406b80d61ee247fc51311b6070c0d787031ff61c5a434c12710d11cbe05c872e91fb16742d1868491bb1a3439788dd0f4123de40581eb11851eb63d68b3b0cc619cc7d8482f90060a1c38548139026182441748f59dc2083c6c548ed868630120d4c88b100206a44664011802225ba473c0111fa90a3e008828e8173004405c481180222042472c0111bfd2386008892291bb004466648db80222a8a1c7c011071d00ce008803291b3004454248d7802226d2469c01115c911860088460919b00444be48cb80222e02233c01108cd23260088abe918f004458d48c380222c4a45fc011165122ee00888f4916b004459f48ab80222b62454c01116d122860088974913700445a3489780222e52449c0111235223e00889be911700445a9488980222cd2443c01115fd22160088b0291070044583487f80222bca43ec011134d21e60088a8e90e70044531486f802228c2436c011142921a6008899490cf004451e48598022290242bc01112b1213600889469093004452e483f802224aa41dc01114ad20e600888a0906f0044480482f80222b5a412c011127d204e0088ae0901700445654805802225e2401c0111735200600889fc8ff700445aa47df80222b9a3e9c01116e11f1e00888e484b3003c12c88048f83087410d8bce8f7f1eec20d47bd92b606bc48e47bb89be44c23dbc1af11211ece3948fa30e4d17662a085690bb2159a37ec4410df91ec641291348d9716642ba46c98d921b2c2c547af9136))) (q (q (ReplayFast.packedGroup 6 0x47c32541d18166043c05b853f22b2434418b910481b702cc6b9806f1f46041c1cb86d7063609443c188532496381c06d823f1745036e12883970166492c3c181911e96043c35881f906ae090c06d8278832302cc1cb924b1e96043c3588e07032207440f18b0b1292270c3c18251228e044c13ac0db0485078e0c880b31c0e214c4a441d183220e5c70386ff1ff225220c8c0b31e96381c13a4093821e0c140598e07072e206c392819103c229f404985690b92163435b84190af61d42059c1e311ce078c0e8810f072e02cc65f856f1c1a1dea0f1c1d1021e0e5c36b8305058d07460e88e07017215620e9c597100507460e883971ff21a6c47341d1821e1bc40e8830512d9074608786f10c4505460e9820f03a1043e08780b902a2155a087c3972496043c0f182b51746214c4c142b59e960e5c925810f04e7069450341e3821e0e5c9258f4b140e078c0fcca7904a20a4c55a41e3834a260a0cbc72520a506461cb8190821f043c88780b701ee017c05786b9056906460c887250d020d142b486830b3209cc26f81f90be505c629180b882a305440cb831102e2060417780b381660c3c2ed8529046a177a0b8c6cd073a0bbc059817123ed024e0ac81e30bce081404943118d36065c177c18111cd043e0cb8151021e0bbc0c0839d07760d14473830f873a02cc8fb83030ef50bbe0878e070d9a065c0c0811f1e96481c17782750212069435488471d1e3912177cf4b032e381c36682c9834a28d2162ca610d2e28ca087c151032e0b1437f8e070766060408f831b0d9a1aa41ce87110e0e0e3408787d1112d0b160a8819705573d2c1d986ff1c0e0c6c1ce82ab034a27c2155cf4b0d9a1aa40c0811f021e09d60d289c2821f042c34b810f1956316462b81a5055641144234219834a28020cbc19704321c9437f830f1e961b340a8831b1c0e0e740bb82511ae61e0c3d9806f020e08fc1ab8243016e43048ac82750c6a2d8c3fb87e7022609e667a8a5905262a9a13ac7cb0895090e53d8293156d08fe10f8b0b170a29cc559860f24860cfc3f587ed0f021dd4162833d0485087e1b3836b1511071e67a869d16f505de7a589851292247c4bf836702ee02dc0e390d1207a456442c873482ef25a430485190f3218d40bb80b7219e177a10cc2ef240e24e410c892f052625fa10cc39d1fce0eea0cbc19705de1e9a0cbc6cd032e195c6458726832f200c37f86cd1c0e0864090856f056a065c13a825103c2087c40886a90e3608fc4478127111a220a11fc1210ade08fc434888d10e508fe0ec8e1702a6052c6c782c91c221e0411f86d284eb04842b78274832f04842b7819704eb224c0938278832f048415a856f1c0e09440f0821f111a1aa4408838309c2065c2888f16843305443668e070ae2086404e87a7111a09d415a821f10221aa41c184e11d8909d61288e0703c20c0c13a867b01ee00f48e1821f10221aa41c184e10bf239dc437810d109109e644688a0843305441d9918f1c0e086415a87a70d9a09443c181e1043e160c4088278856b05447039255015e0ad213cc6cd06221c6c13c888703b220ea188ce051d2a02bc22886a884f31b3430786390fca1d740cc85111d26381474a80af08a209e210cc303058d054631183bd02a20e8c1ce86d71c0e426c1a1834706920dc4188831304de086403683610e72078429480f708be001c288835d03b20694426436181ea1f6c0818226867f2c2c0ec8ab2844f148420e84908433381c1ce909b06860c44137837103c20dd41b086ff0c6a0cfc1ed87250e3a089c24c8a490432444c208841903e5126684d837506e20e741ed87251e961b5c211c423055a06940ee44239e1a2ad43068b88844f089c1f5c3eb0846286c52d44238c16182450943eb970a285c3078a74844f3d2c1ce86d7044e266429f80f701ea177c03484490f96410c287879914f1089e7a5899b034a24c210cc3eb0432089c78e43dba1360dc4703839d06860c4413781e10dae03dc1ed873887d73d8c10e8ef287b70f6c327800687b70f6c47343a3873a486a0a8c26702a10cfe33c862e856b0e7426b42a78b7246da12fc1c311d107b637686d11285068e35481a3149e3d620d1c6a902723d620a7c109021a25ca0a4cb0b02120cfa09cc1c314bd04668648a7081b31aa408f8063149e3962062c8df037621ea02ec87f111622d41d588c280971fec0bd804b00ba2edc3478423018a03640d1926f141a112a06cc7fb009601741c080d8818b239409c405d8ff6012c295846d00d604e406483a3018a0524211811907d610fc21e86ad07b6097c0f6833105fe1cac02e814e82331fec035804b08da14ac09c80c50292108c284817b0746046415383db01821ab415a42a78e560bfc47f83311eba3d443c4805307ea36d44078f6884bf1fec035804b08da14ac062814908461afa0a4c54902f614342bf82ff000103162a483df018a2b0435f404b8ff601ac47f81390746012c0a486f90f0a20443548331054e191c37f84992062271c12f80288933139c2698f5e8293012c41987fa809705243fd804b0ff601ac47f83a3066e12620a4c7fb00d60e8c0bd852f0292202c42286c70d8a1af417f88110efd052620e846d176e052422782fe90171fec03583a309ce134c08c819305fe1cac408923c805300a44554805821622123fdc7fb2066) (ReplayFast.packedGroup 6 0x2e142508b9685af0bac35d82d70d662aa41498a6685af18bc00182e105260faa068c1ad1f462fa420482710ff21cec06882d680a7014c09743db8a2a10a216bc8cf022e23e2156c2d705590f1e86385e0874719fc3d68802864f1e941f7429f91be0c9c467429b85360a7a1bfc17902f609ae489826a86eb28a45c788a4853f0a7c1428acc86d705840aa8e30807b00f45fe90b702810d96021909e86c3003c02f435d9eca198c7aa4357882e17d21a2c0b90e460ef21a1c83101710cfe22a812e867b19cc32f8f56865710642fa432196160c9c5ab431d86560b2a18bcdc702be39ba189c44301ed0c464bf81bb16ad0c3e8ec80b885df3fec23f91aa840702e429f820306fe09f417786250d5e0f42177c37f0172080c13e853f0dca1abc8be427da27a22cc1e6417182e2148c13e42e19e1a2a4c3918ab484cb491413242198b4641920e9c6570dfe2394381821903a61bfc1cd88e50e063fe407788e683a7195c37f88e50e0602e40e9855685bf39640af8db0859f13345a142cd8ab623ea164c6a907c2071c72c42c7920e242438288de858b1b3401242b592020c82151ce8f2309015602a812e83fb106c0fe812e84fb1b3438180250cae09f40ca8459206509f685d870284cb3fcc08f425f883a14fc3298c8b0fc6113406183e6827f494405c412f827e04bc597413f84be23ac035813e84bf14dc474413f8372258a097c77d0f12097c4758f4b15a6485c13e8a9c819f22040d7889c8143049c0928a3a80230044402884c80db27540d28956809701b40508c8919f6012a04ac6731f6d012e13283030092402c03680a11912033c0fe8bd1096a0ad40259007027e04bc00982a3058a0f341e585a7092a14ac8ac8703012a3bda162c4370ffe3bdc38142a38546342468c8401179d0ad60368c89019e07f405084b50606012415a9007025e0af4113882d0dd10af61e688f30795033e181804904ca033c80542b5809209941818fff2015099605085d30ba21734410406d81420c0c02482df1a8601b421584f109fe140429e854918223c248049007222e0ccc19a80b9002615dc1cb836f23f22eb41af81e504ca22542c083c30bbd01b61818049020604fc050846d1a8615dc16f86bf0b0a01b41e8427f80260de43a990f50aa109ae9428890814302841818f0104d507a603585128143322418181e902420c6c15a82bd083609fc16280a11152231c3e9841f0dfe1ff447280b90f8d0286162827f06060b1c16485550142432a164c5430cae1d6a163cc89057a106c15a88ea858b09fc64482bd08360ad43c488eb063a3f4c2ff82e084ff0c0c64482bd08360ad40f481210f1215a418d827e857b3224181804917fa2fc416f8143194632143fa8c0f1e9603bc05c88030cfe162462f42b599120fc488b81fc84ff1bfc5b9878916d62c7438c841f16ed090e1b88cb32412166412142579026234a05fc36f017d087e38f858e832306b451a811300d606440dc8972832301ac34b81398372260a089c1130dfe204492489490322204408981a5146a17b49528a5f05f20af2089c191102204e44e78949059204e40c88b0d160a145c4088809077201ac5808a89043e044c4a487ef021601ec3cf41398272204448782b500fe252209cc8cf032220440d68a3502720ee47ff8a8904fe2aea0c8c2c70322233c16281ad1469064616382c5146a2c2c5868811059a451c90b8783161e087c580881f1576064412b42cd858e0b1451a81a512910b1e40882c70a4a297c1668a890c4e070c46742cd94be0a5c58542c7856a2522162c06b05f2252415ec1b9119d0ad60dd8a5e85572c2c5d18697172509e689a8043207109d679082291b2109ce3d08556804b155c3d08025218509460188fc9054d08d6068878b17c1009611a8803004a1c84400806b05f2192441b40258aae08d440180b90e0600941ba8fb51c2621f413f88d6804b02e43328e15004908d615f81ad0e05086605c868c82ef08bc0bb41c5838a1bfc03b8397043208bc776823507e200041998bad13fe184a121c7cf14c908d610c8eed242e08bc1b8839724960af428f84df0d5e13ec27f850106be0f1c16682cf0929086610c839702ee0d141da80770fe1086690584df14fa456410c804108d245ac4b6421982ee08d405b903d0bbd07f61fc89150b0e24746dc41f9974a442c59541d18006196c38441c7858a29e20e2c39700ee1a7a0bbc077072e02dc309410f919207f458f4077872e043c03b86ff077a0eec18281c481b728d40d280b3a202260a049c1531ad101de059885501660e5c9258f4b012609cc0c8809306ca14740bb80db00ed065e2bd8c5a81b70e5c0878197038e0ed4182923b01b608bc11a80b703a2177a0e3c0b3068a0e8c29f91590d5e017a0e2c3452475065e0bb810f03221ac40cb8eed03a209d40e34197812602cc0878397060a48ec1a282ab077505de0c8809306ca043c0598f4b0d6205dc0fc831b0556481c0d2863082ef02cc0498f4b0432065c059409381b60644059839724963d2c08786b11306247c4c284350fee1f9c34e897302ee25fc8698093125d05de05980db072e492c4c18e070cae05da03bc1c5021201da0e2c3970166492c7a58a070cae1e4c61489ab0c0e071425c40778fde01dc0ba806f0ed508fe10c897e83f30ef48698797174a28043208b9283c7)) (q (ReplayFast.packedGroup 6 0x49470388d4813b1c0c2658087139e240c6b9806f03320274483870104462d8c17188c10c6a433c45840878e06451c48440298052021c0d788de810f005c4484029a162005e014801700bb01743ac85430a5e01ac0bc80b91ade21740c7808705e606ac1a580bb0c2e09fc8558335054610dc2188e8f09ba11e482091228177005c05c8d6f010e06ac297818f0a8605e4855843701fe0eda05cc017097643da02ec1f5017606341a0863305e5005e014805d0daa06dc02e83791ade01ac00b80b8836f06dc17740b9852243541c4405d80ba02e20d5c52506a20d24179818e833b14cc6d682c102a63a920a3c21b07d502e600b806b1ffe0a42042c7431ecd01760148525035621746b7818f2356384423291de805307a400b8fff0401005e042806b0ede01ac807884b0172189c083850f04560c947fd82bf002e21bc43388490d461c3c0a3401784563ffc04580b91096403c03582bf0e1e25440fd832f064a041c014805d033a22d443f88f70d2e0d9c0a28f2d0c0e005a0cec70505061f7a02ec8c30e0a22fa014c05d050600a206ac1c3148902161be806b10ba485c06a88a506fa217403580d50e7a0214292818f05e60e9c2b6921703d606744688283116d07ae46288e2833b485c1be885d00d6035439e80850a4a063c17983a70ada06741d7828523520b1a0ced21706fa217403580d50f5e15b40ce82770252107c0f582711171067690b837d10ba01ac06a873d0a860674042856d0d7e477c7b5835b050623021adc0d50f5e22e428c835a84e309c463888990c2e22f228cc52502a60154107874f083e09da0cece111e12067216dc2db03f914560dc81c312a5144629091d089e3007c10d8056892f10142048b8486e7054c74f42898aaa40e487b86e50e5109a614488df04d2230218bc65b062d0d8e75d81531b890b5e4f581a512d10a4e24b8a00846301b426882cb099a17e209fc515173201fc1b18231027e0b5c17c83730a4a189c1498aa1150e26945558a8306ce207a1b1d0c10c2e1444273429380fe08c416b8373027e0be4149899314aa28bc5348a2306c6207a118d0c1038a08c403b84e30c8a139c199407f80fe2d2a1b9c07f0f062d2a16bcb970a2a149403f8b4b17321c941a78373077627d41ca82d7164901fe03f84f08a2b2ab48a384f11695144632284e280db01b40d781bb1231142683b83368a0335442138d6889ff359c1fa8d6089fb290c0d7899689e7054c76444f1835e27d2273c525046d135e6e883f71efd076657b8a9303c229141f1833703b23bca230c9390c1e254a0f6c1ed023e297c72c431f88c2299a0eec1dd1272183418f41b596ba1c340da8a908127024c0af814b1af1024e0498e32836b182c0da8b8489ab101c84c82bd07dd134e7c68f7522ae3aea14bc297167113464f881a5035e255225bc16102c6052c75044b589e213cc85a84bc894340cc24ccffb0e0511fe4eb8ffb08fd1246051827688ff42a438140118d52004408f8e7688ef148407b80f900861f6c29f841d05e305f468d415185e2054204ac66d0129119e8ee906501f1106e0008aa485930d048ba40eb8b6e198c20d40df823e0b2206ac2b5066a037c07584671be6384406a40bd817a089c3f184770c99119e07280eb1b4d035606a8e1a85130a24567828d16ad118651f86b314f5116633781bf03b5115e39a81a10dd1106e20d83d8887314f4293441ba0e6106a1b4c36900ad0dd6839842886d31ccc39f421f80d642ea0f8c90711e221ec47c8369116107be4fa81a512ed074e26e821e825706bc38b40e39f16038c3388f9481c73dc47c585b31a0607f432b812b1e6a173401f86691f1a168c958868703a607bc071800483df168c2c985e50f8a404c3ec8e8d1bf210e48a8857508f61b3436d86991f21074e10e8693000904ae7c582111ee23e2c2d9803903e23dc401c8f8b0b6604ac22b8004825716ac0958f9503a614fc863856082573dc47c58d030cae19a47c681ef08b23bbc747812b06ea0ec437982030e5111667c980391f1616cc7a984592139115e2c984570f86179222ed14307b107c612d81f108b31dc43cd83d888af415c2df83d885db1a2c17644558d2a33b40e34451825e069e2288902825f0934361824d025e069c497424d849a2662228c12f1149113641190428367242c43581b3124d10d60d3884285b3297c51a81b3149d0a6e29f82d8850b10d414d889d050a22e214dc29b051a287a21aca430536240a1f8cf17040a3d0a02bc3f100ad10ae1f885e288530fc4230441b87e2119a1ecc3f107b104be2ee812e8813115c097440588ba04ba200c401025d100e268812e87fb0ff409743fb87f604ba1fbc3f7025d0fd61fa812e87e70fcc09743ff880a04ba1fcc403025d0d761ff812e867b0cf41ae437786ee264213fc00f04fd0a9e035845884b30df412c4285850a1eaa013c6c9004d00c601882a687cf19dc36543e5a43202e21cec4b70d210dee0b8837a85c30e7427e429d8d921e5214bcb8b0e0a2e22147c14b02c23a7a100c28f11b20a0c436416582ca08044d8428b853a0a5c1458a0a858b135409742a583a6200a12ec72d0e56195c162423d847a165412e82a50ef21ddc3e68fc907c90b5e16b80d104ed0b5e5f492490f06149431387230e4a0b8439287230f061494313914707520b5a170cba31566) (ReplayFast.packedGroup 6 0x421a7c34f00210e5e86980108727498c008438f89f200421c4d14b00210e0e8d4801086fb35bc00843799ae600421bacf2500210db68cb801086b748ac00843578b5e00421a9d22f00210d467e380108697485c008432f8ee60042192d0a1002107ce0f9801086473f4c00842ff94fa004217bd0c700210bd6855801085d31f5c00842e58d5e0042171c53d00210b1e2ae8010858b136400842bf89be004215bc4dd00210a9e29f8010854b147c00842a38e3e0042143c71900210a162a0801084ff1c54008427b8a860042139c725002109c6391801084c31c74008425d8ad2004212cc5670021095e2b1801084871584008422f8abe0042115c5250021088e2908010843f0fb4101847c841f0cdc2b5420187c60cdc19e4095812a2efc7ce41fb8022173429092b10c02162a0fac4011f5107c6868801083bb004420e817303b9032e008810901964342054c0a92459041600c845b0d7e04120eec01114fa14843a7922d087506de0e38f5881970044290853f036e40f407680cb115a119a0dbc0110a7e010426286d91159009e008853f0a4206dc8b2903d0b960e1c02083ef0db2009c0b991dc836f004429f8f0b21a2042407680cb115a21da0d8c3f507fa372a01ec011058203ec01e8a7d0e9e149481f41a983ba06e42e240b38166044a0a7c6c50d522f6c5d8814f0225060e0dc897e826f143424281b08213004400086ff171903be8218010817329c4008408ba492004203cd0c10021005624b810911e1004600880ef03e200540d44011817204dc1d081f1030606dc38187a1011607d403b86d7246a1c2c26d8259201e45c41a980110d6a151c83d90db00f100460db87a103e2204400a8803002243bc27083831d8a0a1c434887283eb04dc0f88015054a06dc3d087030e5e0f540fa86a9102213841c18fae83eb06dc381900f030504de0f88183002a06dc38187a103ea0cc446e900f026d07d60c1839b1fc20ccc0f8c1f1002a20bc39c41f181de060c0db8703246e07c20f5c14b1cd9060e0c181eb036e00543d0872701de21c42da41f1872e1e8400a8834830707ac0db8703030600543d086530a0618bc1d141eb8e36005440182810e15060e00a81830b8e16742f741a9835216d20efc36f05cd060e00a8357030506a600a81b70f421c9a0c1c739002a200c0db870303ea06a40c180f91146023c33681f11b3e08140cc41a9802a200c14381eb0352367c1028d8d0b3e41746ed86631b8906a60f58015100600440db87a10e0623840fd881903be232c30481a883bf08bc00a83710486299412981df20b907ee00a81b70f42095a0fac0151006089410d820f03ea07ec32d866d000a00542cf905d1e7507ee0f58f2b1dc648440af8e4a83eb083c10d8015100606dc381818301f2228c047866d1dc607c600a81b70f4232520f5c015036e1e840f4c47d2401060e07c808f1dfd03c601f907a804b48545164015804a1bfc0db870301de03c400a80b906de180a00ac7390e3600540db870304f6060a0cccd8d041e3b8a078c01501de009437f9046804b03bc37d8025030202e2012c0ef0f4e06dc3818783119603c432b80250f4e066492181b70e061c1c807871a81e3005432b802501de1e9c0cc8731036e1c0c3c183ab0e22232c92180f10e35066600a87310b06005407787e50fe61d740db87030be22d8c092819904c2060e3d1870a817300444734015836e03bc38180770e16005439c827b0e35005605c80151c0e03ba00ac583036e1c0c077839519aa1bfc00880770e160e3c38b8015036e1c0c29d81a50f4e189c045900f09ea03e412c805f0e0e1c441c6869d112e1f942968c0c826f00444eb412b840a1bba077c513002204aa00ac1b704e5004609b8017107e005c3d381bb00220cd446d80170f4e06dc38180ef10063ffc47b81eb002a097417b81e8802b3ffc4e390391b2a03b400a8df10306391a0f5c011036e1c0c7ff88f711b60cd478f8aad03d306dc3d0825d05fe3cba09bc137036f06e43d3821f218506ae0aa8da683370c8c4e6419582da18520c7c531031e0324538878e831f01ac39190ba82eb0dd41ec41738a4229c437f841d0a7e066c3a7841b0fb504863d8903882130cfc24b890280f705f400c407580f6063c481836d034a1c0c39288f10a36060444888d507320ee47078075119e04240f881751e4a1d5417a88fa80f701ec0d2889080f71c0c0c789030e4a18f41b688f10a3606042a19227077249dc1de8121116223ec18d807b119e22940f881090afa05d4201805502e61d5a0c7c19511e2146c1b687010c121e640c78287114906560d28637031f1864448411180721172008c0110e0606540c7401185f2004415b84a08023004440180ef0e060a9c23f8011100603bc0ca8702802306dc0d581110d9a49dc00841b79c0e063a0d5c06b031f3fec3b74117a45a2ecc1e54111893203243b7839f0782155a083c71f07ca187c068c4130d0902e605c812b0df6144a008c81109c20e0c00840bb8fc21bba05ccaad0df61dba04ec4cd11f1021e26f848d09160b92037c7031f46045c47c8703010e23c4265806f0e06273c4818fa3022201ac292874f04ee2244483812701a214e41c9870111aa13ac35882e90dd501be38189cf120635cc0378fa3020e01ac162833f07b61fdc3af88910e06273c481833f013a)))) (q (q (q (ReplayFast.packedGroup 6 0x80c1c78171056e047c132808d05ba0a8c0ec8251235602dc0b2419d87c6066607c819d01ed03ae1c782bf0d520adc07c80f703ea0be40cc82ab146a094429980eb041608a40e3425181ee01c411782c7023e436c09f8363024e31d409b866308823b420ccc15f02a639fc86d8ed281d7103415f81f501ee0e3c3548261019206640a68fa11f0e3ee401680ea841713cc160815f1cf1066607b82bf071e079c0e3833300ee2f540cc41f5871e1aa46ee82ab04c203dc6e286730cc637540a68dda8343110409b414d816e4002018cb9717262e8c5d2846b071a114c5858e0716550086010814d07ee0fec7c68031227e057c7364021829a00c40108f750802135c89f815f1cc505360a680211b7a37141f984d717a600c40388479214505368c68031804200c46de8dc507ea3752018c03107f20fdc7c140319f2e0ff47ba402180e2094413180310042088c153841d029a0e8c0fa90a3231606841e4414d883a0a9c11188ad09520daa010c251004200c6695859d0fa90086153826304a2008403883cb231a0a947cb850d0802120c7d44021a02a098c128843f087a053423483cb231a3e5c10584011f52122c84c8f1d1c463ec47a28fb31cf200c47e58020829b098c12883e906ba455c1629099205e39e40a68ec886bb46340fac1f51f2d098e1288dd50b3a0f342ce8bd300e2107411383cf090610e440a845684a3098c1288dd106ba3712128c251095e0f4c84c809287a709442518bd300e2089a128cbd30bae01c424784691b3e2f4c038901521320f2c6c6820b1ad20a942458483054e110c6ee850d1ab6008421e876104a2376a131c3f900aa13542778469098e405484c83cb054a122c2418e6d029a0fe41ff83d300e2343479c80051f42134c22180210b9638843b08f9f1f92098a263c071098d13be1fc84af06c513561fc83ff1f19131e686848f86d611e6241822686d7089c1e7857b0aee23bc23c41eb891a024c1b58e3302ae39d415f81eb091e120473c448f87ea0104731436b86d60afc1b58093029607ac24784811d91123e1fa80411d610dae0b1814b1d85044e317811f03d6024c1b58e3302c605240898ec3083219cc764436b8296055c73a832b1cf21aa473f8673055507ae0f58eba836305540b7816b1c5e357420a816b02aa35741b58e2b036238b21b5c16f02aa38bc0b580411ab906c61fa848106d5045e0dc894e815313fc6b140278152123c0138f8107ea3e4a013c1170362009c1e541b1815212340d881170296131c1fa91c91d65131e88b8ebe8363399c1fa8e72812f0a940bc8a6f201a10dc04b4117815206c46df83f91ef502a67c280a91bae0fdc7cd40a99a6e34d42478fab022e44f491680a9047b0b1c201411780c213547cd8003091e3eac064866d09de39f4246909922fe10947908efd1e8e081411e8e2501da045c43a84c7230113be26a814b1d99135624791c91f55123e264831488e30ff41fa8d6280ff01fc4a6446d866e13bc19a446388da43ca1acc7290f220cda19fc471044d0c560778253854a088c1e540138026080c9228098825305e41a38359013e094c006407f8252049448c406d80fe01b215ed09901f203dc032820324c202620ecc48f056e1aa408f8b830d9a05c492286dd0302118c064813f045a20f2058c0b101ee112c020c041062a1352058c0b101560cfc84c918d227a1eb406482bd0a2a02640c083af09d604fc11681b503b1145602f80f8808f011c1f4844308e2138a19fc0b5231a44f43d6834b047d0ca628684ab0206075a193c1611ac5075e8c380ad0651048e8e1812302630e7c0988850808f011c193411382920cfc0eb40db81b6044a21ac51511e106f60b08e68836706cc0de84348a6f0d048254531900e1f846c8452f9f16387c2b98f348a5b0b8c5bc449d893a09da25ec78d102a03da22cc2a501dd1146856829e859b11641664435886a2632145c2e304ae13ec17b85f7097906fe135839708a106f60df906080f70b8c140807b037906660cc821b040a367a140c22302fe3f6a0b9c28b141e0a0450f401182e6004202ec05d0021048609080108a23144400844d589aa0042144c289002114ae7fa801080ff01fc008413f827e0042273c4e70021021e0438010820f041c008452990520042226c44d0021074e0e9801088af115c008443988720042293c827002102f605e801085370a6c008447788ee004222ac4550021097e12f801084fb09f4008439187220042292c61d00210af615e80108a4742240084227844e00420e2c1c50021046608c80108a4316c4008451f8f76004228ec5e90021146e43c8010878f0f1c008450b8a16004228cc86100210a5614a801089f713ec008451390be0042287c8390021140e3ad801089f3216c00844eb8daa0042270c5d90021137e3df801089bb1b3c00844db97960042258c4b10021081e10380108983130400844d9a28e00421dcc3b90021132e2ea8010898b202400844bb901a0042250c85d0021126643b8010892f1da40084485a4be004223fc56500211196372801088bb1f8c008445ba07a004220fd2390021106e3a780108807414c00843ef8afa00421edc9cf0021084e109801085e70bcc00843d58b5200421e0d231002102960528010877b2e3400843b7a42600421d7cfa3002102460488010874f47f400843a38dd2) (ReplayFast.packedGroup 6 0x60621883cf013e15ec282414da45a1442097c071030104a61538446812f02a423883f91cbd0126024800709320f2a024c087000e094c1e58fcd08620f3c2bd908d0212012404b843704f6050a04bc17b0285012600383cf22fe12ac0bd835502f20d1c420809f06160b9c0248333042a11540df8d30810f47240038075879e15ec84683cb01ee0424021809f044d014e00384e2802b21ec03a8906800f0afc20186ff0002120c029800700c20b1400a8273050e0b1c2468281012e021c13587b9066a0ad416686bb1b65014e15f8007010e100c00a8273000e0dfc0038483091a100c16382bf0dfe0004058812909060a9415f84030dfe0004163800700a623c424680b100c2005489e8021202a09cc245814d0a02109c0978d5504d605842218d53198a14220a6c053000e123420182bf00c2005489e8021202a09cc24580050302355c19b8335048207dc458412f800e014c4788483091a100c16382bf0dfe00040588061002a44f4010901504e6109c1fa8d5904d61bd42e3825518860a42029c0070906123420182c7057e1bfc00080b1002a09cc0298409086902c61528179201a29bc635850c80a70afc0038061002a100c89e8021202a0a8c139848d0916060419b83350c2e07dc0584015857e100c37f8001058e1234241848b000e018416282a50bea04bc80a8015227a001402981811b8637246b18bc5034e06b40dc81c30586052c286824d1aea005c144804308820bf432c895b03be2c2a029c5f500a6069c0a6412f800e0afc097819900a6069a0ccc12f0806120c24682bf0dfe00042fa822702be312a097c4030906001c15f86ff000217d4030812f179a089a097c403058e120c2468007057e1bfc0008281012e069c097817b044d04a624182a50a1a08ec8f840b1838606e4230895e810f0154023c0531149009e6d38da507ea36aa003c007047a009c8828007057e042401fc54502fa0cfa013c2bf02120a9492c854502fa011a003c23d058a0afc89e8007097a11a492c8445016a1eb433f80b109821e44101820f09f9001e00382bf080644f4084823d058a0a9423d848b0906123480a8005231a0f3436081290a1a01a4043803f04e60e2419b83e3032e3d64728811523d2009c3448023098500fe15f8403227a1b04245848d202a0424152823d09060f34094850d00d2021c003803f01ee112c8e481b5066e0f8c068c28f1ca100fe15f80d0800f0afc201913d021208f4152819d0916120c2469015079a04a428680690342021c01f800701a303b422082bd016100fe139803e810f185c4538098807f0cdc1f18198800f0afc201913d01ee47240f583610a36017c01f83cd0af60b140ce9015025206842bc844b2362001c2bb918d036a0714379846d010e278406884fc838b1ca432a82c904f906d62bc857704c2071432a41a189060afc08482a500820c4a0cec2bf0d81066680a918d03320fd4775821d1c9e2a5c7a741999caa057c0a58dab222e3a8a0c6c3a9037606bc2688a35197624420c3c22b04b1025633a8094828f19c47cb410783ba138a068c6570bea034207fc4e301d7105400940d1866e0f8c334866d1ea9024e149801706210216336866b1b99019e07580048027004c03382b7057e03e407b80ff010a047c0c386a1027e0d2c04681e101a219b40498005071e051a068c2bf023e005c0ec846505560fac156812704363a52042c0ff0026019c15b82bf020e02145398149044a086c068838f04060cdc0f08e3a81a31aa41558eef01a1041e07f80f700ce0adc083866d0125041e033866d071e03fc07b801300ce0c5c0838669029b057c73541078492079c0a688a30a4a0edc1f540ff8026019c15b82bf01fe041c0c683af01ee19b418b8d63033209241f081e71145063619b818c820f02140a481070d520aac6b540ff81ee03e40098067056e0afc08f81870d4205e4115813f0696023400b80ff03b2119415582ad024e35f207fc66d178e19ac32d8dcd01fe371a0ccc6690cda370a0c6c66d03030c9c6d34107871e0c4207fc2c7034102160648181027e0ebc930834b031a08b40da4013857e032432b801301ee101c20986850cfe0a8c139808481d7007c2d6876309e103460af8e44810b1aa47778249066e0f8c61d81c71e9e021477a4093866e0f8c03886a106e501c60af816b1ca1004e06880f701f20adc15f833700e2047c350811d027e004c35483e3002e35c46d88127146901c619b807107c630fa038c0f901ee0194021801900260cdc03840138546041c0094071857e1aa403891ab121d01c616f81611ad5019e15f8093023e08ac05c8093033a0afc4a8811f082a03e43ee80ff030e03dc1a5822b03ea01c416380eb0e521b1c286819906620e8457d8605016e019a0ccc2bf0126047c20a80f901ee01c416389510fba03fc115819d03ea03ac39486c70a1a110415b86a106c6066429a86630641067615f811f082a022c13983370339024e20a80f904a2082c0fa841500e203dc299809300ca0cc4782804300320c040818263045e1ca41638c510dfa1432131d269054237840af8e8284a3082c20a82b701d60be41d780f701260ef423b80650286262404c420b8416034613980d08417105419b853283eb105407b81f50126010c93080f900ca080c362807100320264081822683eb0afc20a80f901ee)) (q (ReplayFast.packedGroup 6 0x2941e540419d820f0412e80b3008235fc1fc918d1d9d010605980411d6a0fd42408ece816710542098ecf080e3ad476082bf1afe039c1e0851f07a23a642d187430cce3b5a023c49700d60b1402380b183261ca2023c2c505c609e489a84f9008e04cc08e409585c60adc1d34087a01a05e421b80b080cb3ffc134405f8bf6068a02bc40302f5014e310800480a3014c18a404d8cc619cc7654025866e009201dc72905420562008c301010e0cd2000c2a700221bdc1118001080e095a000c3c10dfe0004008804d083a0a9c111825702ce001c271917f039a12a2008c45b03e2017c1e08011015a03e422e867900ae00ec0268d951dee240c0288eef1d1e091c06e83d72121014648d87e10ce623d2008c3c108ba07c402b845b00be001c01d804d044610948e680510192004414a815102f611dc74782271632246c09a908302ea1f842dd827480af19ec482405188b607c402f804d02a2116c0f88007012a0f3c02b845d078200ec11381f10446473404a83c7210609dc22d80bd00ca017c02680511dde3a3c12283a509d603741d8826b09760cd2028c91b026a14c43f0913b093e014405d827309120cd204ac45b03e2017c003804d078a45fc48d8135024a0fd4082405f800e088c7088219239900ee22d817d02fe088c00c803b008603bc4208c3880af013411191cd1c22104c6ca405180a2240a026c057009a017c004c17d00121f6c09640918d920f14000405f84460a9c12b8057009a017c37b8ba9083a088c2038091095204fa048c7c1061a08a40e7405f8816017a015d1830056360c1148ef080af116c124845c8057086c10e8daa804f024430880b301b606e417c8a4e803f047c0e383e11ad639c47228e4d005605b40b5815301d2007c73b80df1c6a1d9c74285bd23661dc488c80570bea009a042c0b90456019404283710131021605c822b00ca026405c82a504ba0eec1a680ad2189016e02d8b85034e1bfc042825d065606bc04a83b70c5d021604286ff08060f2a042c05b170a069c37f808511e2097420181af056e0edc1a8862f06de03fa042c05b170a04c407286ff0cea02143308dc507ce371a098c05b170a039433a86711b85016e0d386ff00b604c452c814f11e205340d8414f8806053a0a6c14d04921a14028815b1ded06c602d81a7203e03dc4f581ad11e104c60da86ff0826097202dc1a700b606d437f8485081e1464291405b836a06c40d386ff00b6121420180ed056e10641bc814d0c6a2dec5c58b7d05ae126c13d8deb02622c8202dc03b00b506d637f81b506ea0a620dac6ff0366138c12e41b38dfe100a0d8c6fb034f0a5c0d381b1023246320d8c297034e1bfc5f541af97161c045c441a7970a085c59c41a38b420bb20cad083078104fe234845b04de117208dc28d128103861b885370769027609f827680f307c422c807901de08ac25b81571c523a7c08d8de701c213ec03c8459032a027413b82e3034612fa03cc315089a01e409f859b03dd01e60ca8fc3062a133420b81571d3e12dc714845903e23a8c33982ef00f227c4268811f072e0e120d1c3871f850686755816f1d8d067e2538140805300a4135418187960b14296417b89c60c52046c4631c7901d603a808d015b454415f908680eb0adc1628074811b001c05684e3011a169c1e2817b058203da0bdc14309d607dc006c099001a4082056c17b04f603dc0328043058202b45da84e70302040c21b80991176229a046c143055e0afc1e8808d207e11dc0c0c3490301067600380f909c6063426f808f03c9063620384e283030aa4173414f84e6051e342915101f104163f08d8a81b30cdc06c814701f203d408282a307060f947f4841905961a0c124856a820b04140a380d900da0f8c07c8337029e060410c80ea83031aa40c082cf14be3d7a0c0c6a9035e27c451a84cd1ebd051e06c814721620a7a0a3c0d904d608ac0cc80d904d60c947f4810504ee0cdc35482d912a2068c6fa90ef01c23aa4093889081b30cdc13d82e505d2051c06c837d064a0d045c182f281b3114435481ed038603620a3c27b05d20b943548105066e04647ff814701ea0f8c06f811f014e07b42a981bb0d76076c72d8283127a043449d4105866e0adc0e9841b05fe13ec11581e30d52047c0c69277102e06040e180d900b203d40538104831b106c11582ff023e074c354833707c606340f64199857e03ba08cc35b050e191c4578118830b033443289f48067071c1f08e7b1c0639c40198e648303205c0f6414f854e0b9209ac2090269053613986828293061480b842a828f03d4192837d014e0d04179413d88de1a2c1c8413b82760fdc1fc8cee82772f3c1fa8bc2826b1d246c2412587ee082205fc1c1164604944f940a982c206c204ac0950cd6051a04bc39f0262067a043c3990285018e0d681b9206e1c4c48b4055802a2422024c21f0bdd009e003804900a60b8c09e81350152009c023c22b02120f2c0c08324804f011c8e48053095e001c024813d026a02a404b813b010e45fc01381b3017e0f82013c4af027a04d40548097027645fc013805500c602fc1354055827612bc8bf8405122602fc0a483cb04e61a14111814f085e072c255404780aa011a054d099121a4a743b2884f0299011e0438046804f370c002891b04420c0c01340978152025c73083f71cd5) (ReplayFast.packedGroup 6 0x7407b814b1ac63fec01f8070803b008c009801b005a35d4018802f1b4e2f1c00382bf056e0074163822f01ee03e40a58d63012e00fc075811f026e10cc16d8599069617f433e862c807f052c6b18e0705aa01b4093849f1b960c1445182cb024a0d2c05782d080630c6c0d5402f9b4e35d400382bf056e03dc017814b1ac60ccc16a8053113e228a017c02f0d760c7c6e5402f9aea052c6b180f7000e04641c9913522e237240178d3b015e0d2c04e84d9024e0592017c39301f203dc06582610a4a0212016c01b000e02cc0168031007e01041c98261226a00bc19a80d08083001c15b86bb063e3d6c75f8335014237ac4cc403f803600b401880070166106402c82bf056e0104273803304c244d426740338d7600fc7ad8ebf1f36052c10e80331ce50106003841901d60ccc020403f89ce121c0ed8deb034a27c44fa810b019a38b475c8e9f043a00ce16a80048063001c0598059056e0ad46f582610d7600c42738033063e076c0d2819a8067055475f4031800e02cc16382b5098237ac18d8419057e0adc07586a9242a061408a81c71d7900b600380b3058e016400d8097005a0c6c01884c11c0e0e54139807722e63f84075854d03fd00c61f184e7063900b6003801b005a00cc02c8013003a00c409280d08067001c059802d058e025c02c803f000e106402f4031805a001c05982c7012e1064018803300bf03ac19b8041a42a0452019c00700b200fa018c02d000e02cc1638097045e106402c82bf056e00bc362820305460e4c53982cb046e2dfc932838101d604dc10080fd0bfa05cc17081970c5900be003805901ce001c15f83371bbe06da016c00701660b1c15f84c11c0e09cc03b80eb242a00bc016811f06961e0c317402f800e10645ec81ff000211f2016c3af000e02cc70382c709820afc01880de8037001c15f82b7003600b402080b300b20b1c091802f01763942017c0070036010415b80b3058e048c016803301da0c9401782b505f2050a017c007057e025c16583451c0e00ba019c0070036010415b80b3058e048c20c8059005a013c04b803301ce0f8a019c007057e0d1470383950dae1aa4019404f856a407c0a140418ca204ba016c01b0026001c0168005022a1064494402d8036001c009801d005a10540418da6805b001c20c824f0419006e00d8413000d006e003801b057e0adc008802d016601640eb82c701f60cec0a1830317b20494018c4c1065a0ebc017c3e1038e1aa4738402d80ea03e200dc007057e062404482b700260074008801b01f203d419280b300b20b1c11782fd0cba0ca407584410f5a19fc3f484ed0f79006e00382b70022006a00ec00702fe05f42748bc48037001c0ad802d01d5004e011804f00be00c400d80f90026007403a402d903a3a3a00ec04f01ee010c07c8c89003a3bfc0f39293103a0ec4886401d809e03e407b82c1011616fc01680070192472c45183688027006c003841302a6006c0af8e2d009e03e402f8023005a001c0648eb905b608a40098ebb05aa019a00dc153003605b475b401b80be013c0fe80230036167400382f705ea106c0a1401b8096013c1758301060e010401791cb003600749088de3188e029c77740418602012c2ce88a31dde48441df8e8f0082141c08180a701ba0d940794041872200041e8403180820972017c0c900623cd40178f3c8083001c2098040806300b400380c90061029e40e8efe8117057c72440718116047a020c007056e017c0a98023005a013c0648071014e031c0208f9d028601d411482eb060637f479f801b0061029e13d849707aa03dc07c80a7012e026470a8334818f001c15f804f019203e48a880130a5601d475d8eb9018e43940af8ebd239645dc7164075800e0afc8a88013056e01d42d5819c80e3013c00382bf028d017e0b581531d3e013c07b80f9058201c2018d0231e1d008e0118db701ee03e40a9815f1d5e0b0472f4023800e016402f8f4d00460cd419b8ffb007d008e003802308323dcc02f8f4d01fe084479880b3058e0afc15b84c90dfe339c6728273098209841d9803105f6197c7bb40ff80be3d34003802301660b1c15f82b700b203fc757814b1cbe04942608261023a45c47bd8f79020e0c7a092c335066e3fec073411d800e02cc01180ff1d5e052c72f805f1e9a0b1c15f82b7098209848b886bb1ef2041e70381c681ff001c0598023058e0adc091800700b2008c15f8e5f01772984086810b1466139c497405f800e008c05982c7056e05840aa8e5f02463aba011cf71004613ec71e805f03ae03ec07f405f824a3dc2011c1051ee6001c7b88059020e3de408e82bb09ce04b482f863b077e43745ec8e5f000a008c05d865f0cd23ddc02f8f74825b3d340ae81691d5e397c249903e823b041c7bc868b000e169c05986a70d560b4c1ab834305460d641f18f4c820f3dc4083811d1e9a0ccc183812582ae3aba083c1071e9a04760b78f70820f04147b98f710b22001c02c905f1e62437410885e50f8a1f0c8098fc90ae638740768df71d1a058c00282d51cbd041620b800681ff058c72f40e981ee001c431832e8197243c01fc4e7099d001e18a803f000e0f2a01fc109062a03a416280cb007e03da074c1070629039e27382ca817b028406689928177164c0a440b3882a0972052c25d082a015e02b82e306ea))) (q (q (ReplayFast.packedGroup 6 0x16003800300120a9c17283d1002223f4117822b0b3a168c3a68273226219140028230800700240058003072600b40068011014a03dc07c8085099d00360058003002209841c9802d099d002e00382b70a160f7c103844d0a4e13ec2898e3d053602dc22f90bc8007001c3228003014a097405c8519061e03dc05b8009002203e4042800b054e061c165400b800e001401d9001081a04a2002cba920f64322001c009054e001c00187290a06080c002800b001a03ac19b81e10a9e00aa005c00501ee02dc05580f900061ca410182a70a06002400386450016139c04c400d8012001c07c82030c8a139c07b80ab0131002e3948203000e03ac1f690fd0a9e0804539400580061ca4101800514e600240088a1900362912002c007054e000c28180050e8a002c0754005854e000c2818729000e00141bd80ea800b001c15380030a061064207872904061b1400483ed0dbe471c3168197000a002e003864509ce0072002c073000e0a9c172864507c60cdc0498025067a07fc8a2826d04ce09243b583390612148c88d806923cd000e00480070c8a0044138800302860504080839502fa0014317847d1c4e0dc411985a30b1500161388007054e0b9400880030286381c3548645028205f41ca82eb020200b400480eb04ae13dc00280f90026078c00687b507660d7c1228027003d001600881431c0e001c0758513054e0b9435480770c8a43bc0168009000a036c8988023001629cc1f08e7f1ce2199c73d4023975203c4094400b8eda058c1f84005800e10448008128800709c401686ff0012001c15382e5002200140058003023e03ac27d80230666479427480810846044a011c6a9023e12dc06d80a91cb1000e003802d00120a9c17280111c0e1aec018800314e602fc0fc83851d2e08144f78a0513e6272c0cd823480071aec00382a705ca00440118009000e0a9c1728011021e00bc35d80028063002400382a705ca44c2001c0030c1203344fb81a500fd008e01780030cda3afa005c007000a09c400482a705ca0044303862f00fa11f471381e9001605dc04081ff0d6e034c27480e901da008c70382b10066092c2d283b10c52471c20781850062068402681f8806700441bb831b006629cc05f81f902563a72019c007054e0b943228011006e00cc0c2804c806f0c7c05e804d1d7d008e1b8904b01c2485419988ed06310016138802d0dfe001c15382e501f2008c8a88007054e0b9400880371c0e1aec0178004806f001c15382e5023e03ac315402f83b606944f889f5141231c44e6400581ee074400184450cda0012011c271004600b600480070c8a0a9c115834b0a3a08dc31780ea8047004411f4009800e0a9c20f84070011007600884ce80130a9c003841f0c8a088c17284670fb610740048129078a0074321863f0e960a7415c401d800e1914153841f04460b94233841d0252023c00e80f7016e02b42098075084a032400284290f521d1c000907b1d1e2c645398007019219cc336913b09e2375200ec415000d004617c802309ea005c13d80072356166c7fd80b5067614a455684490246004435d804f081e007424381631ec1008e00382f5082a46aa00ec6bb090e396a00dc18b047200747f4822b003602b4077401b845603bc00d8006803b001c1158657075218bc1a9801b81d61914273401381ee008c009864b03fa167401b802d05ee010c0a081030046004c0038a9f092a07f40258023006e00bc00d8343090a0754657401b80460cdc0fe800700360db42f5867b003900b6016802383fa167417b803901ee008c20d80068047010c0fe859d000e173c3648037028243bc17b8a9f020604f424a858b232a0a142108022807303dc0fe859d000e173c36483c3073a010c0048226806f001c28784dd153d00be0a18c67020638f2011c14105ee0bc200ec2a703fa16740038fbf08ba162c1598a9e8037001c5d78335144207f42ce82a708ba4324024824306b22a7a009c6a105c614740464005803a055c003801b0026008c00e80371f1605540a585b31ea639a41ec83a50f3600143e4821d0b2610ac071865f1f1d004e00d8013000e01040ab801d802600bc00e8d75020a00bc00e801b1d6e058c7168007002635d40118eb9074a001410e859300723a346f480ed03e500e62d990130f8a179200ec01b0046001c025801d1e6a16fc01c803d07b21e748eb80531f1614bc108803e80a7007400d80070026010620b8dc0803b058c00e403f8b7e001c08882eb007d00f612e8007083612d419a826105150076009801d01ee03e41608d62803b001c00e80fb007a447c274401d800e006c0258e49003a084420b8e6a803b001c011801b0096392401c85bf07b21e748eb801d09f6097408884e50e820eb4175825b1c0239bc85e8e3d007f02d40a1402f803609740098031007e369c7a9801d005e439a01fc01b04ba004c0b78dc1003a00bc0de40319d3e05bc75b402f800e00bc2878323207d00be07d800700b2304487782e30a3a440c81f808d1c0e0abc35a872904060722016c4fb1c7900760038059003600742738485005e00b415a8ffb063900be0038059003600742738485066a3fec267402d9ea6439c03c80fb207e0bfc0eb401d800e12141f183371ea601e4873803d01b1006e0118013003600b46ba8031005e369c00382bf056e) (ReplayFast.packedGroup 5 0x1ac0e18b42802f000407780b9002a132404e80170032007c13f81c316bd007e00480010e5242bc00480010242035a00cc09d01de132400a801708d61b9c22980190702007c2508b150386000200fd0af0001005e000846b031e01ac26c8a0714120e3422989c31c0e273200ac1ad00030a9c0018001003e1b9c00b8021002a09c402a822b08360b940114015854e000c0008017003e009423f8014804b0a9c00b84c1054e000c01083ef056e008a010c2a7002e13040108050804723ec00480030002005c00f86e71206015448388f900de1cdc467401589960052010c0030012000489e88f11206008430489068043000c00081810041007e00189090012000c00b826109b21a941cd800111e2240c48386090c3644d425884e111f6084c47c80a31c1e233a00bc00311be005c00480030752019200bc0030f6d00160048004801b000c271841d0446005c25491c508e6097c2a5800d21b100761538009044602c412c400180060004452401b8006186a00cc00909b5005e111844e80270a9c0018483091a021a008c139037225cc00180110372004c02d861b12fe49dc30484908027000c008838d04ee49dc86640118022045c28b810d06ce018c0a240118006145c0868367073206e44a78145075606a437f8cd4801f003c0088013002e2f041fa90a31799005e0098227214604ea009c41d054e112411182b7012a33ec2168e3d0dfe170c021809100f5004600881f1001b107415384490182030c22e8001056e0f3c1e0800d04e60984876401188ea11cc00882b7083a0a9c224838b0931004622e841d054e112411181fd0b8216741c5858b238e10ea007c1f1178e2f14113800f083a088c25584e3080e040c20e82a70892010c371819e801f000c6ba8011001e372c0098db7093e09da009cd750022003c6e5818d000612746e0400f83e22f1c5e282270022004c929800f0959004e0ca845c80232f1c5e28227083a004425984a5181207f41d1867b175500465e38bc5083a088c00884a903e100466e58bc7178a089c23982a7083a088c5528d75000230242248db707ba1e748eb80351b3201141c591dd03f5003600180d5019d002e89e80208013002400b800d077213141a7852104e60e641528e0f0016000c354809b00aa06443c3400d801a002400b90ac801b002400b80030189002e08c828700ad0026003800307b6186a003c0030051001615b80468007000c0048007054e0b94322913122fa0f442ce809f0b4619fc0028257082a03ac07b80f909ce02ac220801901321b848dc88a6800b000c0048007054e0b941e888fd023213d4117800507be113414d845f0515)) (q (ReplayFast.packedGroup 2 0x1e0008009000608ac0c14005a15a0002001c0090002000c00d8fff0372046c4bf4003800606640018109002603ba001c2a704ae005420d800d000a001c0048001031e000c00581ad0971000e0018060801b000420d810902f2107402e81f109524714006801d01ca0de4789800e802b005c000801513e2) (q (ReplayFast.packedGroup 1 0x8ac002801b000e0e640008e0f129100260d98002800300240088000800f06e400040038002000c11580071ffe4332003c001000e000c11581b90235) (ReplayFast.packedGroup 0 0x900061bfc1e080b902e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29133 : (runProg 6 (evenMask 217) (s29133,get4 s29133 0) p29133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h66 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R (R Z5307 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1836,Z6074,Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R Z7045 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R Z4768 u84 84),Z276,Z276⟩,⟨(R u24 Z1205 24),Z5424,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),Z7285,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4896,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5622 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 Z2321 109),Z6600,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3266,Z7537,Z3266,Z3266⟩⟩,⟨⟨Z671,Z5188,Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,Z7780,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5330 u84 84),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6134,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7147 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z322 u39 39),(R Z4794 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1221 24),Z5475,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2212,Z6394,Z2212,Z2212⟩,⟨Z2989,Z7346,Z2989,Z2989⟩⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u12 Z1419 12),(R (R Z5677 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2357 109),Z6640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3305,Z7555,Z3305,Z3305⟩⟩,⟨⟨(R Z774 u80 80),Z5211,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,(R Z7809 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4342,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5368 u84 84),Z1114,Z1114⟩,⟨(R u103 Z2019 103),Z6192,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2817,Z7209,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4823 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z5528,Z1323,Z1323⟩,⟨Z2238,Z6436,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7376 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5112 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),Z5734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6682,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z792 16),Z5243,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6856 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R Z4698 u60 60) u124 124),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u24 Z1158 24),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2052 u39 39),Z6242,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u24 Z2849 24),Z7259,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u16 Z368 16),Z4857,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1355,Z5577,Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u124 124),Z6528,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5147,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1500,Z5752,Z1500,Z1500⟩,⟨(R Z2482 u104 104),Z6755,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3488,Z7716,Z3488,Z3488⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z5271,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u103 Z1797 103),Z6026,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2650 u60 60),Z6877,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4122,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R (R Z5311 u60 60) u124 124),Z992,Z992⟩,⟨(R u98 Z1847 98),Z6082,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2748,Z7084,Z2748,Z2748⟩⟩,⟨⟨Z283,Z4772,Z283,Z283⟩,⟨(R u24 Z1209 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2175,(R Z6370 u104 104),Z2175,Z2175⟩,⟨(R u49 Z2895 49),Z7307,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4902 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1400,(R (R Z5644 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2325 109),(R Z6608 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3273,(R Z7542 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z715,(R Z5194 u84 84),Z715,Z715⟩,⟨(R u29 Z1557 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4242 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1946 u34 34),Z6142,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2781,Z7177,Z2781,Z2781⟩⟩,⟨⟨Z329,Z4802,Z329,Z329⟩,⟨(R u24 Z1227 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2220,Z6408,Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z7350,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z5081 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1427 12),Z5701,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2361 109),Z6654,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3312 u124 124),Z7582,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z5218,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6832,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3696,Z7818,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R Z5372 u84 84),Z1138,Z1138⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6204 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7219 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z353,Z4829,Z353,Z353⟩,⟨Z1333,Z5536,Z1333,Z1333⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7383,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z564,(R (R Z5124 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1488 93),Z5739,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6700,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,Z7622,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z797 16),Z5249,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6002,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2612 113),(R Z6860 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5406 u84 84),Z1190,Z1190⟩,⟨Z2056,Z6260,Z2056,Z2056⟩,⟨(R u24 Z2853 24),(R Z7265 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4865 u60 60) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1359,(R (R Z5581 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z6574,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3216,Z7500,Z3216,Z3216⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5162 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1508 29),Z5774,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6759,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3495,Z7722,Z3495,Z3495⟩⟩,⟨⟨Z936,Z5281,Z936,Z936⟩,⟨(R u103 Z1808 103),Z6036,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2654 u60 60),(R Z6924 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z996 24),(R Z5317 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1854,Z6090,Z1854,Z1854⟩,⟨Z2757,Z7089,Z2757,Z2757⟩⟩,⟨⟨Z293,(R (R Z4781 u60 60) u124 124),Z293,Z293⟩,⟨(R u24 Z1213 24),Z5460,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u98 Z2180 98),Z6378,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2933 113),Z7314,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z5060,Z491,Z491⟩,⟨Z1408,Z5654,Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R Z6616 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3280,Z7546,Z3280,Z3280⟩⟩,⟨⟨(R Z721 u80 80),(R Z5199 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6804,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R Z7800 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4294 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z5347 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1957 98),Z6154,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2785,Z7182,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4810 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z6420 u104 104),Z2225,Z2225⟩,⟨Z2999,Z7365,Z2999,Z2999⟩⟩,⟨⟨Z550,(R Z5087 u84 84),Z550,Z550⟩,⟨(R (R Z1462 u76 76) u124 124),Z5718,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),Z6662,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,(R Z7597 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5224,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1639,Z5964,Z1639,Z1639⟩,⟨(R u49 Z2577 49),Z6836,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3716,Z7833,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4454,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1142 u88 88),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2029 103),Z6216,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R Z7240 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4838,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1344,Z5541,Z1344,Z1344⟩,⟨(R u12 Z2251 12),(R Z6504 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3179,Z7388,Z3179,Z3179⟩⟩,⟨⟨(R u12 Z569 12),Z5138,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1492 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6714,Z2435,Z2435⟩,⟨Z3390,Z7704,Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5259,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6010,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2616 113),Z6864,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3821⟩⟩,⟨⟨⟨Z255,Z4758,Z255,Z255⟩,⟨(R Z1195 u88 88),(R Z5411 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z6270,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2858 24),(R Z7269 u104 104),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4873 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1370,Z5601,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6582,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,Z7516,Z3242,Z3242⟩⟩,⟨⟨(R u12 Z585 12),Z5174,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z5782,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z6768,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3505,(R Z7769 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z959,(R (R Z5295 u60 60) u124 124),Z959,Z959⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R Z2677 u84 84),Z6960,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4178 u60 60) u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u24 Z1000 24),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1864,Z6106,Z1864,Z1864⟩,⟨Z2771,Z7093,Z2771,Z2771⟩⟩,⟨⟨(R Z298 u66 66),(R Z4786 u84 84),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u24 Z1217 24),Z5468,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2197,Z6386,Z2197,Z2197⟩,⟨(R Z2967 u60 60),Z7319,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5067,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z6632,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3298,Z7550,Z3298,Z3298⟩⟩,⟨⟨Z750,(R (R (R Z5205 u60 60) u84 84) u124 124),Z750,Z750⟩,⟨(R u93 Z1582 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R Z6810 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3645,(R Z7804 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R Z5353 u84 84),Z1095,Z1095⟩,⟨(R u98 Z1969 98),Z6170,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2808 u39 39),Z7202,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z340,Z4815,Z340,Z340⟩,⟨(R u93 Z1299 93),Z5516,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨(R Z3047 u124 124),(R Z7371 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z556,(R (R Z5099 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1471 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),Z6672,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,(R Z7607 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z5232 u60 60) u124 124),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R Z1655 u80 80),Z5978,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3756,Z7843,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4542 u60 60) u124 124),Z174,Z174⟩,⟨(R Z1147 u88 88),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z6224,Z2044,Z2044⟩,⟨Z2841,Z7245,Z2841,Z2841⟩⟩,⟨⟨(R u24 Z363 24),Z4850,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1349,Z5567,Z1349,Z1349⟩,⟨Z2269,Z6516,Z2269,Z2269⟩,⟨Z3183,Z7490,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z573 12),Z5143,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),Z5748,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2455 16),Z6725,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3456,(R Z7709 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z894,Z5264,Z894,Z894⟩,⟨(R Z1788 u39 39),Z6018,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2640,Z6873,Z2640,Z2640⟩,Z3843⟩⟩,⟨⟨⟨Z263,Z4764,Z263,Z263⟩,⟨(R Z1199 u88 88),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2133 u97 97),Z6288,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2868,Z7278,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4886 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5607,Z1385,Z1385⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z7532,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5183,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5788,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R Z7773 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z980,Z5303,Z980,Z980⟩,⟨Z1826,Z6066,Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R Z7009 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,Z5308,Z988,Z988⟩,⟨Z1837,Z6076,Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z7050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z4769,Z277,Z277⟩,⟨(R u24 Z1206 24),Z5425,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u98 Z2164 98),Z6360,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7286,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4898 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5633,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z6602 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3267,(R Z7539 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5190 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,Z7782,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5334 u84 84),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6136,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z7158,Z2776,Z2776⟩⟩,⟨⟨(R Z323 u39 39),(R Z4795 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1222 24),Z5476,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2217,Z6398,Z2217,Z2217⟩,⟨Z2991,Z7347,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z513 12),(R Z5074 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1421 12),Z5694,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2358 109),Z6644,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3306,Z7556,Z3306,Z3306⟩⟩,⟨⟨Z776,Z5213,Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6817,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3689,(R Z7810 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4354,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,(R Z5369 u84 84),Z1120,Z1120⟩,⟨(R u103 Z2021 103),Z6198,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),Z7210,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4824,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R (R Z5529 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2239,Z6440,Z2239,Z2239⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7378,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z5116,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6684,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z7615,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z5244 u60 60) u124 124),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u98 Z1749 98),Z5996,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2603 113),(R Z6857 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4702,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z5403 u84 84),Z1167,Z1167⟩,⟨(R Z2053 u39 39),Z6244,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2850 24),Z7260,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u24 Z369 24),Z4858,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1356,(R (R Z5578 u60 60) u124 124),Z1356,Z1356⟩,⟨(R (R Z2292 u76 76) u124 124),Z6532,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3208,Z7496,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z5154 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6756 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3489,Z7718,Z3489,Z3489⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5274 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1798 103),Z6028,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2651,(R Z6909 u104 104),Z2651,Z2651⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4126 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5313 u84 84),Z993,Z993⟩,⟨(R u98 Z1848 98),Z6084,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,Z7086,Z2749,Z2749⟩⟩,⟨⟨Z287,Z4773,Z287,Z287⟩,⟨(R u24 Z1210 24),Z5455,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u98 Z2176 98),(R Z6372 u104 104),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2921 113),Z7311,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5057 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,(R (R Z5647 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R Z6610 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3274,(R Z7543 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z718 u80 80),(R Z5196 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6800,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3578,(R Z7797 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R Z5340 u84 84),Z1009,Z1009⟩,⟨(R Z1947 u34 34),Z6146,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2782,Z7179,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z330 103),Z4803,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,Z5497,Z1254,Z1254⟩,⟨Z2222,Z6414,Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z7351,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z524,(R Z5083 u84 84),Z524,Z524⟩,⟨(R u12 Z1430 12),(R (R Z5702 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3313 u124 124),Z7583,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5219 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5956,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6833,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3708,Z7821,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4410 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R Z5376 u84 84),Z1139,Z1139⟩,⟨(R (R u103 Z2026 103) u104 104),Z6210,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2827 103),Z7222,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z354,Z4831,Z354,Z354⟩,⟨Z1335,Z5537,Z1335,Z1335⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7384,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5127,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1489 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6704,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5254,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6004,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2613 113),(R Z6861 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4752 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,(R Z5408 u84 84),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z6262 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2855 24),(R Z7266 u104 104),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4866,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1360,(R (R Z5585 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6576,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3234,Z7513,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5163,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6761,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,Z7725,Z3498,Z3498⟩⟩,⟨⟨Z941,(R (R Z5282 u60 60) u124 124),Z941,Z941⟩,⟨(R u103 Z1809 103),Z6038,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,(R Z6951 u104 104),Z2660,Z2660⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R Z5318 u84 84),Z997,Z997⟩,⟨(R u98 Z1858 98),Z6094,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2762,Z7090,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u66 66),Z4782,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u24 Z1214 24),(R (R Z5461 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u98 Z2182 98),Z6380,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2942,Z7315,Z2942,Z2942⟩⟩,⟨⟨Z492,Z5062,Z492,Z492⟩,⟨Z1409,Z5658,Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R Z6620 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3284,Z7547,Z3284,Z3284⟩⟩,⟨⟨Z722,(R Z5202 u84 84),Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),Z6805,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R Z7801 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4298 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z6156,Z1960,Z1960⟩,⟨Z2786,Z7183,Z2786,Z2786⟩⟩,⟨⟨Z334,Z4811,Z334,Z334⟩,⟨(R u93 Z1287 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,Z6422,Z2229,Z2229⟩,⟨Z3018,Z7368,Z3018,Z3018⟩⟩,⟨⟨Z551,Z5093,Z551,Z551⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5719,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6664,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z785 16),Z5226,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1645,Z5966,Z1645,Z1645⟩,⟨(R u49 Z2578 49),Z6837,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3719,Z7834,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4458 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1143 u88 88),(R Z5383 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6218,Z2041,Z2041⟩,⟨(R u103 Z2833 103),Z7241,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z360,Z4840,Z360,Z360⟩,⟨Z1345,(R (R Z5548 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u12 Z2255 12),Z6508,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3180,Z7389,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5139,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1493 93),Z5745,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2452,Z6720,Z2452,Z2452⟩,⟨Z3434,(R Z7705 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5261,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6866,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3823⟩⟩,⟨⟨⟨Z256,Z4759,Z256,Z256⟩,⟨(R Z1196 u88 88),(R (R (R Z5412 u60 60) u84 84) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z6274,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2859 24),(R Z7270 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4874,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1380,Z5603,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,Z7517,Z3246,Z3246⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z5175 u60 60) u124 124),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1529 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z6770,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3506,(R Z7770 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z960,Z5299,Z960,Z960⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6984 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1001 24),(R Z5325 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1869 u104 104),Z6114,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2772,(R Z7120 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z299 u66 66),(R Z4787 u84 84),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u24 Z1218 24),Z5469,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2198,Z6388,Z2198,Z2198⟩,⟨(R Z2970 u60 60),Z7323,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5068,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6634,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3299,Z7551,Z3299,Z3299⟩⟩,⟨⟨(R Z771 u80 80),(R Z5207 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,(R Z7806 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),(R Z5357 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1974 u104 104),Z6178,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2809,Z7204,Z2809,Z2809⟩⟩,⟨⟨(R u103 Z341 103),Z4816,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,(R (R Z5518 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2235,Z6430,Z2235,Z2235⟩,⟨(R Z3048 u124 124),(R Z7372 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z557,Z5102,Z557,Z557⟩,⟨(R u29 Z1473 29),Z5723,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6674,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3333,(R Z7608 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5236,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5980,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6850,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3758,Z7844,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z4578 u60 60) u124 124),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1148,(R Z5388 u84 84),Z1148,Z1148⟩,⟨Z2045,Z6228,Z2045,Z2045⟩,⟨(R u24 Z2844 24),Z7246,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4852,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1350,Z5568,Z1350,Z1350⟩,⟨Z2270,Z6520,Z2270,Z2270⟩,⟨Z3195,Z7492,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z574 12),Z5144,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z5749,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2456,Z6743,Z2456,Z2456⟩,⟨Z3458,(R Z7710 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z906,(R (R Z5265 u60 60) u124 124),Z906,Z906⟩,⟨Z1789,Z6020,Z1789,Z1789⟩,⟨Z2644,Z6874,Z2644,Z2644⟩,Z3847⟩⟩,⟨⟨⟨Z267,(R (R Z4765 u60 60) u124 124),Z267,Z267⟩,⟨(R u24 Z1202 24),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,⟨Z2871,Z7280,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4891 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5614 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z6594,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,Z7533,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5184 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6775,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z7774 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5304 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z7013 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z990 24),Z5309,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1838,Z6078,Z1838,Z1838⟩,⟨(R u113 Z2726 113),Z7054,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z281,Z4770,Z281,Z281⟩,⟨(R u24 Z1207 24),Z5426,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2166,Z6366,Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u104 104),Z7290,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4899,Z455,Z455⟩,⟨Z1395,(R (R Z5635 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R Z6604 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3268,(R Z7540 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z696,(R (R Z5191 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1554 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7785,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z4210,Z88,Z88⟩,⟨(R u24 Z1006 24),(R Z5335 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,(R Z6138 u104 104),Z1924,Z1924⟩,⟨Z2778,Z7161,Z2778,Z2778⟩⟩,⟨⟨(R Z325 u39 39),(R (R (R Z4796 u60 60) u84 84) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1224 24),Z5477,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2218,Z6400,Z2218,Z2218⟩,⟨(R Z2993 u124 124),Z7348,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R Z5075 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1424,(R (R Z5695 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2359 109),Z6648,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3310,Z7559,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5216,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1594 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z6830,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3691,(R Z7811 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4358 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z6200,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2820,Z7212,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z346 103),Z4825,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1328,Z5532,Z1328,Z1328⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7380,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z5118,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5737,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6694,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3357,Z7618,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5247,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u98 Z1750 98),(R Z5998 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2604 113),(R Z6858 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4710 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R Z5404 u84 84),Z1186,Z1186⟩,⟨(R Z2054 u39 39),Z6252,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2851,Z7262,Z2851,Z2851⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4863,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1357,Z5579,Z1357,Z1357⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6570 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3209,Z7498,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z579 12),Z5158,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),Z5759,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2484 u80 80),Z6757,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3491,Z7719,Z3491,Z3491⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z5278,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R Z2652 u60 60),Z6912,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z994 24),(R Z5314 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1852,Z6086,Z1852,Z1852⟩,⟨Z2750,(R Z7087 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R u24 Z1211 24),Z5458,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u98 Z2177 98),Z6374,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2927 113),(R Z7312 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z475 12),Z5058,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1406,(R (R Z5650 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2328 109),(R Z6612 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3278,(R Z7544 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R Z719 u80 80),(R Z5197 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),Z5839,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩,⟨Z3589,(R Z7798 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4254 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R Z5345 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u34 34),Z6148,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2783,(R Z7180 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z331,Z4804,Z331,Z331⟩,⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,Z6416,Z2223,Z2223⟩,⟨Z2997,Z7352,Z2997,Z2997⟩⟩,⟨⟨Z528,(R Z5084 u84 84),Z528,Z528⟩,⟨Z1440,Z5704,Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6658,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3315 u124 124),Z7585,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5220,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u24 Z1624 24),Z5958,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2575,Z6834,Z2575,Z2575⟩,⟨Z3710,Z7825,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5377 u84 84),Z1140,Z1140⟩,⟨(R (R u103 Z2027 103) u104 104),Z6212,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2829 103),Z7224,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z356 24),Z4834,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1336,Z5538,Z1336,Z1336⟩,⟨(R u12 Z2246 12),Z6498,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3158,Z7386,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z567 12),Z5132,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),Z5742,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6708,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R Z7697 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6006,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z6862 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3811⟩⟩,⟨⟨⟨Z244,Z4753,Z244,Z244⟩,⟨Z1192,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1192,Z1192⟩,⟨(R u109 Z2110 109),(R Z6264 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2856 24),(R Z7267 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z380,Z4869,Z380,Z380⟩,⟨Z1368,(R (R Z5595 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2308 45),Z6578,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3235,(R Z7514 u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z5172,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1510 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z6763,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z7727,Z3500,Z3500⟩⟩,⟨⟨Z957,Z5283,Z957,Z957⟩,⟨Z1811,Z6046,Z1811,Z1811⟩,⟨(R Z2675 u124 124),Z6954,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,(R Z5322 u84 84),Z998,Z998⟩,⟨(R u98 Z1859 98),Z6096,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2763,Z7091,Z2763,Z2763⟩⟩,⟨⟨(R Z295 u66 66),(R Z4784 u84 84),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u24 Z1215 24),Z5463,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2185,Z6382,Z2185,Z2185⟩,⟨Z2946,Z7317,Z2946,Z2946⟩⟩,⟨⟨Z495,Z5063,Z495,Z495⟩,⟨Z1410,(R (R Z5660 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z6624 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7548,Z3293,Z3293⟩⟩,⟨⟨Z724,(R Z5203 u84 84),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R Z7802 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z5351 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1967 98),Z6162,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2787,Z7185,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z335 103),Z4813,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨Z3044,Z7369,Z3044,Z3044⟩⟩,⟨⟨Z554,Z5097,Z554,Z554⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5720,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),Z6666,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,(R Z7605 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z786 16),Z5230,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5974,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6838,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3722,Z7835,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4462,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1144 u88 88),(R Z5384 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,Z6220,Z2042,Z2042⟩,⟨Z2835,Z7242,Z2835,Z2835⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4846 u60 60) u124 124),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1347,Z5552,Z1347,Z1347⟩,⟨(R u12 Z2257 12),Z6510,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3181,Z7390,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5141,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1494 93),Z5746,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2453 16),Z6722,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3451,(R Z7706 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5262,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z6014,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2626,Z6869,Z2626,Z2626⟩,Z3825⟩⟩,⟨⟨⟨Z261,Z4761,Z261,Z261⟩,⟨(R Z1197 u88 88),(R Z5413 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z6276,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2860 24),Z7273,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4884,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5604,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7519,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5178,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2501 49),(R Z6771 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3531,(R Z7771 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z962,(R (R Z5300 u60 60) u124 124),Z962,Z962⟩,⟨Z1824,Z6058,Z1824,Z1824⟩,⟨(R (R Z2679 u84 84) u124 124),Z6989,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4190 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),(R Z5328 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6118,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,(R Z7137 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z300,(R Z4788 u84 84),Z300,Z300⟩,⟨(R u24 Z1219 24),(R (R Z5470 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2199,Z6390,Z2199,Z2199⟩,⟨Z2978,Z7330,Z2978,Z2978⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z5069,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1414,(R (R Z5669 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6636,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3300,Z7552,Z3300,Z3300⟩⟩,⟨⟨(R Z772 u80 80),Z5208,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5864,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6812,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3651,(R Z7807 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4330,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),(R Z5358 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2015 103),Z6180,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),Z7206,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4819,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,Z5521,Z1321,Z1321⟩,⟨Z2236,Z6432,Z2236,Z2236⟩,⟨(R Z3050 u124 124),(R Z7374 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z558,Z5108,Z558,Z558⟩,⟨(R u29 Z1477 29),Z5724,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6676,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7610 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5238,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5986,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6851,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3759,Z7846,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4662 u60 60) u124 124),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R u24 Z1154 24),(R Z5398 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2049,Z6232,Z2049,Z2049⟩,⟨Z2846,Z7247,Z2846,Z2846⟩⟩,⟨⟨Z366,Z4855,Z366,Z366⟩,⟨Z1353,(R (R Z5569 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2273,Z6524,Z2273,Z2273⟩,⟨Z3197,(R Z7493 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5145 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,Z6748,Z2467,Z2467⟩,⟨Z3460,(R Z7711 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z907,Z5266,Z907,Z907⟩,⟨(R Z1791 u39 39),Z6022,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,Z6875,Z2647,Z2647⟩,Z3854⟩⟩,⟨⟨⟨Z270,Z4766,Z270,Z270⟩,⟨(R u24 Z1203 24),(R Z5417 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z2877,Z7281,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4894,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5618,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7534,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5185,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6776,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3550,Z7776,Z3550,Z3550⟩⟩,⟨⟨(R Z984 u84 84),Z5305,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,(R Z6070 u104 104),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z7015 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4038 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z991,(R (R Z5310 u60 60) u124 124),Z991,Z991⟩,⟨(R u98 Z1846 98),Z6080,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2734,Z7082,Z2734,Z2734⟩⟩,⟨⟨Z282,Z4771,Z282,Z282⟩,⟨(R u24 Z1208 24),Z5437,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u98 Z2173 98),Z6368,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2893,Z7291,Z2893,Z2893⟩⟩,⟨⟨Z459,(R (R Z4901 u60 60) u124 124),Z459,Z459⟩,⟨Z1396,Z5638,Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R Z6606 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3272,(R Z7541 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z714,(R Z5193 u84 84),Z714,Z714⟩,⟨(R u29 Z1555 29),Z5812,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z6798 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4234,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1007 24),(R Z5336 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1940,(R Z6140 u104 104),Z1940,Z1940⟩,⟨Z2780,Z7165,Z2780,Z2780⟩⟩,⟨⟨Z328,Z4799,Z328,Z328⟩,⟨(R u24 Z1226 24),(R (R Z5478 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2219,Z6406,Z2219,Z2219⟩,⟨(R Z2994 u124 124),Z7349,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R Z5077 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),(R (R Z5699 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6652,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3311 u124 124),(R Z7580 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 Z779 16),Z5217,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1595 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6831 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3694,(R Z7813 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4378,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R Z5371 u84 84),Z1128,Z1128⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6202 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7216,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z347,Z4827,Z347,Z347⟩,⟨Z1330,Z5535,Z1330,Z1330⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7381,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z5122,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z5738,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6696,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,Z7621,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5248,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u98 Z1752 98),(R Z6000 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2605 113),(R Z6859 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4722 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1187,Z1187⟩,⟨(R Z2055 u39 39),Z6258,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,Z7263,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z371 16),Z4864,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1358,Z5580,Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6572 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3211,Z7499,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z580 12),Z5161,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6758,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3493,Z7720,Z3493,Z3493⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z5279,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1800,Z6034,Z1800,Z1800⟩,⟨(R Z2653 u60 60),Z6921,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z995 24),(R Z5316 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1853,Z6088,Z1853,Z1853⟩,⟨Z2754,Z7088,Z2754,Z2754⟩⟩,⟨⟨Z289,Z4780,Z289,Z289⟩,⟨(R u24 Z1212 24),Z5459,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2178,Z6376,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7313,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z5059,Z478,Z478⟩,⟨Z1407,(R (R Z5651 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2329,(R Z6614 u104 104),Z2329,Z2329⟩,⟨Z3279,(R Z7545 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R Z720 u80 80),(R Z5198 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R Z7799 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4270 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z5346 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1956 98),Z6150,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2784,Z7181,Z2784,Z2784⟩⟩,⟨⟨Z332,Z4809,Z332,Z332⟩,⟨(R u93 Z1281 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z6418 u104 104),Z2224,Z2224⟩,⟨(R Z2998 u124 124),(R Z7362 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z531,(R (R (R Z5085 u60 60) u84 84) u124 124),Z531,Z531⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5714 u60 60) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z6660,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3316 u124 124),Z7587,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5221,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5962,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u49 Z2576 49),Z6835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3713,Z7831,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,Z4450,Z141,Z141⟩,⟨Z1141,(R Z5378 u84 84),Z1141,Z1141⟩,⟨(R (R u103 Z2028 103) u104 104),Z6214,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7239,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,(R (R Z4835 u60 60) u124 124),Z357,Z357⟩,⟨Z1337,(R (R Z5539 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u12 Z2249 12),Z6500,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3169,Z7387,Z3169,Z3169⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5135 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1491 93),Z5743,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6712,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3388,Z7702,Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5258,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6008,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6863,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3818⟩⟩,⟨⟨⟨Z247,Z4755,Z247,Z247⟩,⟨Z1193,(R Z5410 u84 84),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6268,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2857,(R Z7268 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4872,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,Z5599,Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z6580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5173,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1527 93),Z5781,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6766,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,Z7731,Z3501,Z3501⟩⟩,⟨⟨Z958,Z5294,Z958,Z958⟩,⟨(R Z1815 u97 97),Z6048,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6956,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4174,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5323 u84 84),Z999,Z999⟩,⟨(R u98 Z1860 98),Z6100,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2764,Z7092,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u66 66),(R Z4785 u84 84),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u24 Z1216 24),Z5467,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2189,Z6384,Z2189,Z2189⟩,⟨Z2965,Z7318,Z2965,Z2965⟩⟩,⟨⟨Z504,Z5064,Z504,Z504⟩,⟨Z1411,Z5662,Z1411,Z1411⟩,⟨(R u45 Z2335 45),(R Z6628 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,Z7549,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z729 16),(R Z5204 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z7803 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4306 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1091,(R Z5352 u84 84),Z1091,Z1091⟩,⟨(R u98 Z1968 98),Z6168,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2796,Z7187,Z2796,Z2796⟩⟩,⟨⟨(R u103 Z336 103),Z4814,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z6426,Z2231,Z2231⟩,⟨(R Z3046 u124 124),(R Z7370 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z555,Z5098,Z555,Z555⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5721,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z6668,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R Z7606 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z787 16),Z5231,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1654 u88 88),Z5976,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),(R Z6848 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3735,Z7836,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,Z4534,Z164,Z164⟩,⟨(R Z1145 u88 88),(R Z5385 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,Z6222,Z2043,Z2043⟩,⟨Z2840,Z7243,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z362 16),Z4849,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1348,Z5554,Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z6512,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3182,Z7391,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5142,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1495 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2454 16),(R Z6723 u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3454,(R Z7708 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z883,Z5263,Z883,Z883⟩,⟨(R Z1787 u39 39),Z6016,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,Z6872,Z2628,Z2628⟩,Z3830⟩⟩,⟨⟨⟨Z262,Z4763,Z262,Z262⟩,⟨(R Z1198 u88 88),(R Z5414 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z6278,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z7275,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4885,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5605 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,(R Z7531 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5180 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z7772 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z979,Z5301,Z979,Z979⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7001 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R Z5329 u84 84),Z1003,Z1003⟩,⟨(R u109 Z1906 109),Z6120,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,(R Z7145 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z321,(R Z4793 u84 84),Z321,Z321⟩,⟨(R u24 Z1220 24),Z5472,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2209,Z6392,Z2209,Z2209⟩,⟨Z2982,(R Z7345 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R (R Z5070 u60 60) u124 124),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u12 Z1416 12),Z5674,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2356 109),Z6638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3304,Z7553,Z3304,Z3304⟩⟩,⟨⟨(R Z773 u80 80),Z5209,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R Z7808 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4334,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2016 103),Z6184,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),(R Z7207 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z343,Z4822,Z343,Z343⟩,⟨Z1322,Z5527,Z1322,Z1322⟩,⟨Z2237,Z6434,Z2237,Z2237⟩,⟨Z3051,(R Z7375 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z559 u76 76),Z5110,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),Z5733,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6680,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3351,(R Z7611 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z791 16),Z5242,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5988,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4694,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u24 Z1155 24),(R Z5399 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2050,Z6238,Z2050,Z2050⟩,⟨(R u24 Z2847 24),(R Z7257 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4856 u60 60) u124 124),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1354,(R (R Z5574 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2279,Z6525,Z2279,Z2279⟩,⟨Z3199,Z7494,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5146,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1499 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,Z6753,Z2473,Z2473⟩,⟨Z3462,Z7715,Z3462,Z3462⟩⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨(R u103 Z1796 103),Z6024,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2649 u60 60),Z6876,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3861⟩⟩,⟨⟨⟨Z275,Z4767,Z275,Z275⟩,⟨(R u24 Z1204 24),Z5420,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2158 u34 34),Z6352,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7284,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4895 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5620,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6598,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3264,Z7535,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5187 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5807,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6778,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,Z7777,Z3563,Z3563⟩⟩,⟨⟨(R Z985 u84 84),Z5306,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1835,(R Z6072 u104 104),Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29133 ok29133)
