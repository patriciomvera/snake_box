import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s27400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536971112478) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 918844280247222312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 138000521166896) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 130855037599776) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 123159530987604) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 1008923976355463220) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 138005084799064) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 9076734923155465437220) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657349) (lf 1135007171856482328) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 1130537656284774412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 8707601871202370748430) (lf 1728667) (lf 1728667)) (node (lf 3408183) (lf 1071964475802288184) (lf 3408183) (lf 3408183))) (node (node (lf 253979) (lf 783713199668396062) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 130852286808086) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 6493992586751244533782) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 9076861061328427384936) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 117660831105064) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1008901985585709100) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1044936279022436408) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104664461493) (lf 130857453813792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758472325) (lf 6346391613663047041048) (lf 13758472325) (lf 13758472325)) (node (lf 106114751783085) (lf 123158725656648) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364932) (lf 6051171644292049518604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925))) (node (node (lf 30238650343447) (lf 1008922874964770840) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 137998239465486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 675621310113693716) (lf 16980353181) (lf 16980353181)) (node (lf 3195205) (lf 8560181070686570725444) (lf 3195205) (lf 3195205))) (node (node (lf 990895282651873428) (lf 7379508364282998194206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516143) (lf 10402594848) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8560117995003019984918) (lf 16577781927) (lf 16577781927)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 123156980588590) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 1135023665873322028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947140) (lf 1062957274601717828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798329) (lf 7231916400593078714404) (lf 16577798329) (lf 16577798329))) (node (node (lf 1450127) (lf 963853888912687128) (lf 1450127) (lf 1450127)) (node (lf 64324987412501) (lf 7896161336625625464904) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 792710506137124876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227941) (lf 8560118009296671146032) (lf 3227941) (lf 3227941))) (node (node (lf 118209782161559) (lf 6641602571436743295004) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 882790749048438804) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 738671708655091732) (lf 1925349) (lf 1925349)) (node (lf 3539277) (lf 9076861041537218084932) (lf 3539277) (lf 3539277))) (node (node (lf 158331889221656) (lf 1135019266887221278) (lf 158331889221656) (lf 158331889221656)) (node (lf 106115490054320) (lf 90170356072484) (lf 106115490054320) (lf 106115490054320)) (node (lf 139104127639757) (lf 9076861016248450646038) (lf 139104127639757) (lf 139104127639757)) (lf 954852741401444376))) (node (node (node (lf 10134610055) (lf 112163273834572) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 1008918478394589230) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436399631) (lf 114359611883600) (lf 5436399631) (lf 5436399631)) (node (lf 25636552766) (lf 882795692824231972) (lf 25636552766) (lf 25636552766))) (node (node (lf 7748434236364146507923) (lf 7379481339386699038744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 1130494775330652172) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549287205720621080) (lf 1062926485121859596) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3506477) (lf 1071971072335282224) (lf 3506477) (lf 3506477))) (node (node (lf 31338296188951) (lf 918839887569453084) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548467) (lf 738675561106538518) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 882786896731209748) (lf 7047258181) (lf 7047258181)) (node (lf 3342681) (lf 9076861042636729712710) (lf 3342681) (lf 3342681))) (node (node (lf 810742502000967812) (lf 105565196288040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 1044926383417786406) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407344877742) (lf 96762929217568) (lf 131407344877742) (lf 131407344877742)) (lf 954852741669879836)))) (node (node (node (node (lf 548871) (lf 94568939094056) (lf 548871) (lf 548871)) (node (lf 31338833174565) (lf 138551887462440) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 130853696135216) (lf 48933703852103) (lf 48933703852103)) (node (lf 13724904574675183108148) (lf 108857557303328) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1155085) (lf 702645107438092312) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 954868686333313078) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 138004683096168) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 1107975676206186532) (lf 3211535) (lf 3211535))) (node (node (lf 117108257235077) (lf 963875883574804504) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 738675560569667598) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 8560081961807954444302) (lf 6241820749) (lf 6241820749)) (node (lf 3211577) (lf 8560181064089500958776) (lf 3211577) (lf 3211577))) (node (node (lf 1269899) (lf 123155905839134) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 90170355646496) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 8560027923010472411158) (lf 7047274535) (lf 7047274535)) (lf 3309941))) (node (node (node (lf 1089541) (lf 878297596391964716) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 900825490133680172) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 130854233006136) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023543) (lf 1108015258624950304) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 864778000074522648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 123158994092108) (lf 105564995961004) (lf 105564995961004)) (node (lf 9003002017000365523092) (lf 1107962482066194444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359007) (lf 1071964474594328614) (lf 3359007) (lf 3359007))) (node (node (lf 84022336846697872777953286) (lf 138553498730520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1130533258372415502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340830) (lf 747678904554356756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 18144022421519) (lf 1008906382692761630) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 15973179424) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 8560172038198548529174) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212852977692))) (node (node (node (lf 13221798021) (lf 105565197197364) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1008905284254859310) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1098986071620747332) (lf 130305886871693) (lf 130305886871693)) (node (lf 16510779576) (lf 8560081973902582349860) (lf 16510779576) (lf 16510779576))) (node (node (lf 1712269) (lf 6641602569237720039448) (lf 1712269) (lf 1712269)) (node (lf 64324987297813) (lf 138553499123784) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 8707691942095406694412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162407) (lf 882802289893998640) (lf 3162407) (lf 3162407))) (node (node (lf 118208171532423) (lf 7527046286976412385308) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 936833944576983060) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925351) (lf 9076536755975767752724) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 8707800060372300988486) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 783720896249823272) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 792724804284579878) (lf 1614019) (lf 1614019)) (node (lf 139104127393965) (lf 891802890870751264) (lf 139104127393965) (lf 139104127393965)) (lf 123158389784600))) (node (node (node (lf 13355901063) (lf 15033958563) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 900825490670551092) (lf 25841409253391) (lf 25841409253391)) (node (lf 183623811121166) (lf 1062963871671484496) (lf 183623811121166) (lf 183623811121166)) (node (lf 3219847) (lf 7674737337554715590692) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 1008901984243531800) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1130511268005314572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558296054108602394) (lf 1071939184215900174) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3440943) (lf 1098975073886994480) (lf 3440943) (lf 3440943))) (node (node (lf 48930482233365) (lf 138551351279644) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549)) (node (lf 3473755) (lf 1071984268622495824) (lf 3473755) (lf 3473755))) (node (node (lf 8412526040113556504708) (lf 123157382332456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 130853025046566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893009) (lf 1107982273275625504) (lf 893009) (lf 893009)) (lf 123156242333724)))) (node (node (node (node (lf 1204357) (lf 12886237224) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 963886874261880872) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 1130538758212337712) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104664576181) (lf 1107994367903711264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887797112474035109892) (lf 864776900562878488) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959783715618958) (lf 7527172402059630149686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 138004683128940) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 1108016361223667748) (lf 3195157) (lf 3195157))) (node (node (lf 6641530511650192507012) (lf 7896107267041817853976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 1130500273023090702) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 882783598196326414) (lf 15101305037) (lf 15101305037)) (node (lf 3391803) (lf 1044936275599753272) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 7895981169550786134046) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 138000520839200) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 1071947980845924374) (lf 16040927463) (lf 16040927463)) (lf 3342711))) (node (node (node (lf 2483200005) (lf 918841537910636588) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 123158188621868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (node (lf 16577880279) (lf 6789149506826970382372) (lf 16577880279) (lf 16577880279))) (node (node (lf 10671480971) (lf 1008893188150378520) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 138552693751892) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 7674584201973245181964) (lf 65426915254343) (lf 65426915254343)) (node (lf 3490079) (lf 1044926379995103270) (lf 3490079) (lf 3490079))) (node (node (lf 87421443301523) (lf 1008893188418813980) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772715033) (lf 1130485979774369812) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709958095056) (lf 130851816079380) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 1044942872669519940) (lf 3260743) (lf 3260743))) (node (node (lf 855771350710796430) (lf 123158188507166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864796144030826654) (lf 747687708499165220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040960235) (lf 9076689879462610255894) (lf 16040960235) (lf 16040960235)) (lf 89620398538776))) (node (node (node (lf 4764852231) (lf 963869287243235380) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 918839888777412654) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 108862053744710) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072827) (lf 9076590807967389319204) (lf 2072827) (lf 2072827))) (node (node (lf 1204243) (lf 7527046284777389129752) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 138553499156556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 8560172032700990390284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309863) (lf 9002893910262034235440) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551489900690) (lf 7379481341585722294300) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 1044920335634071572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990891) (lf 1071953478269927444) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 1062958370959065158) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 123156845396008) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (node (lf 1135037413930401964) (lf 130852889853984) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 878296495806578716))) (node (node (node (lf 13490135175) (lf 918844288233209928) (lf 13490135175) (lf 13490135175)) (node (lf 11142049619144025096206) (lf 138551351476276) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 663629) (lf 1098992668690514000) (lf 663629) (lf 663629)) (node (lf 3318163) (lf 1071965573971755044) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 7527082313574408159256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 1130517865075179532) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 6125057700878335901710) (lf 2056413) (lf 2056413)) (node (lf 3211569) (lf 1071986465498300464) (lf 3211569) (lf 3211569))) (node (node (lf 10330573015638421454868) (lf 1008916278163341340) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1466539) (lf 1130512368188047382) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 1071984264595963924) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 130857453813848) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553314) (lf 918834384642424872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839052807) (lf 1130504673351368752) (lf 5839052807) (lf 5839052807)) (node (lf 860209) (lf 1044936275599491104) (lf 860209) (lf 860209)) (lf 774708756708950046)))) (node (node (node (node (lf 1204359) (lf 109964249595944) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 138552827101224) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512069) (lf 1130512370469748792) (lf 13490512069) (lf 13490512069)) (node (lf 16443547861) (lf 127550328864800) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758472331) (lf 7895909108658213191704) (lf 13758472331) (lf 13758472331)) (node (lf 3288719405) (lf 138553498976310) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 1130538762238869612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326231) (lf 8560081975002093977638) (lf 3326231) (lf 3326231))) (node (node (lf 7822230220957683957892) (lf 7896125281440327368728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 1130512367651176462) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353237) (lf 8560181040999756775438) (lf 16980353237) (lf 16980353237)) (node (lf 3522875) (lf 1071986466035171384) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 864786796570329118) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 138001863180320) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 9002803823975835500566) (lf 16577847527) (lf 16577847527)) (lf 3416479))) (node (node (node (lf 1220741) (lf 105564794544174) (lf 1220741) (lf 1220741)) (node (lf 59926672416805) (lf 1008916279237083180) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 107762542116932) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577650871) (lf 8560036937906308562980) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745353871) (lf 105563317141528) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 7822338331533634011208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 1071946880663191564) (lf 65426781003799) (lf 65426781003799)) (node (lf 3244321) (lf 7231952435987167510576) (lf 3244321) (lf 3244321))) (node (node (lf 100615985504407) (lf 900805692213231644) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445192728) (lf 1130494775867523092) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 942181) (lf 6493992585651732906004) (lf 942181) (lf 942181)) (node (lf 3391821) (lf 8707908145663846449220) (lf 3391821) (lf 3391821))) (node (node (lf 8191210140077751713934) (lf 7896107270340352737310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 891802890870751259) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224444023324234301610) (lf 130851950755862) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 105564056256536))) (node (node (node (lf 1171591) (lf 954863187500105782) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 7527172397661583638574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 1062958374113345606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1139548161054703804) (lf 8707691955289546227748) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10134659219) (lf 1135001674298261528) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1130484879725854732) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972287513) (lf 8560181039900245147660) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375405) (lf 1071965574777061424) (lf 3375405) (lf 3375405))) (node (node (lf 1253401) (lf 1008905283046899740) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 138004682407956) (lf 516139) (lf 516139)) (node (lf 8929278100447367282850) (lf 8560117993903508357140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178841) (lf 9003056051943247773766) (lf 3178841) (lf 3178841))) (node (node (lf 88255274414891845003001860) (lf 900815587817930792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 936839992360697894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407344877742) (lf 130853024088096) (lf 131407344877742) (lf 131407344877742)) (lf 105564056289308))) (node (node (node (lf 1646745) (lf 954875284275494988) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 1008916279773954100) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 138004279394392) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 8560226089090658467876) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 7379517368183718068248) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 1130531059214909452) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 7305649321597894688782) (lf 2056415) (lf 2056415)) (node (lf 3424565) (lf 7674728341350577111096) (lf 3424565) (lf 3424565))) (node (node (lf 12416393367) (lf 7896161312436369653788) (lf 12416393367) (lf 12416393367)) (node (lf 2056363) (lf 137998776336406) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 891795194289324054) (lf 15906676933) (lf 15906676933)) (node (lf 3309929) (lf 1099008059235991640) (lf 3309929) (lf 3309929))) (node (node (lf 100617059360903) (lf 116561118134312) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 1130512369932877872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986913395) (lf 936856480001851424) (lf 7986913395) (lf 7986913395)) (lf 819744752982736926))))) (node (node (node (node (node (lf 90117) (lf 954852741804097566) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 954873077803057192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1044931880975925296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1675403390463279188) (lf 1098986069003108384) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 13624254603) (lf 16913268899) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 138553498959924) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 1062977065811017832) (lf 16309199059) (lf 16309199059)) (node (lf 3260685) (lf 1044925280483475492) (lf 3260685) (lf 3260685))) (node (node (lf 99516339658901) (lf 900825488791502872) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 698140415144149006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1071946880797409294) (lf 2056395) (lf 2056395)) (node (lf 3424567) (lf 9076680890955053170744) (lf 3424567) (lf 3424567))) (node (node (lf 1286299) (lf 105563719794718) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 138004682424342) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 7305649325995941199894) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1108016366055506028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 15033720872) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 1008905284120641580) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 1130531062167699512) (lf 14027399365) (lf 14027399365)) (node (lf 139104664330421) (lf 1099005860212703264) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11611119757) (lf 6420178589958019465240) (lf 11611119757) (lf 11611119757)) (node (lf 11879702701) (lf 138551888445512) (lf 11879702701) (lf 11879702701)) (node (lf 990909030104334484) (lf 738667307118886924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3473693) (lf 882796792335859750) (lf 3473693) (lf 3473693))) (node (node (lf 47830836387863) (lf 1135023664531144728) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 1044920335231418382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 675621313871790100) (lf 15101321431) (lf 15101321431)) (node (lf 3227973) (lf 8707755023276515573828) (lf 3227973) (lf 3227973))) (node (node (lf 990895282651873420) (lf 1008905283181117470) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516127) (lf 127553751547936) (lf 516127) (lf 516127)) (node (lf 15503777959) (lf 8707691947592964833302) (lf 15503777959) (lf 15503777959)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 123158389964846) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1008923975818592300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 1130533261996294212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443580601) (lf 7305703376888051138596) (lf 16443580601) (lf 16443580601))) (node (node (lf 1712271) (lf 123155503185944) (lf 1712271) (lf 1712271)) (node (lf 31339638464533) (lf 1008922878185996360) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 8560081960708442816524) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260709) (lf 8707691961886615994416) (lf 3260709) (lf 3260709))) (node (node (lf 100615985488019) (lf 6715389547731715719196) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 1130511268542185492) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 8560027921910960783380) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 1108016363371151428) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 7896161313535881281566) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 1044925283906158628) (lf 1597507) (lf 1597507)) (node (lf 139104127639725) (lf 747687700647411744) (lf 139104127639725) (lf 139104127639725)) (lf 954870333587488792))) (node (node (node (lf 11208351879) (lf 116561118781524) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1008922876441165870) (lf 1433647) (lf 1433647)) (node (lf 183623811153990) (lf 138002668650576) (lf 183623811153990) (lf 183623811153990)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 792718755963994124) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 9076861010750892507148) (lf 761939) (lf 761939)) (node (lf 3522861) (lf 1044931877553242160) (lf 3522861) (lf 3522861))) (node (node (lf 48930482233367) (lf 954868684588482588) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548459) (lf 747682760361295894) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 1108016363505369158) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631049378) (lf 900818886352863272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 1130531060959739942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 893033) (lf 1044931877552914464) (lf 893033) (lf 893033)) (lf 954870333855924252)))) (node (node (node (node (lf 155659) (lf 107213926793256) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 954875276826345512) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 138004682637360) (lf 57729796874311) (lf 57729796874311)) (node (lf 1675403389523623988) (lf 1044943972181000224) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 24740957888523) (lf 6346382606463792283672) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 963875885588070454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8929188018558074372242) (lf 1130537662458789992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3244303) (lf 1071984265669705764) (lf 3244303) (lf 3244303))) (node (node (lf 117110136316053) (lf 123158188458008) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 1130493675953225742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 8560117990604973473806) (lf 6241820701) (lf 6241820701)) (node (lf 3277113) (lf 8707755016679445807160) (lf 3277113) (lf 3277113))) (node (node (lf 1286173) (lf 6420241643651337650206) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 91269867290656) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 8707601875600417259542) (lf 7986798663) (lf 7986798663)) (lf 3162487))) (node (node (node (lf 1409392645) (lf 900814494413422636) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 918839888643194924) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 138004682702904) (lf 630859) (lf 630859)) (node (lf 7986896951) (lf 135255903092768) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 7379409281792660979736) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 138552156880972) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 6125057699778824273932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408159) (lf 891803991590617126) (lf 3408159) (lf 3408159))) (node (node (lf 84023517438318590189256710) (lf 6346391615862070296604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 130852286742542) (lf 1515577) (lf 1515577)) (node (lf 123709958095056) (lf 828743699054985236) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162439) (lf 8707800059272789360708) (lf 3162439) (lf 3162439))) (node (node (lf 10551816850933027127318) (lf 900825489194156062) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819292335) (lf 16846274592) (lf 12819292335) (lf 12819292335)) (node (lf 15638257865) (lf 8707745990788493377558) (lf 15638257865) (lf 15638257865)) (lf 109962102112323))) (node (node (node (lf 1105927) (lf 900818892459933748) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 7379517380278345973806) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1130537660042870852) (lf 130306155323589) (lf 130306155323589)) (node (lf 135256306679992) (lf 8707655926492527198244) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14027202701) (lf 6715389545532692463640) (lf 14027202701) (lf 14027202701)) (node (lf 93089501971846011145191444) (lf 1008922878454431820) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 7305793435686459179020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211559) (lf 8560172052492199690288) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 7895981168451274506268) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 1130517865612050452) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 6494001592850987663380) (lf 1990887) (lf 1990887)) (node (lf 3539279) (lf 1071971073811677254) (lf 3539279) (lf 3539279))) (node (node (lf 1400995) (lf 810742494416699432) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1130500274633703462) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598604) (lf 936838887815544864) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 734173611149213724))) (node (node (node (lf 13356032135) (lf 15033983168) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 954868686199095348) (lf 34637770711055) (lf 34637770711055)) (node (lf 183623408467982) (lf 1130533262801600592) (lf 183623408467982) (lf 183623408467982)) (node (lf 3260675) (lf 891802892078989348) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 1135002773809905688) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 891797947766325260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 738668406630514702) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 1107982273275953200) (lf 3457327) (lf 3457327))) (node (node (lf 48932092846101) (lf 7527172387765978988572) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 882790749182656534) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 1071971070456234004) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 1071986467645784144) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 138550545121320) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 138004682555430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892977) (lf 882806686598234144) (lf 892977) (lf 892977)) (lf 123158389817372)))) (node (node (node (node (lf 1335429) (lf 13087801384) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 123159530078248) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 882806692436803640) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980549861) (lf 114355115524128) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797121270128132100) (lf 7379400274593406222360) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 7896107283534492270646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1099008061853302892) (lf 64327403610133) (lf 64327403610133)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077))) (node (node (lf 7822122132367603810436) (lf 1008916277894905880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 882790748645785614) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 8560172033800502018062) (lf 16980386013) (lf 16980386013)) (node (lf 3440955) (lf 1062950674377670712) (lf 3440955) (lf 3440955))) (node (node (lf 85835946946058649289785356) (lf 1008900885134540830) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 101165472088096) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 7305703369191469744150) (lf 16577798375) (lf 16577798375)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 954857689941966892) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 138551351410732) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 1130512371275055172) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880247) (lf 7305658340891777351716) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 1134993977716752408) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 123159665180758) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 738667310608580620) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522847) (lf 130853024497702) (lf 3522847) (lf 3522847))) (node (node (lf 100615582834835) (lf 774704900767809564) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638497305) (lf 85222083526676) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101313232) (lf 1098959680723746836) (lf 15101313232) (lf 15101313232)) (node (lf 3293511) (lf 1062957271447437380) (lf 3293511) (lf 3293511))) (node (node (lf 999886538786652302) (lf 138551351296030) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691389105) (lf 792723704772952100) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906726091) (lf 936831191771381782) (lf 15906726091) (lf 15906726091)) (lf 107212584583192))) (node (node (node (lf 2617434119) (lf 123157383241780) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 954868685796442158) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 138001997561926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056435) (lf 7305739405685070168100) (lf 2056435) (lf 2056435))) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1135024768069320788) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 8707745985290935238668) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326247) (lf 891809489148756016) (lf 3326247) (lf 3326247))) (node (node (lf 7896026202252887867526) (lf 1008901984511967260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 1130531059751780372) (lf 499763) (lf 499763)) (node (lf 1925315) (lf 9002803822876323872788) (lf 1925315) (lf 1925315)) (node (lf 3473749) (lf 130855171981382) (lf 3473749) (lf 3473749))) (node (node (lf 29140078338053) (lf 138550008184872) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 1130511269750145062) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298226494919463764140) (lf 1107975676205760544) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 783715955829489692))) (node (node (node (lf 1253509) (lf 963880282359513160) (lf 1253509) (lf 1253509)) (node (lf 11142112670088899674126) (lf 7527172400960118521908) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 663625) (lf 1130537660848177232) (lf 663625) (lf 663625)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840614172431630340) (lf 7896017195049270280216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 85221547114508) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 6493992582353198022670) (lf 1810587) (lf 1810587)) (node (lf 3244337) (lf 9076861030542101807152) (lf 3244337) (lf 3244337))) (node (node (lf 84628054252200188107210772) (lf 1135017067729715228) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466523) (lf 936833944711200790) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 9076843000750429503508) (lf 15638241477) (lf 15638241477)) (node (lf 3178857) (lf 1099005860212703320) (lf 3178857) (lf 3178857))) (node (node (lf 88859811084653856798556166) (lf 123157516566568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 882802294390292528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047094321) (lf 130854232195104) (lf 7047094321) (lf 7047094321)) (lf 878296495940796446)))) (node (node (node (node (lf 1335431) (lf 112163272884264) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 16913268776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107132035271) (lf 936849887965347896) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547829) (lf 129749620555808) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093899) (lf 1008892088638734360) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 918844288031883336) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726246480931749908) (lf 138005085798516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3424537) (lf 1071953479477887014) (lf 3424537) (lf 3424537))) (node (node (lf 7822230220957885309060) (lf 1008918476918194200) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322647) (lf 936833944174329870) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 1044913185855569934) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 7379481342685233922078) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 108862053597216) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 9076590800270807924758) (lf 16040911047) (lf 16040911047)) (lf 3359103))) (node (node (node (lf 1351813) (lf 900815593925050414) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 1135017068803457068) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 138001863344196) (lf 44535388872717) (lf 44535388872717)) (node (lf 1112522164304265398) (lf 8707610890496253411364) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 783713206178758790) (lf 900803493189976088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 7896125307828606435400) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 6789194529629104635916) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277089) (lf 7305739412282139934768) (lf 3277089) (lf 3277089))) (node (node (lf 118208171548823) (lf 918820090991149084) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423310975000) (lf 792718756500865044) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 827459) (lf 6789140490831622602772) (lf 827459) (lf 827459)) (node (lf 3440973) (lf 1071984267817189444) (lf 3440973) (lf 3440973))) (node (node (lf 18144022470681) (lf 1008916278297559070) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624304824) (lf 891802896575283236) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 1071984264730181654) (lf 1941613) (lf 1941613)) (lf 107215269855256))) (node (node (node (lf 1237127) (lf 123157517459510) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 7896107279136445759534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1130533262130511942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1139548161054572732) (lf 1071957877390245924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013707411) (lf 6641611576436974796824) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 85221546655756) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854937160) (lf 8707754992490189996044) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3391789) (lf 9002902917461288992816) (lf 3391789) (lf 3391789))) (node (node (lf 18143619768341) (lf 7379517370382741323804) (lf 18143619768341) (lf 18143619768341)) (node (lf 417835) (lf 1130537656821645332) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 1071957876316504084) (lf 1876069) (lf 1876069)) (node (lf 3211609) (lf 9076843028238220197958) (lf 3211609) (lf 3211609))) (node (node (lf 88255274414894044026257412) (lf 918829986595848232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1130517866820010022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407344877742) (lf 1107976775717404704) (lf 131407344877742) (lf 131407344877742)) (lf 107215269888028))) (node (node (node (lf 109961364422788) (lf 123158993854540) (lf 109961364422788) (lf 109961364422788)) (node (lf 105015240155303) (lf 1135017069340327988) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206729) (lf 129752774836312) (lf 15101206729) (lf 15101206729)) (node (lf 3547567) (lf 8707800041680603316260) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 7527091320773662916632) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 1062934733606715404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 7674584203072756809742) (lf 1826971) (lf 1826971)) (node (lf 3473717) (lf 882806687940509752) (lf 3473717) (lf 3473717))) (node (node (lf 12416393365) (lf 1008922875233206300) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150015983770) (lf 1044920335768289302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676901) (lf 82469277925398) (lf 15906676901) (lf 15906676901)) (node (lf 3342697) (lf 1108015258624950360) (lf 3342697) (lf 3342697))) (node (node (lf 127005875364007) (lf 117660629778472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 936845489918836784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577896691) (lf 107758045659168) (lf 16577896691) (lf 16577896691)) (lf 105564056305694))))) (node (node (node (node (node (lf 155653) (lf 963859941058854942) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 963880277192015912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130531061630828592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675403390463279156) (lf 1107993268392067104) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11476787339) (lf 16913268931) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 900825490804768822) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 1062939679261392932) (lf 3293453) (lf 3293453))) (node (node (lf 117108525703317) (lf 918839887301017624) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 85221680873486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 9002749776382260445198) (lf 1663131) (lf 1663131)) (node (lf 3473719) (lf 7674737348549831868472) (lf 3473719) (lf 3473719))) (node (node (lf 1302683) (lf 900806791724859422) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1130537656955863062) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 7674584207470803320854) (lf 7986815079) (lf 7986815079)) (node (lf 3195253) (lf 9076897092324469669996) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1597587) (lf 15033983016) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7379517379178834346028) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1062950677531951160) (lf 15638012101) (lf 15638012101)) (node (lf 134705544077493) (lf 1108013059601661984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13758603405) (lf 6641539518842936737816) (lf 13758603405) (lf 13758603405)) (node (lf 12953460911) (lf 954875284074168396) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364884) (lf 792710503452639244) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3490077) (lf 8560172046994641551398) (lf 3490077) (lf 3490077))) (node (node (lf 47832447000599) (lf 1008923974476415000) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 1130531059349127182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 1071939184618553364) (lf 15101321375) (lf 15101321375)) (node (lf 3260741) (lf 1071965576119238724) (lf 3260741) (lf 3260741))) (node (node (lf 8117414155484147122316) (lf 7379517371482252951582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 138004279394336) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 1071957876450721814) (lf 1908841) (lf 1908841)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 138550143377454) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 138553498894380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 130855038312516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16510779624) (lf 7674638258362913259556) (lf 16510779624) (lf 16510779624))) (node (node (lf 14027202703) (lf 138548665974808) (lf 14027202703) (lf 14027202703)) (node (lf 64325255864357) (lf 1135023667752370248) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 9002803818478277361676) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309861) (lf 7305793455477668479024) (lf 3309861) (lf 3309861))) (node (node (lf 118208171532435) (lf 864785696924467228) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 891797948303196180) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 8707601874500905631764) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 936857580050448454) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 1008922875367424030) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1062939682415673380) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 792723697592205344) (lf 139104127590605) (lf 139104127590605)) (lf 963859940656201752))) (node (node (node (lf 13355835527) (lf 117660630409302) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 138553498910766) (lf 26941189349415) (lf 26941189349415)) (node (lf 1504246260973486094) (lf 1044949473161969744) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 3187075) (lf 8707745998485074772004) (lf 3187075) (lf 3187075))) (node (node (lf 15944596496403) (lf 7822203197156533583896) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 1130500272888872972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 6051198666989325418510) (lf 761931) (lf 761931)) (node (lf 3359023) (lf 1062946276331159600) (lf 3359023) (lf 3359023))) (node (node (lf 48932092846103) (lf 963875883843239964) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 792718756635082774) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 1071964473386369044) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 1044949469739286608) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 918833285130780712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 1062940781927301158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726417) (lf 1062946276330831904) (lf 7315726417) (lf 7315726417)) (lf 963859940924637212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450738216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 123158993141800) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333745223) (lf 1130537658700693552) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980549875) (lf 1062958370958917664) (lf 16980549875) (lf 16980549875))) (node (node (lf 42334217805837) (lf 6420169582758764707864) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 123158188703798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 1130538761970434152) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 1071986464692994084) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 138551351246872) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 747682759824424974) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 1071957875913850894) (lf 6241755165) (lf 6241755165)) (node (lf 3309881) (lf 1071965575313932344) (lf 3309881) (lf 3309881))) (node (node (lf 18143888187405) (lf 864785697058684958) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 137999849668640) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 1071946881334280214) (lf 7986798631) (lf 7986798631)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 900827139401121836) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 954868685662224428) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1130537659237564472) (lf 15772262603) (lf 15772262603)) (node (lf 7986667575) (lf 1108019656671526944) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154370575) (lf 7822131139562495524888) (lf 3154370575) (lf 3154370575)) (node (lf 3691421747) (lf 963886881375436884) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 6789140486433576091660) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 8560181054193896308774) (lf 3440927) (lf 3440927))) (node (node (lf 84023517546404981246148614) (lf 6420178592157042720796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 138004682358798) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709958095056) (lf 882786895388737556) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 1071971073677459524) (lf 3211591) (lf 3211591))) (node (node (lf 10551816850933027127310) (lf 918839887703670814) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819292319) (lf 135250333057056) (lf 12819292319) (lf 12819292319)) (node (lf 15638241481) (lf 891795195497594902) (lf 15638241481) (lf 15638241481)) (lf 734172511369134104))) (node (node (node (lf 1543626759) (lf 918833290969448500) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 1008906383766503470) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 936857584546742342) (lf 130306155323533) (lf 130306155323533)) (node (lf 16510681272) (lf 1071953479343669284) (lf 16510681272) (lf 16510681272))) (node (node (lf 1712305) (lf 864785696656031768) (lf 1712305) (lf 1712305)) (node (lf 93091568025198314593337380) (lf 1135023668020805708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 7674728317161321299980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 8707746005082144538672) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 1008900885000323100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 85222083985428) (lf 12416622745) (lf 12416622745)) (node (lf 1892547) (lf 1071947980711706644) (lf 1892547) (lf 1892547)) (node (lf 3375445) (lf 9002947965552190685254) (lf 3375445) (lf 3375445))) (node (node (lf 1466531) (lf 105564659351592) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 828753601303609382) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 1044925280483049504) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 89620666974236))) (node (node (node (lf 1253511) (lf 16913006755) (lf 1253511) (lf 1253511)) (node (lf 91276186993368266130636814) (lf 963875885453852724) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 130855843618896) (lf 1712209) (lf 1712209)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 864790094702608408) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1130512367516958732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 130851413426190) (lf 1810643) (lf 1810643)) (node (lf 3506479) (lf 8707908134668730171440) (lf 3506479) (lf 3506479))) (node (node (lf 48932092911641) (lf 7822320292945868685340) (lf 48932092911641) (lf 48932092911641)) (node (lf 1564827) (lf 1130511268676403222) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 1044916484390453268) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 9076861048134287851600) (lf 3539291) (lf 3539291))) (node (node (lf 30239724216359) (lf 105565330522152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1130537658029604902) (lf 1630279) (lf 1630279)) (node (lf 7315529777) (lf 891813885987192864) (lf 7315529777) (lf 7315529777)) (lf 89620801191966)))) (node (node (node (node (lf 1597573) (lf 109962102112296) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 138552692867112) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333810761) (lf 1130511270958104632) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980549845) (lf 130855843004448) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537246859) (lf 7526974227183351070744) (lf 10537246859) (lf 10537246859)) (node (lf 1450033) (lf 1008916279908171830) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162391) (lf 7231916401692590342182) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957885309074) (lf 1135017067461279768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 1130511268139532302) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1071964472983715854) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 130854232457272) (lf 3473723) (lf 3473723))) (node (node (lf 85837127663781805736280084) (lf 1135001674700914718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 138001057775648) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 792716003695263766) (lf 15638257863) (lf 15638257863)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 123156846370860) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 936856485035114564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671480967) (lf 774702701744554008) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 138552827969622) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 8560027917512914272268) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178785) (lf 9003074048749571244070) (lf 3178785) (lf 3178785))) (node (node (lf 118207768879251) (lf 783712100156768284) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 738675560972320788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101296848) (lf 1107966880112705556) (lf 15101296848) (lf 15101296848)) (node (lf 3375433) (lf 130855037763652) (lf 3375433) (lf 3375433))) (node (node (lf 999903581552459926) (lf 7527172388865490616350) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557171377) (lf 828752501791981604) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726059) (lf 1044917583902081046) (lf 15906726059) (lf 15906726059)) (lf 878296495538143256))) (node (node (node (lf 4764917767) (lf 123158390014004) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 123158188638254) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1044943975603830854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056427) (lf 7674674287159932289060) (lf 2056427) (lf 2056427))) (node (node (lf 3422724115) (lf 7895981166252251250712) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 138553499238486) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106603545) (lf 1071964472849498124) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408169) (lf 8560181059691454447664) (lf 3408169) (lf 3408169))) (node (node (lf 7896026205551489900678) (lf 864790094971043868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 1062934734143586324) (lf 499755) (lf 499755)) (node (lf 1925283) (lf 7305739396888977145876) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 8707908146763358076998) (lf 3424599) (lf 3424599))) (node (node (lf 88253503491431971867082756) (lf 819750793317302312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 891803996086911014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135037413527748780) (lf 792724797103849504) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 878297595318222876))) (node (node (node (lf 1646725) (lf 963880284506996808) (lf 1646725) (lf 1646725)) (node (lf 11142112670088899641358) (lf 7822320306140008218676) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 1130538760359821392) (lf 5436448841) (lf 5436448841)) (node (lf 3449251) (lf 9076689887159191650340) (lf 3449251) (lf 3449251))) (node (node (lf 86321931657363) (lf 1008905282778464280) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 137998105247756) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 6789140487533087719438) (lf 1827027) (lf 1827027)) (node (lf 3375413) (lf 1099009162774216752) (lf 3375413) (lf 3375413))) (node (node (lf 10268893333) (lf 1008918477186629660) (lf 10268893333) (lf 10268893333)) (node (lf 2056371) (lf 1130517865746268182) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 9076861015148939018260) (lf 15638241445) (lf 15638241445)) (node (lf 3211625) (lf 1108013059601662040) (lf 3211625) (lf 3211625))) (node (node (lf 88859811120682653817520134) (lf 109964048269352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1130511270421233712) (lf 127008023060679) (lf 127008023060679)) (node (lf 663601) (lf 1107986671322202144) (lf 663601) (lf 663601)) (lf 783715955963707422)))) (node (node (node (node (lf 1597575) (lf 116559171977256) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227364) (lf 864786797509853228) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399367) (lf 1130517868027969592) (lf 14027399367) (lf 14027399367)) (node (lf 16443416757) (lf 15972630560) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537246853) (lf 1134992878205108248) (lf 10537246853) (lf 10537246853)) (node (lf 3288703017) (lf 954873085050912840) (lf 3288703017) (lf 3288703017)) (node (lf 134704470319301) (lf 135255903395958) (lf 134704470319301) (lf 134704470319301)) (node (lf 3375389) (lf 8560118003799113007142) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 1135019266484568088) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1130517865209397262) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 1071984264193310734) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 7895990176750040891422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516151) (lf 138001997414432) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 7674674279463350894614) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 1613957) (lf 900827139535339566) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 1008918478260371500) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1044942876092203076) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896681) (lf 1071947981785448484) (lf 16577896681) (lf 16577896681))) (node (node (lf 1171597) (lf 918817891967893528) (lf 1171597) (lf 1171597)) (node (lf 29140480991253) (lf 1008918480139419720) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 7231916387398939181068) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178789) (lf 7674674293757002055728) (lf 3178789) (lf 3178789))) (node (node (lf 100615582834823) (lf 123155771621404) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 1130500273425743892) (lf 106115288719541) (lf 106115288719541)) (node (lf 942187) (lf 7305649324896429572116) (lf 942187) (lf 942187)) (node (lf 3457357) (lf 1071986466840477764) (lf 3457357) (lf 3457357))) (node (node (lf 1297054836638056472) (lf 1135017067863932958) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 106115624304816) (lf 1130512369127571492) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315497005) (lf 9076843001849941131286) (lf 7315497005) (lf 7315497005)) (lf 900809545872900120))) (node (node (node (lf 1368199) (lf 123158390030390) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1008916279371300910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 130855172530246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1139548160517701820) (lf 7305793448880598712356) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161191059) (lf 6715398552731947221016) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 738675560435449868) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 936825694213242892) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3440941) (lf 9076689893756261417008) (lf 3440941) (lf 3440941))) (node (node (lf 31337759301653) (lf 1008906382558543900) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 1130538756333289492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315726437) (lf 9076626827968315326484) (lf 7315726437) (lf 7315726437)) (node (lf 3277145) (lf 1071986466974695494) (lf 3277145) (lf 3277145))) (node (node (lf 125906229502117) (lf 963865983540641832) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 91269867700262) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040935598) (lf 882802288551657504) (lf 16040935598) (lf 16040935598)) (lf 900809546141335580))) (node (node (node (lf 1006739467) (lf 123158994116684) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1008918478797242420) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 138004547862616) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 1071971071529975844) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 7896026202248525037592) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258007) (lf 130852286726156) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 738668410120208398) (lf 1728715) (lf 1728715)) (node (lf 3506485) (lf 8560172056890246201400) (lf 3506485) (lf 3506485))) (node (node (lf 101165338640532) (lf 138553498763292) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074925) (lf 1130531059885998102) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 130851950297110) (lf 16443547845) (lf 16443547845)) (node (lf 3244397) (lf 135255903092824) (lf 3244397) (lf 3244397))) (node (node (lf 819750800901554310) (lf 15033958440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 1130517867491098672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662515) (lf 1044942872669356064) (lf 16443662515) (lf 16443662515)) (lf 900809546275553310))))) (node (node (node (node (node (lf 155655) (lf 123158389833758) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 123158724673576) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1062946279485440048) (lf 57729259987013) (lf 57729259987013)) (node (lf 1675403390463148084) (lf 936857579513495584) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 7453250302387237781643) (lf 5829873772398985314328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 918839889314283574) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 130857454231656) (lf 16309215443) (lf 16309215443)) (node (lf 3162383) (lf 130852890279972) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190661) (lf 954868684320047128) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 137998239006734) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956932425629850) (lf 9076536752677232869390) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178809) (lf 891813887195267128) (lf 3178809) (lf 3178809))) (node (node (lf 1269907) (lf 963857187447570462) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 1107970730551590934) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 738672808166719510) (lf 7047274567) (lf 7047274567)) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 783720904101576748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1008906383632285740) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1130533261190987832) (lf 15638077641) (lf 15638077641)) (node (lf 9298262528114529304756) (lf 130857722282016) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13758734477) (lf 6715326495137909162008) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 963882483328925772) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 1062926485121400844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522845) (lf 8707745999584586399782) (lf 3522845) (lf 3522845))) (node (node (lf 47832447049751) (lf 1135024764042788888) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1062934733740933134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038111) (lf 738671705165398036) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 936856480538820676) (lf 3293509) (lf 3293509))) (node (node (lf 1302559) (lf 7896026205547059920926) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 129752774836256) (lf 12953575599) (lf 12953575599)) (node (lf 7047028777) (lf 882787996242837526) (lf 7047028777) (lf 7047028777)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 7379508373079091216430) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 138004682801220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135256306679992) (lf 792723700276658212) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1450125) (lf 6420241640352802766872) (lf 1450125) (lf 1450125)) (node (lf 64325255864341) (lf 1008923977697640520) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 8560117989505461846028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326245) (lf 7674728336952530599984) (lf 3326245) (lf 3326245))) (node (node (lf 100615985488007) (lf 7379472334386467536924) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 1130512368053829652) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 1071946881200062484) (lf 1876131) (lf 1876131)) (node (lf 3440975) (lf 8560226107782356140102) (lf 3440975) (lf 3440975))) (node (node (lf 1351843) (lf 138553498779678) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 130852890828836) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 828752495148040224) (lf 139104127590573) (lf 139104127590573)) (lf 123156242300952))) (node (node (node (lf 11208417415) (lf 117660831973462) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 1008906384169156660) (lf 26941189316623) (lf 26941189316623)) (node (lf 183623811153934) (lf 1130531063778312272) (lf 183623811153934) (lf 183623811153934)) (node (lf 3195139) (lf 1071964474460110884) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 7895990173451506008088) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759972) (lf 882790748511567884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 6051207674188580175886) (lf 680011) (lf 680011)) (node (lf 3408175) (lf 130853695586352) (lf 3408175) (lf 3408175))) (node (node (lf 31338296188949) (lf 123158188490780) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056381) (lf 1130500273559961622) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 891794095985967124) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 1062963868517204048) (lf 3440987) (lf 3440987))) (node (node (lf 1026919682161262724) (lf 954862082686615592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 1130533259983028262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726385) (lf 130853695258656) (lf 7315726385) (lf 7315726385)) (lf 963877533110681628)))) (node (node (node (node (lf 1106053) (lf 107214061027368) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 138552155930664) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852101) (lf 1107982275759226928) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662517) (lf 130855171833888) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887652997285959254020) (lf 6715317487938654404632) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715651726) (lf 138551351492662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 130857722667116) (lf 64327403610181) (lf 64327403610181)) (node (lf 3178773) (lf 9076861023945032040484) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 7822320290746845429784) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 792718756098211854) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 7305793436785970806798) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 8707800052675719594040) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 7379472335485979164702) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 96767425511456) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 9076536757075279380502) (lf 6912794663) (lf 6912794663)) (lf 3309943))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 963875884916981804) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 1130538758749208632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13798700558169410289718) (lf 6494001601647080685604) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9961448981879698046982) (lf 7895918115857467949080) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 123159530963028) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 7305649320498383061004) (lf 65426915254355) (lf 65426915254355)) (node (lf 3473695) (lf 1071965574105972774) (lf 3473695) (lf 3473695))) (node (node (lf 84023517546408279848181766) (lf 7379409283991684235292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 698140415546802196) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101313244) (lf 81369766297620) (lf 15101313244) (lf 15101313244)) (node (lf 3227975) (lf 9002947964452679057476) (lf 3227975) (lf 3227975))) (node (node (lf 10551816850382935736334) (lf 954868684722700318) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 138005219033120) (lf 12819226783) (lf 12819226783)) (node (lf 128108541542600) (lf 8560181045397803286550) (lf 128108541542600) (lf 128108541542600)) (lf 734173610880778264))) (node (node (node (lf 2617368583) (lf 954862087988478004) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 900825490267897902) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 1130517868967493702) (lf 130306960629957) (lf 130306960629957)) (node (lf 16376463544) (lf 9002803831672416895012) (lf 16376463544) (lf 16376463544))) (node (node (lf 114361021612172) (lf 7379472332187444281368) (lf 114361021612172) (lf 114361021612172)) (node (lf 93091568025198314593337364) (lf 1008923977966075980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 882782498684698636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260711) (lf 1071964475265417264) (lf 3260711) (lf 3260711))) (node (node (lf 7895918115861830975622) (lf 1135001674566696988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 137998642118676) (lf 12953526425) (lf 12953526425)) (node (lf 1892515) (lf 9076545763175022510100) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 1044943972181147718) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 900814488306286632) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1130504672680280102) (lf 1728707) (lf 1728707)) (node (lf 1067481769849749676) (lf 1062939679260966944) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212853018652))) (node (node (node (lf 1646727) (lf 16913031360) (lf 1646727) (lf 1646727)) (node (lf 11142112670088899674150) (lf 123158188687412) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 5436448841) (lf 138004682899536) (lf 5436448841) (lf 5436448841)) (node (lf 3293443) (lf 8707755005684329529380) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 7379508360984463310872) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 936833944040112140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 1107963581577822222) (lf 1810635) (lf 1810635)) (node (lf 3522863) (lf 1071984266475012144) (lf 3522863) (lf 3522863))) (node (node (lf 10330428900450345598996) (lf 7896107269240841109532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056383) (lf 891797948437413910) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 130851816538132) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1062977062656868440) (lf 3318163) (lf 3318163))) (node (node (lf 30239321546759) (lf 900819985864507432) (lf 30239321546759) (lf 30239321546759)) (node (lf 5839069255) (lf 828759098861748272) (lf 5839069255) (lf 5839069255)) (node (lf 860241) (lf 101160975794208) (lf 860241) (lf 860241)) (lf 107212987236382)))) (node (node (node (node (lf 1138823) (lf 109955995164712) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 123159664312360) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098593321030) (lf 891813891691561016) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16980549813) (lf 1107999865461932064) (lf 16980549813) (lf 16980549813))) (node (node (lf 11610988683) (lf 7822122132363240767512) (lf 11610988683) (lf 11610988683)) (node (lf 26941189365801) (lf 1008918478931460150) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762089264516544363790356) (lf 1108015261108060268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 7822230218758660702340) (lf 7822338305145354944536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 891797947900542990) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 891790797451083790) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 1107986671322464312) (lf 3506491) (lf 3506491))) (node (node (lf 85837127663781805736280076) (lf 6715398556030482104350) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 107762541953056) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1071953478404145174) (lf 15638257831) (lf 15638257831)) (lf 3219847))) (node (node (node (lf 1155205) (lf 123158389948460) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 7896107278036934131756) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 1130517868833275972) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781943) (lf 747687704002871332) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 783709901133512728) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 16913268928) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 8707601870102859120652) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211553) (lf 9076861025044543668262) (lf 3211553) (lf 3211553))) (node (node (lf 87421443301511) (lf 105563585576988) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511025036863824265240) (lf 747682760227078164) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843877) (lf 6125057704176870785044) (lf 843877) (lf 843877)) (node (lf 3375437) (lf 1107993268392230980) (lf 3375437) (lf 3375437))) (node (node (lf 999903581552459918) (lf 7822320294045380313118) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 869299194305118384) (lf 882795697320525860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943819) (lf 1062931982679998486) (lf 16040943819) (lf 16040943819)) (lf 810737553325326360))) (node (node (node (lf 4765048839) (lf 105565331415094) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 138551351427118) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1130531063107223622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1139548161054703836) (lf 8560118002699601379364) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570207763) (lf 1008900884731887640) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 698136016963354636) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 891789697939456012) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 8707755012281399296048) (lf 3457321) (lf 3457321))) (node (node (lf 7896026205551422750854) (lf 7379508363183486566428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 130851816038420) (lf 516147) (lf 516147)) (node (lf 1990819) (lf 828743701202665492) (lf 1990819) (lf 1990819)) (node (lf 3490135) (lf 1071984267951407174) (lf 3490135) (lf 3490135))) (node (node (lf 88255274378863047984037892) (lf 105564793585704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1130512369261789222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040935654) (lf 1044926379994693664) (lf 16040935654) (lf 16040935654)) (lf 810737553593761820))) (node (node (node (lf 13490135173) (lf 123158725681224) (lf 13490135173) (lf 13490135173)) (node (lf 97318524510375) (lf 7896107282434980642868) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 127553751547992) (lf 14027432137) (lf 14027432137)) (node (lf 3482023) (lf 936838888352776228) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190675) (lf 1135006072344838168) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 1044920335097200652) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 7231862345302922264590) (lf 1827019) (lf 1827019)) (node (lf 3391797) (lf 7305793459875714990136) (lf 3391797) (lf 3391797))) (node (node (lf 101715094462613) (lf 1135019266753003548) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 85222218203158) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 828744798566613014) (lf 16443613413) (lf 16443613413)) (node (lf 3260777) (lf 130857722282072) (lf 3260777) (lf 3260777))) (node (node (lf 88859811120685952352403462) (lf 112163071557672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 891809493645049904) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1657384043480219696) (lf 891820483057057824) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 810737553727979550)))) (node (node (node (node (lf 1204363) (lf 116561319460904) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7379481350381815316524) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 138001058037816) (lf 15638012103) (lf 15638012103)) (node (lf 139104664461525) (lf 135247849783328) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11610988677) (lf 711652306692849688) (lf 11610988677) (lf 11610988677)) (node (lf 1369121227842879528) (lf 963880284305670216) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470204565) (lf 1130538762775740532) (lf 134704470204565) (lf 134704470204565)) (node (lf 3391773) (lf 1071957877524463654) (lf 3391773) (lf 3391773))) (node (node (lf 17044108140563) (lf 7896161310237346398232) (lf 17044108140563) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 85221681332238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 9076861011850404134926) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 891820484265033796) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 1008901984646184990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 114359611818016) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 828744800714293270) (lf 16577781959) (lf 16577781959)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 918829992434565166) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1008922876306948140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 1130531062973005892) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896633) (lf 6789194542823244169252) (lf 16577896633) (lf 16577896633))) (node (node (lf 11879440525) (lf 954846689523728408) (lf 11879440525) (lf 11879440525)) (node (lf 64324987412517) (lf 1135019269705793608) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617969311018801217558) (lf 7305703363693911605260) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3195173) (lf 828759094365454384) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879239) (lf 6420241642551826022428) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 1130504671472320532) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 7674584206371291693076) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 9003074065242245660740) (lf 3490125) (lf 3490125))) (node (node (lf 158331889238040) (lf 1008918477320847390) (lf 158331889238040) (lf 158331889238040)) (node (lf 106115624272048) (lf 936838892849070116) (lf 106115624272048) (lf 106115624272048)) (node (lf 13429720636300764741676) (lf 9003074039953478221846) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 918841536568459288))) (node (node (node (lf 1630343) (lf 109964250579016) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1135017068937674798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436432399) (lf 138004682817606) (lf 5436432399) (lf 5436432399)) (node (lf 9335178535360133824700) (lf 7674728330355460833316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161207443) (lf 864786796167675928) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 747682759690207244) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854838808) (lf 1044912086343942156) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3457325) (lf 936845485422542896) (lf 3457325) (lf 3457325))) (node (node (lf 48929945346069) (lf 900825489059938332) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 85222217744406) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 7305793440084505690132) (lf 7852597349) (lf 7852597349)) (node (lf 3293529) (lf 9003074066341757288518) (lf 3293529) (lf 3293529))) (node (node (lf 125905692565637) (lf 123156979630120) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 137999850078246) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040902830) (lf 891809487940616224) (lf 16040902830) (lf 16040902830)) (lf 918841536836894748))) (node (node (node (lf 9597722763) (lf 963886881576763476) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 1008922876843819060) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 16846274648) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 9002947946860493013028) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 1008906382290108440) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 138004682342412) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 8560027918612425900046) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 8707746009480191049784) (lf 3359031) (lf 3359031))) (node (node (lf 237595) (lf 774706000279437342) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 1062934734277804054) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 1107967979624333334) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 1071986469256396904) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652258) (lf 16913006632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 96767425839152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224480056519836713138) (lf 1062957271447273504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900827138461597726))))))
set_option maxRecDepth 524288 in
private def p27400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36145df8cfb036206a44dc50b58c721332859cd3f216305a46e5506382c6372a397c4ad0962418c0a940f1805e034c248818d01e11a2e02883c7096606a41f9812b0e5e002c3c6868b015d42be1e483e8a15b39dc855c16d1b9542a613c83f2a14f146c0cf50a589fa13dc26350a3870e0672850c0330922034c1ec812d213f1c7c34ac7950d29427617981f48a7711441f542478792010c12345378a7614e429b84bb20b20bdc847c733211e18ba84dd07504f240b284cd0750962425e39587950eb2137a816c1c52059425639084910f2e1d6c270509385be045213ec27d0cd941ae2a6854f004d09e68358732848f11441f3408584f2091c0428230a12312b41ff508f8ede1e3a846c1c9040519c63388726a11702040135089803e02a2816c58d2059421e2d885ce86270c4c1014fef82ee3fba842c69f0d55420e116837aa103066c08c507f8352372a83ed0731cf941ee0e2858f03e941e62cb9000a0ef098c05d5075878e162c25883f2a0e709fc33650719c8a09fc100506f8eae1cb2836c2df022d41360e2816105e60844094904d03e941ae3b786d0a0d313dc22950678aba16a2832c5990c7615442f05063862a3a0280cc3c50ad2123c1ec44cf8796106480c44cd899a13d4267506180d63f4a82fc5fb0afa156282ec49107b1416e82c905b02593e4e1e48f92a0af0bfc82b412b878e0fcc095905ba0961cc282cc58b09760fca193c59f00be0ff2192c32506d20c9a806c1c32019415e0e2904ea0ab071413381f3015e1b34829c78d0d154146007814ea09f162402981f487ef0f2c1fb504d8d9e412e3bf869685df01941fd42eb85de0d8417550498a4614b23a4c06b0e91411e09d852709950556082851b094905460aa801902a134be0e3804103c105768238d2f1bde05746bd5047a08e34ac0b28d20a08f05ac0af8d76a08b036408845d58a1e14b204dc01f01363e5a2e8c5d50a821742821c51108b91b7e3c186dea083067c06c8f968dc71c74371503f8b0e16a281ec22104e540ee2c081e8a07316c42ec4205875a0ebc102503787560c7a7cdc0d9029d075e0e1802d047a075a3d3c0d9022d14d60c28f9b0a0d14ce29a84eb0a651c663d3835d0e3a1c6281ac30520671e84381c7930e05068e0c181a28907120c2ff50318e5a1e5c3c2502f8396089c013502d85ea07d2815c3a7076d40a61e3805707e5409e36187878efe1e1a812c2af06f5408e1b2837704ad40860e4859d0ab1407e2ce805d0401407602c80ce8de71e34379501b8bbe1dca3a8c7930ea1406601e83e887af0f141eb4dd78f2a1caa6eacdd52032375c1038dcca03308541078dc29bab37146f1820b1ba9405e279850508a940560e181d6a0270f142b0841107ad404634086c0912f063444b500f82d21244490500d8586158c01881d8a017158420985a88e0f0cdc36487950e0d4026311865aa00f03640894f95875a3e52802c181073604840d5444783020e7c05681ac836b06140da444388861394223465d8ca2146430a865e8237147432e4115822a004408d40058016001421d80908783071c01d857f05ba079a1dfc3c106be0efa334c04707c9199e00686690ccd3f7e03490049f4b0a847d2469b8f261a6a004c00900023f7a802c3cb098a167c1ff50038aea16ba800c1c90622080a7ffc56303ad1e2e2cb82028cdb07242cb82008ccb1c1c38586650cda1e2c3bb8ffd8c5e14e42d44fe1801200047f04ffb856e0dea7fcc61d0c953fde15783209feb011c08b4ff38f2a1dca7f8c66d0eba13727f7c0d902a53fb63bf870a9fd70f240e38049004d1e2624684dc889f15e422783ea8d233fac2d44007800e000434846718ce21e22595cb2d1656141a7f5c6bf0ee93fa62c0804907cd3f9e3b787268d2303cc34884dc8d7f1e5c35f4fe588363f8e2ca8fda8d8f036c1bd4673808a0b8c08b427b8ce61b1a043c189010d09de13d827706f53f862b085a91f620f627efc4dd1f6e0f627eec77f0eb90fe61e583f89fb70f2c1fd4fd387963f4a232c4651fb319dc3574fd78af6173a7eac5b10bad3f4e2d183fa821f1684101410981b2053207ec10f01fa009a07cc0f90212009a0d0c51b03413efe7df88889fa30f2c1ff4fcf8796168c1ff4fcd83063efa7e5c1c90b4608127e4c38707793f1e2dd823e9f8b1c8c340c78d0d013ef61c483bc9f6b060c7de47438f3a1d0a349c77f0d251df63c6877c8d233ed43484fc3871e3f06328865c8eaf1e5c39047498b46080a33bc6770e911b6e3cc86da8eab1dc43ab46758cea1d527d7c1831f5d3efe28f8fbd870e068a7ddc7270ede1b127dcc4dd1f6f1c847dac7970eb53ece37c87930d413ebe2908fae9f631c843cb87749f5f0e540d14fad8cea1c0c1824fab8b32175a6e3c1d11b8d3ea62a585510bad3e9e29f85410bad3e961c283b69f470d243524fa186520dc41494f9f839607341bd4f9d844a097234fc7990d3d3e6e06f81b48def1e6437b44c188fe13027ccc2af044a0e2c1bd4f978346067c1c681169f2b061409c81b49f2715f41f446ef8d7a177e3ca86c88bbb17742a485de8cf719ec3774f9184e61e8c375c7830dd51b963ce86e49f1f03640134f8d830a06da7c5c48109491aa63ce86a89f131e94358c7710d611e6e3ce879a8d4b0e0c1db46798cf21a920d0c183020a06827c3c1830341) (q (ReplayFast.packedGroup 6 0x12cc1f987310efe1a5c29b8e45018233ec6e5868b0352098c09782f103f914de18c8587078e103425983f30e661dbc3bc81c9043221d4805903f004a39f472f85370b3a417c740431d9caa017473b80391cd20c642d28bbf01b20c74399876f0ef221d4722807b021e10a432580c7079215f424f900707d6147c7cb4875863210342c38219201640fc86390671cbe156c73f8e7b1cfa0f2424f85b11fea183c810431d80ba0c642068587078e0fcc83a84ad1d020c740a9420384060c36186837a8e171dcc3bb87950efe1cac38583f3095a054c17883388e1b063404843e99cee1c3471a83e91a7e39a47fe8d8502f221d27fec319081a161c1e384b307e61cac39887950efe1d6434b84dd217a124c17f90d490eb39a473b83e91a7e2efc43a8e810c7e39fc24990c51c8a031c6e585331962063449090a7113521d618c840d21311c361f48d3f063239a402e83131d0239dc20684b120ea1cc43bf86970e1a0bc418890bd1b091c3602e853b83923ff410143e99cd221d471a870d063239541088e77081a34fc1f48e7f05d60b1c03c89e287d30c642c38e77081a084484d8e8107d2419c73d853b21ba071418c85870d9e432c0f9453b863239dc206858720ce39ec6e58d3f1f62397c01e83c9177e123429d844f1962067c0c6853312790fa618c85871a7e39dc20682111f62397c2be803d07921ddc3bf875d00f2437c1f450dd8efe1d7427048759cd20c6472a8e77081a34fc2c383c7039201748728d8501a612cc43a83f31d021cc42d090dca1cb39a402e83191cee103408790e3a1323a02386c3191cee39543868e350422438629988c2a1bf123427050db818233ea386c3191caa103469f8587078e072402e870d1d02168486d8d8509660fcc39890dd8efe1a5c85e82f10405436e69f8e550e1a3a047dfc05d021d3ec6019900b1f624172386c319081a12c483a872d0e661cac3cb876f0f2a19fc3bc870d0eb213742468493092239fc72f857d079200f41f584311b963efc72280c7018232c467d802b031a01f40484fbf891a0c645df82190a760cec45c80ef1f7d40b6108902d2037406c2d4410f83920c740874875878e21d286cc3bf13e908160e482050361435e8628e448137147c04d431383920c4a3a7c7990e9d41761e2856120b9433e86783fea1ab3a0431f8e7ea1930f1c86450d380d63f3a82fc3190b52419c2af8e7b1cfe417c2d88e7ca197098c86547918b0a1e42868c3c507b1433e2cd8e7ca19b07140fa509d838a162484e40858b6a021229dc0430a75432e73e859920713ff62ce8e7c8a770f2418c8587207e419c2ad853b1cf51e463bd87911ff91d260e48748a19312cc1f9474986221d22863c55f207d0c4e2d08312a18b17c418c50c39f6240fa85ec0d302be04b2094c17b025113161e58069098a0ff2847c517094939e62ca83fa8633423c73c8595063210041fdc3cb00be0fea85dc5910b5d423e7348319080239e473b84051cbe15cc2d785911cf941f62b484950c111c1e17a870720591a1e3ca8686825300e403d400b801604a2387c79d0e1e0d7218cc31900be0c640258e791cd241f402d805d1b0a38d42c786410c8639dc7408e7f096641d42fc82ff211d42e60b1868aa0ff22ac83f88e0a16f034c0af8491006603ca84bc12507e541fe1d781b0a0fb39a41e3804b1caa016c02e80591b0a38d467d82f30b1e39dc0b284b307e61cc43bf869720fe04ba82dc56f210d21d625d82f720b51ed61e2875e8f1f0f1c85f43199cf20c643c5c3cb0b2a107c1fd462f83921d22301c639064912ae0ba807a863339e473483190c82190c73b8e811cfe12c42fc84ab1b0a05e483c8e3500ae41d439687970e421e14317807b084a397c2b4848f0c0518be014803d2032397a255c58b078e015482c87330ede1e3c31782f105fe38d40e4878a863339a472a90b7217216ac2128e771cbe0c6471a90ab1cbe39dc43a90bd1cee18f473f848f0a661384485875b077e1e5c0638721196200bc80c44a7894e13b425543199caa42ac0e48203063a3a04258858b06320bc41008875078e1d7c69f80d90072425c1f9805120fa33ec72280b3004e1ecc3dd829d1f4a1ed23afc491006613743ad875f0f2e1dbc390878f07b214e431750b99cd242dc43a8e551cee42ec71a807b007234fc0b590b90c7a42f685e8e80a137015c84d50bb9cee39a40e48597040601ec18e803d00723a0472f8d3f096212440b5890f1222120425184eb098d21d60ac81751cee21d471a90bd1d0201e485d50bd80ae426285dcd3f1caa18f42998e7f05d60b1c53c48759cee05641e381c90b2e080c100831d02660504740858b0962425c1f9805119f601e443a80730166009a85bce551cd20f1c6c280551cee059425990b71c6a163c17990baa16f42f47348d85216e39dc2598e5502ca16ac5df81c90406080485a83ab1182372c8608e4504fa33ec0d881a9115d430614e89091f4a235285fd09707e542f603c90b68d33034c248812d09ba1a6438d8760a16f361472a90b702ca39da85bcd851cd242dc71a8e5505e6163c02a83c71cee12cc85dc3f30e661cc43b7877f0da21a5c83d812f041a39146e580c1035233ea85ccd3f1caa39fc17582c711dd42de2cb81c9040639a485a8d851cee12cc2cb81c9040608041d590b704fa0efc54f50b79b96) (ReplayFast.packedGroup 6 0x2e40a6433784c20004734831d1b96015c71a83e9095a0f64200805b021e3a0418c85870cca0cdc19c4167800239a418e805119f6372c05e8cb100122efc69f818d02ce22e4851888887d30004734831d00a233ec6e583d900ea002402b8e350392098402d83e907e20c4472a81671a7e03647cd80b10172009c2a6820087e307240a880b903f90fa61f888c087b300240008e69063a014467d826100b62efc18c807b017a00f401c8dcb1962397c69f818d080e24e445d90a7033a280c1c680ed13c50cde0b68e7680130004734831d00a233ec130831902f2395400482190da5002603c8319000239a418e80571c6a09840ba8d3f1cee161c2068fb11cbe00f41e481c900a233ec02d8009026a050401380b303f907d6098802680130fc450240018012098400087491ff9000618c8e350002083c72290db04c238d418c8001041e39141088e550e36106472f8e77080200240ac805b009e42c469f83e9018e0bc40f68cb1021201f401781a707b202bc343871e80030c6438d84191cbe39dc2008e350b12071400481591f62402c69f87750ee61e5c3ca87210d9207d472a83d9000200bc0f98cb1018e391413380bd19f507d673b90ab0013002438d41b788263ec2004c2611cee002471a87491caa07d40ba80d90072168c0db83190832397c2b084010796016c7ef83ff1d0212b42c2862b0b5219943bb83370efe0aec3ae8789022d18ae0048e350b4609843a48e551cfa0724130805b0632086483841f59cee002471a85a30632106472f84010796098402d8d3f09221cac39087970eb61cba004c3190b1206dc20c8e5f0ac239dc20082610d2e3f7c74081f5007203641f4804f19f618ac2568009091a123c08b8e7f05760b7c72a82110cca0cda315c26101b200e41e5805b07fe3e6c2a784c38162009a1f4c2611fbe3a0434b83190b1207142b081ef205a083c72a8e45018e32c401783d90e4e1dbc36883e887b3098406c8039063215841e283d883eb09847ef8e81063216240db84191cbe0f1473b84010796016c69f877b0ebd07be2c481c5203607d20dbc2f1036e18bc71a41b78832397c73b840104c20c642c48fdf1d020bd472a8697036e07bc7f08fb1091a123c69f8e7f0072036483641b7880239dc20c8e5f063209847ef8e810d2e0bd472a858905e2158402d876110ea34fc01c80d91fde12b426181b70b521ddc3bf875d09ba12342478e7a836f0bc4130805b0212069c67d82f51caa0c642b08bbf041e07b472280c7036e32c41d9807d06a202bc15d82df0c561a2473f8797091e1e14304487584c2100473b84191cbe0c641e5805b09221cac39087970eb613743bdc4ad219d1d862008e770832397c18c82610d2e16240e285610796016c3b08d3f007203647f780c107ea391410785a91cfa1dd43b987970f2a1c843648f9703e6009c13185550bb51d8618c85891f62083c369c0c11c891a5e18c858904c205d40bc8d3f1caa08447d842618d2e3614130804d0da633ea130c8750d2d096e12d836304c11b4e0e4805d00aa39a42d18201050e39f2367c4191fb51a5e6c28e7720c6361471a8053063a0c642c481c50ec2100420c8e5f0ac23fcc34b8e45041e406c82746979fe6361471a877b19f639dc02983190b1207143698e81096a372c0d4812f0d2e1dfc36783e987d207da7f9cd851c6a1dec67d831900a60c743b084191cbe15842008589038a0bfc74086d31c8a083c133901b03e51b4e6c28e350da6014c18e87610832397c2008e77018e18fc6588e7f005e123c80c8fb709c13e5e01c83190ac20f1400f807f196200bc1ecc3d92032123473dd06d1cfd1dee06090d68e2f13a41ae87170ed51b4e6c28e3500a61b4c2008e350ec3014c18e871b80be14dc73e46d39cee361418e83cb063239540b288751c6a07142c4821105e6413c369871b0ec21dec80585a91cbe156c20c84cf091a137425684b5064e3a0243ad0d703920c742d1805f040209fc73e472fa1221372395c03320b9157602f85378b363f6a228c5852036415a227c5b10b950c7618e8e772166417c6c28319063a05645df803901b214dc2ad855f0aba158473f8e7b1cbe127c1e4811307d6113c2288f968a6f417c6c280d90072016c86b83191cd239dc2068875063a05642c383c70b4a2efc29b821100f6395421480c70e5e39f41f9872b0f2a1d647f9848d09b53fce1e480d90226410428f8fa707d514de2c385371fe640fa82fce7720c60c72123c579048d407e0e28587078e40fc3b987950d921cac84b81f49f330eac7cc47178ee21c5a43ac8751c69080e02e81c9203e1674141828504053ff68568e549feb0aec08b487583920c642f88e451cfa09fc80f478f80ba0c4a385c71b0da50fa613185dd1cf90c761f4831d1cee39a40ba8d8509660c64206868b8b0e1e3a18ec3191cd239dc2068587078e0c746c284b3217d0c7618e83191cd239dc20683e90b0e0f1c02d80d90e5e42fa18ec31d063239a473b840d0b0e0f1c72a82110d16361425990a9213914de0e283c70d921cac29b81f48d170fa406c805b1caa39a473b8319081a0c74108909b1d0200e42c383c70b4a39f403d87b10f661664214870b20bd14de1f982f1095a054a18ece3500ba0c647348e77081a0c7418990e2863b01740e483191cd239dc20683e90b0e0f1c72a831d1b0a))) (q (q (ReplayFast.packedGroup 6 0x2efe0008bbf0ece1e0c43a4cb180ba1d725dfc78d0002067c0ac80d5177e118472e8e6d195e3724017879503521c8c33fc67f037d32ae25984b51ce92efe2308d8297730bcc10889ee93c7158438e4799835226ea39fc73f00be1cbc3cc8e6108223a0a0cfc0d5033e1dec67e89e319fe15cc561c76719f2000485d876493c7339c0ac88890d1733e402a84b30d152226673805f064e1ccc6838cf105fe12d454983470649067e0cf857300021d9c85d8874833f1e343bd80d5000222240bd819f0ed225ac2308d831b921e240d4892e92d714940d94789995e37240c68d3c833f00043bd803d08c232bc4b58789033e147c55e496b995e372469e818d12e12226000878d11120174067875d10e9222601e80d502fa127c000878d0ef611846c18e6d1ca638cc739804d05e608442af81ee90eb1184738449f893e3e4a3c6c05f07f11d9e02f872e8e73165c2d7471797762ef4283462b87563e8222fcd8903523732135d0cd032318ac368418f88760f5a06ac19110ea016c39c801102a6053c1d6818f01aa1cbc01c803700023e34292876708c233aa0c8c8750e7200440c780d5007200dc0c8800084d315bc2d7419180b6054c0a783ad0e5e3e346e485250ecd063e02d80d50e5e1ce401e873f0001035e7198e53041a390a06ac739007a004402d80010f1a1e7443a814f02a60eb406a80d719fe33e43b2875d0be633ca06bc4611ce21d7434940d5834e00e401b803d0052000406a8ca119ee339421d8f8d19d613ac27b818d033e11544b540d588c2117c7368bb9195e397469e8e3300fa0f143ca81c5009e1c7c39186570d0e1a0406b80d5000a02bc0c8818f04d209ac38b487580e61ce23c6c05b0f191e7602d83f88f1b0fe43c68e6d082239723ccc415081e398a39cc05b07f21ce4000807b02f233d42308e528f2f013c133858903e51e4e2f98e8a8e73000439c87928f2b10ec80945fb8c9e17ec326479380b60fe467584611b911e3620584031cc50b8617084a08f1310c421d843d1cba39bc39ec57906391ce602d83f90e721cf4299832b077e2a8239ec05b07f201ec0ba87390002031c39e85330ecd1e0e7d390ba8ecf1d9c3b28461217633f467285730ae233dc253849115851d9e7358d3d195e06347388971217617fc2b88ac3092639ca39ec3f900021cf43ae87668e7b00043c4873d08c233c467f8ca119ca08440c687828e7b1e2439e85ff033e147c1f2846119e233f467f8ce519ee163c10881b68f1338cc7368d3d195e08440c68785940e1e0e3b489388e73000439c873f0ae642ec3b3477f812a009a3bdc47300011dc606c8f9b02a60eb43b7c5251f191db62c88fd48ed701f40c6802b0122070434486828ed314540cf47679ce21d962308d028ec7144429847398e7239ac2058e828ec313d4252475f8ebe39241068e388ebf084410c8e2e8ebb09fc3a4c59d04011cfe39f8e6b0806398239fc40f0812397239ec73d1a8232cc71b8e831cd60634108840b12711cf639c8a0712e21cf41088d43031a32d239ecd37031a32aa349ce430be639b2006c69300191ce620a84091cd91cce2d183e28e5f16541f1472b82be428234cc15f0d3104ae02a812a8e4f16248264721809e415238ec589205908160c2820481e305a4078471b881a431a38ac3c720b11c4e0e18ffe8e231944804419582fe06520d6c1810359076e0e181da83ab070c0ea41d9838607620cbc17f032d06660bf8198832705fc0c943d5878a0f521edc3c507b506be0c081ae835706040d541f7838a07da1f9c3c707e507ce0e281f283e307140f846ff88261caa359c71d0d651a9e38e86a68cc71dc433146f98ee21cfa315c76f0c551b5e3b787328d0b1dbc34246d38f061cf2364c7830dad1aee3c986f88cbf1e6432f46598f32196235cc7990e7119963ce86648d2f1e7437f46898efe1aea33fc78d0d7119be3cb867e8caf1e5432b44e98eda13a2335c76709d119a63b484e88ccb1d8c27446638ed613a232fc76509d10d76389835c8cb71c541ae46598e220d72006c66b0019195e331800c8c5719bc00645ff8306429a2dcc05720f50c9e1e5832685df0f2c1774567838e40ea241c6530905075e2b381d68237194408d453b842e4032262c3c90cd1122e1d38fa4885f165c80140e1830e03821ffc6530bfd08c60e582308403072410041ff839207fa1e6c3cd085d06760c1819c833f060c0cf41a5830606920f4c1c703d1079e0e381e683c7071c0f141e5838e07920fec1c903f90f961e483e487d70f241f543fd8caa16e21f8c6510cb50fa6328865887cf194432b43e387960ff215cc1cd05710f661e7848a83c3071c0f041b3830a06ca0dcc185037106c60c281b0866f194432f431d87920f9a18cc3c907c509f62cf84c484c3019c83c4085839602120b3c06304f9043e0358fca81bf0f247f4400980a2015c6784001800239a418e805119f6098402b8e35063200240608e4504323954188805b0a75002600480011cd20c7402b8e350392014467d826100b6372c0b38e55062207f405c81091a7e037c0b48e7681bf0004734831d00a233ec6e580bd1962002413080571c6a059c72a831100b607240fe80b9021234fc0c6814d01be0fa40878bbf1112131c275819e82cf00240008e69063a015c71a81c900a233ec130805b02ce036419b82f103fa) (ReplayFast.packedGroup 6 0x17420084b10b1a33fc2cb842504c2423467b8cf505e205b449287b50ee233922c6cfbf1a0e12c402e87650b3a32c48468cf3062233d40b682191181092e1a183b681030dec12585b50101120e2d0820088bf0adc24142318aee193a06bcabb01ad03962a485ca81af035406b845f0b190206040823081af000c22f84dd1cda026c07280d71ca503962cb8dc900ba09843c7869881af026c001805d08be137473685970402098c6e4816d01ca035c6c140e588be000406a84dd1b9205b404d80031cda165c02e908d04020eac2128e5d177a2eec200831710ea0a0c072837b1a7a00e43b8890b070e0e0c82246999b0608140d48163195622ba22fc0010be6117a349ccab1b051636735841f1d05117e001805d08be0004001805d0eba21d426ed0d30005117e7e78e42800b0ea41de40038002000c00285f519e50f56106909a80072aec001430f8b2240e20fbc56500fa00bc11d80931f8a0f5a001c0031c66017c718400989ea128a001c0d5000a026c004841f1c86099c7358dc90006360c0b180d7835214cc4588ac311d1000e06a80050136002420f80d71c86099c2128e5d1cd63724027840100b60c3c0b48d3d1f363fbc0d382f1062a39d42c681f70d961b343ab9053015e000c80c887a861f016c06a841f084a39747358001000a10040728d3d00721dc47cd80d91fde1f2447487c7075a033c845828881cb1244019847107a9035e7358dc91ca6035c0b690e080130014000800901ca026c00280d508020004349805f08320c3c26e845f1c7223f2187c05b000a03542008419061e137669f8fd1041e166c726430f823a000447e8d3e81cb001406a840100021a4c02f841913c5026e03c80d48013391c2f98e82800b0354072841f000a33c467c80090b1e026a17bc49102be137204dc0d5083e33e467e840119d6026c67384b305ee1a641f9409b8002035467e8ceb084a33dc20f8cf90802016c38680c7194200bc21d809b02da05a467a8ce51fde0c3c7cd8771062a3e3468384eb09ee12c422a8ace8137016c58483d5091a124467280390ee2036408987c70f92246c04d802687ab13847db83d48e1b05640ba8ce500661244270875b0eb21d5c6eb901920ea341431e8d06800b0354072841f000a2aec71940059576001217bc16309bd08be019807d08761c32002c04f038a03540728425083e10040008e6b1cba01d403c806f018e3724657807d005e10ec3c4822f1b06058c0028cb920320bdc43dc6431ce5001601783c50e3e1c8c39286570d023f7427080d1000a12340c5811285ef394c6c18e75064a0bda117c0011f361dc406c8153075a3e3427584f708aa21f443d802710ea16ac043822f0bad32e680c863d1ce51e26657802f1a7a1e2424880911f8a0f52072c0e51c691a667ee873081cb03946e5419f8a260f9a097c3630345039602f8e3100be03947288d0281cb017c71e80e51fa2166c74340e581aa106402f84010002067c34c80c701ca34fc0278fd10b3e166c6c68dd11d2232e40b181a905fe12d43ca909f025d039602f80c70796039401c8fef01b23e6c1878f8d1fa213d427584f70a9e009c04383630346411480382df85be1282072c05f018e0f1402781c51a7e3f442cd8d47197200cc37f807d0e3e1c8c32b8681000a03946c44e4582d2362234cc0d500be10040bc817b009e3f442cf859b1a8e363474882ff096a1a620cfc0d50832017c0cf4d89a12a1bfa22fcd8908be39146e64e518b363f42722c163158d38f606a841900be10044f1c04f1a7e3f442cf859b1d22399c4f18e5a9c7301342c485f31c8e39042b0900b08a207bc3bb8e511fba18fc727848f09c2049426d48fd8be6391c7208589009e158480581b703de1dcc17885df0f2e36047f78d3885ef059417b84b511f938de2b085a89c633f442cd8e3c9a7f3f442cd8e8a9a031d5c3ba900a833f3f442cd8e6681ab340406a805d033e38c403d80370e6634fc0004e3181aa0174399819f000201ec014803d006e00e42308e6d1cba32bc3ca843b00fa1c8c3408789012136162af85a88f2b00bc3ca40d581aa3406718876719f200043b290bb0ade17a46804abb88c200023bdc56921a1035671887670ef6067c06a800108c22aea549cd85137204845494d85824a048c4d24abb9b062eec7198dc9157606a46c281631cd538c67188e3599fe17bc0004e318f1a372e00084610bde39b26c2c8ab20fe06c40f683ad11f12aee6c28abb1b1f22ec50281231309361645d8a05024a27ba6a1c26703e534fe067907310e934de01e8bbf8ae60c72563c89f12d6230a561c3af03611e660d883ad075e07f23afc3871f0d1a2e1d481b0833f1e340cf8cf901aa339c67e84b30ef614cc563419f8d161e343bd80d5033e1d7c00084611b0614cc3cc419f833e03543bd878d018e1a2c0008ac308c219045df4ac3800211846c18dc901ae06a4503896b13091a2e3c6877b02b203545618ce719fe1a2c67e4cfb89763a2265acd870962363a5dfcd831cd6372465581a9158e25ac4dc47998f323722561c78d033e000406384610d252aee1d681b091130ac4070475f80ba165c102473f8ebe395c718820f1c7d067e0cf80d500021cfc5df8ca119ee339c67e888919f201542598cb319fe000439f8cf7194210ec55d8ac30ade410c5634cb3805e161c3ca906f07e5)) (q (ReplayFast.packedGroup 6 0x3e04017807d0ac20cd40f081e50afe3e1480c87570eea40fc7c18219041e3c6c75b82d704050cd62c38f4119c600bc71481bd1d1e00ec7bd8233066a079c2bf8f8520321c7c3918dd70d0203540478dc1031606348228d74866b38a46718f41037a3a3c7bd81eb071609741b5858b07820b6c7c28d75094e067424a83348b1738a47798f1b076e08640b688b889bb3d840ea8f4100f201bc0de8e8f00763dec0f58ef31932325c23684290f0a15d475b81e703ca0e2c26e8f1b041a118468f80bd1c52338c143816d087622f226ec1d51e8201e40de8e8f1ef60f0416d8f851aea129c24a84611a3e02f4714819d19c60cd60b4889683ab109447e8f80837b07ac77981bd03aa030c7b68335084a17cc7c043359ef607540618f6d037a02f40f581cf04b63bcc6718237066a3d8420484dd1b8221ec4e7433580b210643ac41d5837a0cd46e0805b0b163db4211867f1a3e162c7b680c919c601f40f58ef3046e00b40de8423066a370443d805b007a3dec34a8f811a6e10c404986850d8a07544f1807a8d2b158c389840d0d0f1afc3ba903e8b170cd46e08d1f037a016c2c584610cff1d647b04335837a347c19a8f6d0b1611847b0858d80be1d622c5c4190b19137608e8f7b1ec213342598409146d0cd608e8d1f039e3dec0f58ef30192338c12d8e29046e058c0d481c11aea0cd40bd8f1b042625fc34589cc866b22844b588d6838306a403e8237005a0634380808e837b070c7bd81eb1de63d040e08dc109ba085410382131f023adc78d805d037a030c06484271a3e338c0948643009a01f46ba8f8505921d220dec1c11b823dec7a08e2902c613740f58ef3040e3adc02e82151f02165c84682f10402098c1098f1b006a15b40e78f6d081e06f468f80bd19c6096c1438335046e10ec03c8a34837b3dec20781630352002c35a871f037a2aec8689019031635d42468f8502f6424a005c04d0d0e1a5400580ae89bb3d047bd84dd00da162c7a08f7b0cfe35d424884dd00f200d40f58ef310ea08dc67180c90e52281a33fc4dd02f619fa394cf411ef635d42488a030a1e128c35bc4f50a5913760e08dc11ef61adc7b6872f09b91ade0e08dc1039e3dec0f58ef30192338c12d8e29046e058c45a467f838237047a080350ada3dec0f58ef31e36059435b8f6d0186032468f8ce31c5206a411b90150cfe1b0235bc1c11b823dec78d81651e8207ac20784dd00f2436226ec1c11b8207ac19a80bd1a3e38a40d48ac6866b11b47a081cf1de6338c12d8287046e10ec46841c19e823dec0f58ef300b621ec56184dd19c602f40648d1f1c523db42078acf1e3605b458586b70e1207040df818b034e09ec6ba8175066909ee01a856d15760b0c394827b03b10cd6822810905760bc419a4b0b83d63bcc43d80350ada1d5c35f8abb21a207646ba848d0576278c3d34acf82f23db402d81eb1de617cc2308f811ec2107c03d41c182da070226ec1eb1de621ec561805b006a15b47bd8237202a1b0436286811fce137455d90d107ae35d4246843b02ea401c7b6818b0186023c03e8d1e9587073c7bd81eb1de600e401b80731aea338c12d8237116a05a47144abb892243424f1c17502f23c6c1618d7491fb07ac77984230f1121ee10a820704263e0475b82611e35094612881e090eb15b480a8fbb21a1162e2078413080a3db42c58f808f6b3e043c4c5f31ed91e162cb85750ee3423410081e71f320792397c1631c51137e2c081e689870e141db845786d60972117c58103c907ae26181eb1aea030468f8f7b019a031c7b68e2919c605a40c684611ec2137c22b8dc1045e06a4380c6830d1206f226fc0c11a3e1c040668f6d1c52031c6718f7b03d635d40b4818d08c23d8402d8457045e1a0c7ee87850ee205e478d821109be3e04256872e8ee3224c3b48912845f07ac6ba80c719c600ac0608d1f00fa38a40c680cd1eda1c0411780911e8210c401e80df1a6e0f947478f810bfe082c49c475d849a07923adc0d509661c367f887308d2300ec0f0453b8a76158c34847018e1a1c023acc5371f051d2601983c501a6003485b470d88023dec20a84091f0239e47b041eb9ef6030468f803903d637040ba870d1ec2033438ac4611ed91c3602d80cd00f6115e2008419083e3e0422b84c283d707ac380c0cd1ed907ae0f58f810182347c2308f610d33017c3c541eb8182347c20a81eb0b1b11847b041eb88da07ac261ceb719623e0a0f5c05f03d6106422b41eb83d6047409484c31e35137626e8f811ef6103c2028f6d0b173f947b044dd88263dea261c3251771115e7b68f411ef6115c2f98ef30ac216242d487750eae1e540638ce288bb00d486881d9091a3fd222bc20f041608447798e8f1e3600ec7148e451aea0b6c06380c103c2338c68f8233005e01f421d87951f8a024a16cc70106090a1e22b84ef08b90a1606c84c31f3504b6143874881af32d42598cfa81ab0154864409b8c1a1562001c0d700060354200800109ba33e404d858b19ce015467e84b3050a1e3c68387150e62412c3b28b0b161201742ce8cb10406423417890bd19ca00e416c8ceb019e058c0cd812d01a20442142c0d709ba33e42c58ce719fa12cc0008003013633d40b28765118201742ce8cb1040233cc14290c08b17026c06b84dd19f2000c06a800119fa3efc683858b19d6) (ReplayFast.packedGroup 6 0xdf44d0852113560e2472f4e8183c626d62bf857b066d266e0528fcc859b26ec16689ab0712046c28e83f10b761c144c78e8113363a1c1108e891b92185c4d289b9134218b438c900102fe1e7c49786db1f9a02244c242cd93560e244da82cd0f3e26ec2898e891b9226944dc862d1d02400674386609fff14641c48e549fdf0a947d1498584420a6412142cd93560e24166898507e10b3616689858a2626ea166c705131e26ac4dd86010dee1b6c34f83890b7a3ffc497808d0a1a06647f782cd115603a407589a10e2226da166c32b06860d244d289a1130a0ab40e882cc9fdf0efc1dd8295074e3fbc1214fff8b7a3ebc04486b90c2a26dc284853308da3fca7fec3951f813fd635d86dc9fd31b6c37b8fe89fe710ac2224fef8442266a7f4c24306b60b3a6bac577210d1c163828d751375092e1d2824a9aeb1c146ba892f13560e144de851305423f0474385c9136a143428983f10c0205fc30b8e891b9218544d089a5137226dc1bf847f0c5a03bc330879f0d3e1d3c32f81991fbf10d424d4f8f854e0ef26bac70513563e3c1c28d749f1f14544dd47058e0a2a847d88f8e8ec711e43b14fcb813e3f7a7c7caa112be3f2c0c0853308da11e454d850d08562a8c1c9851307e214bc29183a3153e185430b8a9d14d211fc7c786650cbe1d343cf874509323f8633084b108c53f7e04b80269f9f15e48574fcb8c022a8c7e2c3930a260fc27dcc42b08813ede08584a49f1f038c077895f07223e3a7dac7030d593ec61c88fb0890b12140704fb18a2a35d27d2c301035209b2382cf9b0e093e862bd81e69f370a9c7794e51869e0eea150c385054239427cbc48109913e4e0518fae860707b41814f8f814606727c2c96f12e63e0e2898dc89f0310ac2334f1b860206a413a4ef3869e0efa382c2a71de6244c7798385077a0efc72983a511c223e40568f1b0e0a0a6c45d4f1b8a262452382c32b07460d2c6e488ef1176244415681ed024e18b418382750dd61c12779c15903763bcc78d8f81054e05647c18d75077a0efc7298973074a25446e483f112b624e40a88a9312de18fc14d862d1b353e0e28a851312e53e064b88d751ef714845644f6d815a06ba78dceb71e361454550406980d204227b0c3a51e830d141db4f1b9de635d475b4ef3870a0e4475bc95f120606ec4d54e91855a07b432d8e8f8dd609ba38cc62d055a1c62744c3a51d113a2e1d283891d130d141dd4e8787420e8c4cd4e819c6a26ac4de8e7f8712394a71ac3af1c6912e605684670e8a1d2c33b865f0d661e8c0d784b90cc139f67e085bb0889119609383ef08ca06ba6e5cdcb08cd39ee07481949cef0dc412c4e7589021282739c3b706d60962734c34b077d397e30b83f09caf198c3d24443811a110a72ac61507e11c6638c86609ca70a94728c3a70779391628a875e9b93148c297444387a638f46e484429c7b0df4284808d1c7303bc0cc4e3581721dba719c50f0a5d105e1f784169c6311146e481989c5302e41474dcb9fb206ba33dc67b0e95372636986a28eab1d543d2459f8b3e0fea6e0c57f03c5362633c81949b07346c70c81a91b6935d605181a29a7f011c39e4d3d9bf606346b046a5874a0cf43524d1f808a0782683c345077d3416314832299ff14547da4cfd83c6078429f800f040133ee28a81a299f30d3c67bc0cd077d0d0e1d2834307750c361d5830d05251ca62b6872889c312442708fdd00661c9455d4cf582ea3e6a679c16b092200cc7dc90d099e315d4675c03b03c9339e109872899cb1d9c20f814100f51d9e20f876699c701847c74cb98b1e07ca65ac6650e9a126a15cc0db057132ae119829e994309cc375865a9933019429b477b892a1dea096c06302592ef62c485a897731c3c36c8242961701040f24acf84ce0a7a44bc581112d1ed602287b488bb15b422e4ac78a4e3e32561c00f03cd278e1bd85fd8bfa0ae24e7c03f2101002e0d4800a92ff019c80042e3808a15fc17181e691fb158c39448d18b0201241f548b981b20b6c08b4897809242ba24fc047093d21ee23f8875888a1b4c33447b58aea15ae16d81e683b30b142b581d8831f15b40c7442d884216ba1fec42d07f91e2615783228f0b0c9417989ee8eb316542d742d78b460802128c2d704a11cbe21d8a008e5300b411b90148e2b014c17990cc8d0f1d44335458d8afe079a19ac035080e1a1c0ec41eb855e0eac19141bd837a163420e81eb1de60cd43da470189d6132a35ac53f1fb516362c681bc8d2b0e2c7ce43358d3206f20eac13501c106f60de8f61017a032438a8d1e837b0cd40de8e8f0076338c0ea81e707161ad20eacf7b1ec21a547c0840d0b0e07540de8e8f007616042bf8f411f0a192c01790190e3e375c06a867f1b811ad619a81eb1f3a09747bd8f610d2a3e0420681d5037a3a3c01d8ef30e023adc35a8d1f01861e22380c36b06e201740fe807b04020cfc191854d026640ba35ac20f04ce276234ac1d5037a3a3c2ba85af0b223e0a33fc05b02f201ea2c5c03b00ba1e1226ec57503c90cd671481d51ec206f4747803b03c207942ba857f066a01ec1a6864a866b06f474785751f02161c7bd85811e8210140f58ef300ba016c02c8eb71b82347c13390b883ab3d840de8e8f00763dec0f58ef31932325c200807903aa3d0426e8f6d018603242138d1f19c6)))) (q (q (ReplayFast.packedGroup 6 0x6845d3443d80fa024a0fbc43f03ed10b61b2837704ba20c4216836506ee09740c3836d031210f482c9041105e1fcc147828b0392009c4148afd087e41b2414c3c915f6310421d904c8fe7410464788290312061405d81870312418c0e4802707921fca836c3c918894106836904115f5416621e842d06ca0ddc12e8505030e0db4279818908b60f2401381c90516410c831882920da416457d506d846e08ec5e25063a0be099c5f4505f8a0a13ec27985011655410e0c48185017510f6604842d86ca0ddc12e8505030e13cc0c49043180e2b8c82f8bb3047a10f422c845b0792009c0e48bc90a9e151c404820b085a300a21ecbb3047a061c0c4882f087a10fc5fd8bf30792009c2a384230639417e1b2837704ba20c282ecbd104ce2c4a82ccadf15ae2b741338239105120c60c3818903ca071c2a28026905f061c0c4882f1062009a3f9c18510621fcc0568b13087e2b5a82bc187031220244058026a0ab1094829d053042a083c5d850539786081c5f050438bd6061c0c49043004e413e2a785550bad410e1b2837704ba410c5f28afb031206141e483cb18823164017858f00ae414c5e282370ada081c80a904f0d79414e2a281e4a09f177c6a181f320ee2c9a826c0c318d1410e282818709e606240e480270792151422d85eb15f6410c0f28bc4a0870f2462085450b3a08dc418843b18d2410c641904b884e16ba821c215101520a60c381891052209c013504184722b7217dc66105f609ba388c519071e1c42386c4b10e1a41d20cbc08d032d0f3e1e783cb099116de32a85b70a0d40ee0e581c9051140b67d7803f1fdd404e0a28149004d184630886210ab13ade1d68527029606d23a9c3ad027206c2382c527027606ca1aac527027606d2122c3ad028e06c2120c24506aa0902136c51b0c2a1c120d0c26d03422a8475b85150ea61c145514e7d8a2a14ba3a9c26d0ea6185c55147538c0209b40d089031d6e2a8428a8a69202639f454e87532037372454f4e7d8c2a2a8a3a9c479153610ac23680ed08fe135428484990ea62a8c3698e7ca02709b42998aa0a00311fc26a8498834309b40d08aa09ffb14847fe4fef8a423fba503c5210e0b0e541f842918a424002146c29106d60a3225bc1050bfd0b361c68a06834309b41668705034212dc2898aa2896f28a40c090130a1a023421585bd08e2111439b879b0e860e8c332866108c6372425b8a9ea0271ba454d41a184da0b34382895f154614541ca8faf0342029454e8a9b0a6614240448a29030211b42de842b088a1cdc6e48a9f201b11fc3324e7d8a2a0e547d780891cf9402628a8dc8a003040c7f74ff5814a3eba7f7c3951f0d3fa62898fc09f233e443304fcd8b4207fa7d2c5bb1ef53e261c483429f0b0e247284f7b87123f026e5c5230a5e13b426542d9874618b416c4d9d87060d241dd406380c607f253cc299044216f40468242943f08840f6826e8dd311e4299426d84da0b343828a1f0dd128e614e88ba944b0e9c15283b68dd30d3c1df82a50dd22972503c10303391ba63748f7b073e0d3c1df8295030228e41108a2506860eec54a836912e20e045038ac90c2e0fa417482e7020e29662bd81e48dd30d3c1df82a5052a29743748a39144a0d0c54a8a5906fa0e044b98e5f12ad2966110839f03022b241f88617140f281c7488a78944b0e2456446e9870e3e1c1a18103152a068c51c8089073e060411086e914f20df41568bb8943f256c13649ef83a20cb472d495b99f214ca4a8c0ad0cf709cc33d846691f30e9c7f748cf84422ee21aed0330cc10b6609386611f1206ba136c35d059a1c1416c88f904da0e1c7448e5313de27641cd812104420a6405688ce92233f34139426d8e0a0b341ae82d911f20a7413648f9870e3a245128a390736048467f8e53014a287c4888a3484db0b3416c835d070e3a2447c81a304da2a5472980a51b92292c5488a9312270e7c488c0ad085611c46e5426d870e068c3748f8701c602247448331024222ec1368e53014a29745238a591b920d2c0a883bf08e2032c6ce435386960eea136c39b044207b41a9826c8dd316ec2de8fc1014a2afa136c0ad04d90d4e37386e90db61c0c4c28353060123e6290851515910b661ae82cd0e0a0b6448948bb86fa256a16cc3871d1223e41cd851519fe37247c380891222038c09382d91175233e800827285b3233c4a88dc912223a2447c829d05b224524adc2ad065a07441658ff504890b661f886010c2e18b447782ad065a0df47f482d892a316ec7e0891486bb0b343828f85077e0d144ad8fa507360d74467829d201a394c1c489148cb715ec0f1435d859a1c147c283bf068a256c1a5865b055a3e9419581bb128e0df414e89730712394c1ae89509f0b0a541528fa520123a247c2895b06560d2c32d82ad202606ec4a3895106fa0d76110835ca0274024744895b07363e94152829520193e168048fa5054a0a5474483bb12b60e5c80681bb02420cc44b8894712a208840f6826f0dd21c0c184862d1f09403646788e1044207b4489826f0dd61e8c330862d12223e0c48a5009871224540dd89729f4b22ec0dd893892b723e40dd895a86bb07b41ae465b91de06ec4ab435d873606041ae865b0e061bac7d25001835e3f3635886ec9d0f0e1c744498f8a1e3722166c9bd0e0a263c1668381125e) (q (ReplayFast.packedGroup 6 0x21c41b287bf04ae20a404584f30eca1ff422a8801087620bc415823700ea28d2417cae3105d1ff61b6837705121d940c38189007a252401385550ffa176c8314ae3846e20ae2308b088ffb20ec82a880c8ecb061c0c48403100200f44a480270aaa176c8318827046e1d923e6c87106ca0ddc3df82571052022c014850509e61ff43c889cb10561154397840b080630f2397d053030a1f3403a81a10e5e2e5a3e6d053030e06243e680269057414c0c38189007a009c57187cd90561f3459dc23720ad1f368298183030a01e45c487b18f621f340dd87ec905706140d0882b046e2e22571c40b081231da4e5c0290b620d941bb87bf04ae13cc2b7905b202e173401e84251caa3f3a3c8c37706da1e423fec9cb202e17cc57b84250ffa102457949cb95fa416c43cc5f315ed21c61b283770f7e095c014850509e60f242a2855320d520062308b128fc7118456b47bf905206240c38feb0a0a13cc22a81c70076009c47e808b005206143df8ae708062b6c0d0807915b6060c27d84f3030a14b43efc7c90fd606ec40347bf8312061c0e3803b004e3fac2bd87bf17a200ec0c184f30a022e5c3ef83c11892079c16d8b41095206343f1849318711f7e1b2836d076e304c10688128f7f060c2798501030a10ec20187df100221c403c87bf103606ec5c5820f041a2e8c5c987b509462e84599849110f123f61e5836503060db40c28aeb186210ec3ef8801173606340dd8b450f7e21840bd83b690fb071c01d802690532f64577808b030e060c2798501031220a41078207041a31940008c1b038e3fac01d87b50782009c61a8b4918e212a424a87e3031a2e7a414c029030e060c1b68189030a2e7c41481c70af600ec01381e70f9e1fbc0dd87b31f46204a414caef01160ddc1b28257000208dc82b818300722d2440ac18d1265202616289ca8ffb06140d08ada8fcf190426547c38ade0dcc28085b10ab2190c32083fe8f7718341f847ab97b22f445d8843b046e28d23c8c28b20851c2e248870c8cfb404404945b98c860fc22c2c5910bad11461db818d126d10b610a88fc808f011c82241f18be2022a0edc1870306011408940e78b624082045c82918062ffc0458bef15c600a41bb836503b6039c0e381c904ae2ecc5e4802d0ac6085c2c48451102a16a440487750ee602343ab85b907ae2fdc20c8bf281cf2ffc04581f117de0d941b68b8f076e039a0f8c82918062ffc014842d03b7104c33e907e81cf05b40c3818900f21eec03a802681172ffc4148c0315c600a40c381830312022c073907f03b6303c0bc8b6503e22e3c3c7817b17922cec0c68451004e0f2c3f384b317ed11460c181c70f9a0b7e1058bb283e320a4601808b00522ffc073907f02f2061c27d850103120f3c2648027171e071c1b2837704ae15542a38029030a068420c841d10f9076e0bc8c03030e06245b281db004e071c0e48bb31792158c105845083b705641e483cb17e62fdc02a870d02f6124459d40e781162ffc4148c0309f614048398bc9062605e426580e7080210343998bf681cf061403b80e681172ffc4148c030052061c0c2808b029e05341788311062a2f2460781f120f2076c83690710b0907c628084fb098e0f2c6078589095a061c0c4818520fe009c0e38bb30ac6082c0f78791009e1c2c587907703e1022e5ff818703122d947f8826b0792022c01381c9179109ae0c384f30a0206245f9811f1676128c248815f0f861f04013411f830e060c279850102260b7c088408b96ca014c4148c030b1200a45ff8ff120fe2b8c1bb818706ca06241e48feb004e095c5d9802d0ac6082c04587b10832407c5fb408b80a607140c181850f7a1eac3ee882b0ffa022c08f812104d541fe2008413082a2fcc5fd907b8af241627f8cbff1052300c7f88bc920e741cc83cc4130cf941ce0ed858920da16a4838c7750eae41c20edc20b03b53fc65b28c03007a00e43c7907117e62cec6078725082612440af84b51fe141c601e803917e61bfc59d506f8a92173a836c5610ac62fcc0248bb28b0b16142d4505988960c7243ec50509e641aa414cae30a0a061c27981891052416401383c917e641b45fd8455087613ec279852b10f941b60c481871052416401383c917e60f2c5fb8bff080a061421380e6a0d711542e75059905200a40e48bc9038e2ecc1b2837704ae15542b7818703060db427983730b9a0fc4321863d0c2a185c5f78321181e046417a8b3b0586211a2dcc1c91792015c2c781c71766061c0c285df1bae035483a83f316ca303c2568157062a0bc45f782090b7125260c3818920d520a601e802917fe2fcc01c8b3b15c613cc2808491094620a45fd90170876103c03a8ab8905315bc27d8501084e16bc2ca859317ee303c263840509622b02342c3f10ba110b60c280e783422e3a014c42d0052039c33ec03d17e5039e0148ae3180e10b4073823d03b700ec5d940e789e614141e8845b00522b8c603843f085a0d941bb825d0306252401c8b3b031a2e3a014c42d06ca0ddc12e850509e617ac57d803d08b6310401d9041105201d462c8029164e030c634843b080628d2014cc5900762f142b681c300722d541e28029030601f40288ba7031a023c039867d0d0a222c32b86c501ce076a414c42d105201d429b504d80ea3262414c5eb191d07060ad81c08fe7) (ReplayFast.packedGroup 6 0x2c5c6188b4515d601f43a440a9830a02a45a08b33080a0682054c4b30306057c05481f1113120c628084f3094613ec08e84c9079e1ecc3f980a91782082c63b47f398aa082c5dd47b3976e082c61e43cf96a2082c59a4335849e29620edc50109e6128c27d811d09922f745ea8bd1166e02a6259849102be247a014c0a918d200a40ed8bc5084e320c19a8215019a301a19ac029015231a420e8c59084e320c3f98c4103b62f142b68401218600a40548c69083a31642138c8318f61fcc62081db178a15b401a8401030e060c8688abb091a2d5401c811905760cd20edc03b005202a463481db084e320a0edc1c70fe6310401480a918d2061c27d84f30a02062420e8c7b18b220c464984a1091e20fc0ed807102ea009c5bf83cf0f6520fe0548c69005231ec41887f31882107462c85870ac2071c200818706ca0dcc0c4818516aa00cc55d871f1bae03545bf805b004e15140f382e902f20d040a64831805202a4634841d18b2161c63d87f31882158420083c1184a0b8c5aa81b719e6084425884b317ca325c7df8b7e8fe700a4054842318d100a601487f300b22c9a3f9c0290fe6016c5bf47f3815620c45f287f3188200a400780a918d20ddc1b2836d030a03240668c07051209745d38267045e06a4820898a9063017401447f3830a1fcc014805f10623162014c0a9005231a2418c40518f500a606480cd005102a643c8b2710c202a441f8afb0086106402f8830815321f423684f30a0a114c41f8afb06ee0d940c18189006e031c12c80a890fb20fc57d80bd107e2bec0c48041030e21f40e38027079623f243ec05f18b2016443e48fd90c22c9a43ec461164d21e641f80bd15f520fe41f8b2701120164060802890e3061c0c4887c907f061c0c4887117ca11846478c590796166c02f8fdb083e320c03a8027038e2f1441f820b0f622e9a438c08900ba00a46588c8e90c3118462c483f80e601e4418c9491fb520be3df805f0fa520a6591840b162d209e40a905e8fb3061c0c48185034201d403c80270f73060c0c287d90f7206ec3fd42d780d60b5a40ac46118b9200618984ca8fdf2c8c1078b0c8fc72c8c3b28c648fb72e3c5d1820f17151f0e00d801d0b221f0a079c31f041a0bcc4ea400d801a03ca3c9c0350ada1e4c39447d583421f4e3ea87d3080e104c62847d5986230f42068c388fa71f8c62a47d18a8a151c01347bf8af200f421190588f6712cc43f41f195ce304c5cb818d05b62d02045c1f101161ff43d9408b8f7e2bdc045837706ca071c00981c904ae2f0c8298b3a8f671efc57b86c5011600a41bb818706ca060c0c487d301862c8c3d98ba30fde1f5412b8bc3100208dc5a887d10072009a3eac377030e060c1b681890af600ec0f38949004e0a6c3ea87db05121a948464801a0a62f0c2ce8213038230844bf8b7a8fdf061c0c4818d16a200e401383cb0a8a315401c85b1187a061c0c184f30a021fbc03d8113022211dc25086230b951fbe0c2807903421f8e2028c768f671efc57b86c501862c8c0148377030e0db40c4818517461f8c0c68b510072252401390390fde0a240d481bb211a2dec3d9814119e91f8e3df8af701160ddc0c38365030606243e780270076095c5e1823712651f4e64387bf8d8a022c014837706ca0db42b784270b5e16442cb8949051600ec061825720c61efc4e48afd046e2f1a3dfcbc7040e2fa23c9cfbb07ad1d962308c548d8b1b143b2859d1faa00a23b2cc6d0d8a07243fe8029030e06243b2857b0076079c4a48027211a1a943c98c4508762bf23c9c50509e61154430476581161b143b287930a0a13cc0e487fd08aa00a41bb836504ae1efc3e985a300ea3f6a3e9c50509e6115457e8c45087601d451a8403082231523dfc1870312009c2a285530b9d1e4e11987cd0f261efa3e6c03b10611e4e43c82370f251efe577823700011eae2cb82688f230d1c0a0863906451d963628597211a13cc0e4818709f606243b28075004e14b4435836506da3d023b2c6c50b2e09a4014472f9712084c5c946c58d8a1e44362876506ca0ddc3df82570116272c829872f0f561f3440047ab88323262397c6c5011620a43df836506ee095c3b289cb20a61414279845511fa1eac56d8b971746104439747ab830e06243d587cd209a326401380790f63060c0c287b08f9b141427d84f30a022bac11b87168f57060c82b8039209a2d1440a8aea8d8b0d941bb87bf04ae20a4045802906da0a243f187ab20c60c3c82987cd046e1f4c21686c51fce20043ca905c900300f482b47d39646099c5f047cd9762099c58447ab81161f8c1b6837705121d941b287bf04ae060c3d5854f104e1f4c11b808d177620fc36790168f5720a404587e306da0ddc144876506ca1efc12b8505030e13cc0c487fd08aa1eac47e8401004e1f3482989c9046e2edc2088bc28f9b141427d84f30a021f347f188008ffb061c0c483c9007a009a3d5c82901161f8c1b6837705121d941b287bf04ae14140c384fb09e614040c4845511fa009c3fe90530f56107c400c80117a91eae829850509f613cc2808fe30f56200610387168ffb01d44ec47e386da0ddc14487650f7e20a40458aeb15be2b5c56e820704ce0f2c0c381890f9a203401347cd8a0a13cc01e845500ea276423789da8ecb20a43e687e306da0ddc3e682890a0a))) (q (q (ReplayFast.packedGroup 6 0x22c01b8187030a0f3c0a7814d00f618e405443cf80b6022c01b87d112920dce03c85ae80ab0dcc02a8cb11751015602a8b8a86e701545c5805d00962e3c04585b90e5d01560258b93041a082402a43278a0a13ec279850117ee022c10985b90e2d0c4e5b1820d04122d941768b6084d72f541068bf682572f0c1048be080ef01dc10b8211176101de5da820b179901c610c820f179901565c482ed171d012e27d8501030a012c0ac817b02f201c403b81c906261ff4265812b00f21ccc3e981a116be2e6c5d08b33172e2eb402a870a8257165c1a3908c80ef012c0bc84fb0a0201dc09587e70ecd04ae0388077079621c4025837305be09ac193812b030a01e406681a1081e104c632432780e2012c0bc817b09f613cc2808579007a10642678949094a0f8c31f84ca84d721845e0412b8f662f4203bc07100ee047e05e80c1011501de038804b00ee01e4039894904d101de038804b02f205ec0ac8373023e100403b826b0f7e04ac19a85b9011504ae28284fb09e614041938b6116122f0c38b8b3517822ec406981a90966162409543278a0213cc25184fb099220a4430832717c22d8c5ea8b370b0e034c0d484b302550c9e0c287f3079e082c3d98b7b092206a425989c284d7061c0c484291fd61d9208fc04b06e605e427d8501099201c40c38189030a09ac0d087d30f7e3fac00187f310c210243a44071809605e40c2807100b2017402f811f06e60c9c0d043738fb61fbc1768b88864f012c0bc807100b2017402f811f001e05ec2798501105e1f4c3b28fcf07821292135c18517162f845ea8bdd081a068208fc4fb0a0213241b683730f8619041948b8117d2317427d850509e614040c28c9d17522cac17f84bb0352269a025c04b04d6047c02e805b16c62d941078326823f09ac0258187030a022c01b807b129203242dc86c5084a047c3dc814f029a0c5405447b98a0213cc25184fb0a5a2d7c5b58b77201e2cba362c2df12fe2d845b2821516f516e612a87cc84d7012c0c3818505da09ac5b0805b029e053418a8bc70b6216e4342c59b0bad16e627d8501098d09ae135804b00ba016c5b1820b064f2dec3e18b8084d7012c27d850104d616e434286c5062a0c9c2634759880201d441587d10b9e0a9c1fac86b0fb10c9e025832704d616e434286c50622031c176818510c20fd43ac807b0342033401e8749081e1eca3acc20b15ee14140c184fb09e6061420e841908aa14b43a487b3087625d44df81bb12350fd65f0875907ea3f545f44759830a0684066841517b11b1627d850116f6082c4008b628d0b061c27d8501030a05345bd820b16c60c4c31784d08b73061c0c2814f16f6082c5b18cb1170109ae0c381850c8209ac3b3814f16de2e1c1b284fb09e6190c1f88b770a5e12c456a432785da012c0c3818516be016c0a7814d062a0c445c4826b0fdd0bb601d833484d713ec28080a903b6131a054c4fb0a02107c263404b809602a42a4854104d6003c01e818500ea06842d78fdb0fa509ae05485b1175102a602580a90a0a00f42798037001e022c066845510f1076e2b787588153012c0078037011600f428284f3019a01d406082a705461154054853f0b9609ac08e836d06e60614321863f0c2e076c1a8426b86ca13cc1f841db8652168c3f187d303422e7c5cd8adb17422e5c02a84b3196502a60258039007600f4007811d06ca0db41b9820104d202a42bb82ed06a20ca431c83271062076a054c013002a0d9427985590f76172a025c11d0a0a0d94279804b015209ac06086c500f6031c4a4882b0d0a205422a87d10b96173c15185b90312061c4a4820110fa009c3dc87ef171121f627d84f30a5a21aa3e8c18703121f4240ac4fb0a0210943fe84190992072400187b90fdd1a1608e84fb0a020a9415382010d0a21e480b84190992000c81c8749102a20a243cc36509e617442e7857707e120ae0c381890aa6155401346858a0a0d94279842508aa190c34247658eca1d2441484610fe62f52414cb2304162c323b2c4fb0a0a13cc280800110561c5a362c05f00ba09ac06080a90096141427d84f30a02061403786c50eca000438b8b891786102c0d04765830a1d243f781a110521d94105840b17a9218663b820b17b91fbe5c5820b17451d265ec820b18c91b161b284f30ade16bc321854907e2173415384f309f614b455b426b8152012c3a4826b00b2017402f82df0d8a047427d85010992047c0ed820700051b163e1805f00b21fba135c7490152012c08e84fb0a0201ec36280bd10c20b7c20f84c9023e076c001820704d62ffa430c94906ee061c1b6818903920804013828f107f154c2eb47498152012c41f807b0ffa07243a4483f823a13ec280805900ba017c16f87c30c82134400187ef040e2f6440a8b0c8fdf2fec40a8b0e85bf414c16f4749884a415416fcc0305be2f22054c04b0af60cd405481e483e31fbc587415f8b32176a054c255203a022a025c7bf01920334045806f00ba017c054857b03ce0b6c02540a986ca13cc81180a90ade16bc321854907e21732054c1850fb6414c0d08c0317921ecc20387f280970324066808b00be017403780c30f7e0cac27985010af60f040f384a906da0ddc144808b009604740c184fb0a0213240ed81c501522d345ff8b1f15e62e84133818d02b62232054c2bb0152) (ReplayFast.packedGroup 6 0x137e02484de95ef1a8435d82ca95eb049c1828fb503552bce35d86ac95df2a341968a6e8c173ecc1674607871e0d4a29cc60b0a72181a575c38f12220cda573c2e9008a0b9a571c91107d12b7e1d181aa946b0e3c3118519066d06b61d181ac82070e34081498b946a00ec17241038206262c1664add951a242c19889fc95b70cc46bb4ad79d8638fc11e8cba95773ed41804a3585ca25fc0f245cd8af617324eec62d0cc1276e32a908293b3120428b83dd094127560a38143004d019e4e780670511273e14782890b3a42324e5c51d1029270e0f68d4a934f1ab434d8172931725fc58582e492ff0b942bf82e88f730abc3dc49498c2e281a49ac2210fa12446173857b0fb123f6356869b02dd22de29381b884e70e84139487d87523e320a5c527029606e243cc2171d3121c627f84f1094520c6285883090c303ac557483181d6065212ac25503490b4e1c582d3106120fe075900087d70fac468804304ad18862a6883e8c1f16742ec4487871618842e383e8802f005c0fe42b3890e18c430782b290770abc18f483184920dea417c05b029913862b684e090570a3c144859d1053017484644c189aa1302413c00f03f9043e7e6810f03fa019c26647f38fe62a6240ac38f1cbd203630e880182160baa3fec5910ab11fce50d81ed14c91fbe0e687d48c371954114837a83bb0e2c0ee861b05cd07d609b81f48fcf1b7c35140778bf201da3f1c0fb021a009a3edc47f09d11c5e1b8836305cd0ffe07b802685670acc1ff407780ee1c5a3ecc2e705d201140f247d58562009a3e8c447073e24423e6c05d03f91f0e1ad826e8b93146c2e447b9875a0dea3aec0410eb91ece09381aa8f6315643cb81fb06411e5e31986370ab11c9e22286f90dc111961cd84648313163c0c4405380a61c9a3bdc3a91f1d1d961bf8e7a831f00b40c7475980662aea3a4c04f1a851cce1c0819688430e3c210472f80ae32e238bc0330ef51c5602d8cf484a30104128470b841e1e5a1b6c3a90edd0b5616a836c845f012411746c587123fa2338c4251a6d01ae03587328acf01242b341978a1a065a2fec5250a5d091e06f824704ad17267c381a300fe03f22dcc0a30599147e57a8af30a0d003603e802b0019141609181aa89d310ac28484e88a0313ac27a845d8c3a3eda210c61707d10fd61c483a91ca10f8e7c681a0879f0e2c73b82e686af147c0d143098b92046a183c30906ae0c1a1b9c03f033642244e7436d81b617f219ac57b04a60792193c7570d7e117216fc4251cf109e602d80d902ea054a0c4c0d504f21c520afc5b10d09047e0d489808053047c025802906ee060c1b6818503120b7c02f805d00da0a240af83d10fa61db41938c0920c622dc49a81bb1301057e014818905be017c0af8c51163e30e43df846118c1057e1b683770052062416f805d051201b402d805f0096057c3df8bf316262f445b5832704ce058c45b415f89f61404264836d06ee0a240258335189a057c5b984b313b90cd60148409082a31543b68c5c85bf100416f808b129203241238fdb066a3144626840f18610cd619a8c39081230d219ac40508063182193cb97174210145cd418985be012c0c384fb09e60624193808b019214b419a837310ee009a1b9c18503422e3c582836d039240ec41d826717150cd616f8187031201e419a8825004d0cd61b681c9207620343d88b8b160a099c5c7432786ee13ec1b68501030a017c037805d00b601b414484c913b2363c5b28b6304ce2c0a189c0a70b950b7e00780370115057e0af8bfa84d700d42b6901483e3108483d41db8ac20f5a0afcbd904ce2c6a095c041079d012e02580288153012419a40778ce241f202ac59d04fe40e2025c18500aa057c0d0804b0f56072402e87fd1fa61f4a038c14102f9012e02a818502be0684054807105da012c03b812b03b607c45ea8bdd081210145ec87bf17a107c603882ed0152012c03b812b0ade057c85d8209178d057e054807105da015402584fb09e6057c03b812b084e1094296850509e6031c03784550eb1057e038805d080201540af84fb09e603341b9415f80960d941b683ba815301c402580a9196230a208fc059023d02a6025807105da01dc610856f00aa13ec27980cd185242ec054840100de0a9c1b940a9818e03342b790bb20b6109480b4071864e01b4193805d0096057c054807117d208446434071984201c45f740a982be012c61484fb01520c9c02f850105be109c134859309a201540c281a100b201741358b0d041a2c3a0afc5b100aa0db40c2832700b20ddc02e828900be02a427d85010bb6057c2c884d103e201bc0d041f1864e017402c81f105be1efc02f804b04d6308460b8407182509ae193805f00ba02a402a818504d60c4c1f781a902c222ba16fc36d064e01641bb805d0512017c007804b019e0f3c16f83e3061e209a1f1cbd9183608345fd43cf8af609540f2432780aa0db40258365076e13ec279808b006e0c9c03d840101920dce29583f4864f022c01b87d1129216e40c38189064e009c0e4837305bd0c9e045805506da012c1b283b7030a0f2c064807903420c9c1f784f310ce4124435432780960c9c60b40a980aa061c0c4805b011600dc2dc80a905be07247df87fd004e0f2c1e783cb00b6061c27d8501030a131c0a743cf830a01e43ea40a980b6)) (q (ReplayFast.packedGroup 6 0x15bc2b989d3101a2f647a885eb0bd214f476943cf8c7a19042ad85750ade15cc4e9880d17b20dcc2018bf70d821b0c3be8787079e16fc0668f668b7f18f4320855b0aea15bc2b989d306e620345ec840317ee1b043be86c30f0e0f3c29ec0cd018e0a1c66e843f13ed0f3e20183cf0b7e181429e8bfe8c0b17ac57a45bf8bd63ba229ec403058a17ac76f85390c0a0f4c29e85bf047a032466043cf9d0a3c4c7bc8f671dca0b144f083cf139a08dc0648ce097ef18f432085750ade15cc4068bd906e62fdc5fd8e851e263de40ecc03503b12fee5fd8bff8bd6391a5fdc03504d608e457a81d91dd12fde406856f0aea033406380011ece075c66e4bd99e6617ac2f48ec9019a3c9a5e6c035091e0b145ec81d8978b1e1c29c84d9067527d62d6859307f520ee0668f48901b203406689f513a614cc55b480d93ea0dcc4e985730ade15d4320880d15ea0a74519825b014e2aac23a80c90bd63c3a406c9f506e6274c2b78575101a0a741098a3304b6029c555847501920002406c9f506e6274c2b9856f0aea190431e8bf7101a28cc1e78a71065a2a3c31c8ab509a62ac45e48ab6901b15d42b983730c7a19042b789d313ea2fdc4068a7103a20cb47208a8f080a18e43b38e42901b190431e8575178a1c5c17589f506e6274c2b9856f0b5a00e441d807b101a2ac45fd8aab179a2ada5fdc5bd07a63b3241dc05900be016c02e82891076295c54781ed1d2e101474a4bf79c8e3b9477485e9058a3b7c53883cf019228cc11e8cc095eb3ae475f8bf7080a2bd475d4bf79d8617a475e4bd18b5a39e25c9c0c919792bd602f8fe495a3033400049f586e6274c2b9856f0aea18f4210872f0ef62c3c1f3851314622abc4fa85bd155127d64fa83d3155127d65c98e6486e7274c2b785750b5a18f455189f51ffa1084397877b07d22c3c4af8a69153a28a454d80ef03a202342de8d4506e632da50cc5111b91274e31e86410b5a15d42b7857313a6286457a8cf70a662b2250cccf70a662f4457a83bf1432031c1438a4515062b440e8847500012fce15283be97df13f427784a097d3148c7cb4be581de2e8a5f0c51709412f461538bd097ab01741004bd1870a39ca50cc383178a0eea4e9c63d0ade2bd42b985ad0c8228245ea8a0f17a2286457a8a09077e2f2450a83d31e6616f415389d294332bd450c88c51de62f2450a83d3054e3e9c4e985bd1e79286626c84d7142a28642878e749793143c5e44bdd8b7a274a5ecd0270a712f5631e856f179a2f4657a8a1a979b15bc2b984790a2241a42954bc9894213d42974af587120fa2561c765210a141230fc5ab08510ff62e083fc8b8b171430f83368fa302b43e8419586fe06520d7c3a3035d0b4e0ff81fd0a7e2b0a12ac18305a613c412a477b87262bd2395c50f0bf90dde1c2877a80530ddc01485bb06ca097225cc3991d210a161d184b880c3018414243df878a1caa07fc61d07be03fc2524bc7828242d2406c34d1019075607b81d48b47168c2ac404380860c7212ac38b05b609525e2c36906be0b9a5ddc1c717752f0e290833697830e0c81547b9830a1ee25ddc1cb04b1075624481d4898b037c18c84c50afa0baa5dbc5710aea0b9a3f7c38f0c220cda3f1c38d0fde0ba417381c70fc502860508026856315ec67541d58562075207fc0ff004d15e62bc831887ff00e41ff807a976b04cc41d4bb3856203dc07047d59f3e1f541bd4bb184ce37621abc2671d65029605283569333260c4cc829713191cbe28c872e832f02342de81969753331c0c68d58974f281c6ba8ffc96c30e7414e837d16c12aee12e80451f411f0e0dd90050d5e1bac14d81ed0f862aea50fc29d143d2e8e0e8829d1a712e8637286971e3513ce2798fa500952e7e4c981bb11ad23f60dd80e911f92e6e0778af715f92bce156837f037603a48028af305952aee1d181bb02422aea5cbc60107e12aee55d900496a30ab45a84b9383a229ba5c7c13d03f20c92577caef13f92e2e2c681e70af60fa25c4c4eb07e12bd62e3861307d1277653f88f509aa2a021cdc39b15e90c0e1ce862d13ba40cc1814b8786fe142c71c4b8182fe06044984b7f81561d4a5bdca4903a2277a5bbc1a505c6095a5b9c39d13b925ee074897a96df370432d83e891fb0e7409088fd03552dae0e88dc496cb07ec1924b6387123d825b0c2211d21182e156860a85ff0bfc0d54b5f955e03b4167426584ca0c025aac0ed20012d46110837d0cb100161c38004969b0cbc1674b499fde40b408b42bf8db6196415f823e968b2b442de8a448f770e4c3dd4b4187260dea59dc5b1166f15ec2e5460b86fe182c57e4b35a10a1d92182c32f06092cce1c28e88965f3ecc3b24b2786fe03a457b87649647038c165435d873a2774316812520690c2e1ce835d06152c7e25184a50c320c724bdc0ed12f50c261c983089637146472a460b81de182a0c8c3c703212c3e28e8b0e962f18543244b1387120fc2587c5c50c260f9a04dc51d02360fc42e085c501352c362ca85588fcf1854327472f8c2a0f9a0a5c3ad0295065e4c287e7032d064602b81910e5d1c661cc87189617095c13ac57b04e92c2615a837a86b315d40f342758076079a138c27506b209c216bc6390282180c16b84cc960b15d412d4b038c02192257ec37f0a1603bc0ca4afb8b7609623d9c39b0f65) (ReplayFast.packedGroup 6 0x114a027c9f5007603cc1ac84df009e20ec62b411f8192033412e404f81e6137c01d835906de013c02c84f900b606e402e82f906ae30fc08f8b6c86af101c40642f993ea03cc26f803b06b203341ab40f393ea100407982f907fe11641ab85752176311c2018c6e88b32f3406f4357926a0d5a1ffc0f313ea0ffc2ba8581126a315a1ffc9f505f20bb4079803b0802140c27881e5049a116406f893518ae0f1685d8c5e85f327d402780f306de0de402c805d0512177462f836f06f20a242ee8b2d0bba118463740f386de013c02c84f900b606e402e89f506f20d9c1e280c9019a0ffc079840d080e2de408f822f0f7e097208fc36f06f20a245e98b1517ea2e64133820f023d03ce4fa804f00b2017402d83c5019203341ff8379003a0d9c0798b7d19e209743df8b6d080a2de2079c6550ca6071c0798be30aea15642c88bea81e7195432981c701e62c942ba85590b222cb2079c6550ca6071c17c81a901e6099c6028c0b0aea1ff217cc6550ca6071c5d285750ab216445d540f386de0de414484f90372228c0798c051722058417c40f386de13e40dc898109e20d9c0d1892d041a0be457c80f3174a063416d8b5285f30dbc27c81b90caa194c1ba84ff038e15d42ac8593065213444cb899d05f20d721ffc4f106ce068c1b78379051213e40dc8b1917ae2dc45768bf9173a099c0d4892d114626040c68161041e2d1c60c87b518ad0f16036804e81e72df45f1836f06ea03cc611404f93ea100402783c90a8a153441d85af18f2315c2028c3e86af30fc2018c66809f0de4281804f08ba03240618086809f00ec200807b02b227d432a83790a06194c1b384f906de13c41ba84ff038e009c0688bf708ba03240618bfb05760ffc07081790266262c4bf89cf04ba15643e687bf1076013c6298c791802147c61d8b21183e2f7c2c88357005e01f41068191838a0642027cbff17ae2bb458c8c33168e071402783c5092200325ffc40515d22c545e98bf5168630540158b9380fa0714133820d03211176200803b00f627d427884ff1726137c22e889697ef27d4200850309e20bb406680c708b2037c5c9cb9317ee314c2018c6297ef103c2028c4e972730cc61b8409187527d6200850309e22e4c5ec8bf705da0334063845901be27d25fbc4010076017c03d83cb06f2140c0e38bf70192030c043802717f607543c64bfb86f20d9c0f081e70af609725fbcb9317b227d45c98bd90dde166c5868c6e97b32bd461f86ef0b3632225e8c18d17492f3628184f1015209f422c4bc58b9a2fd25c9cb93178a104c0e386530caa0f2c2ac859b18fd2f1620086b580be1ad25c9c40100be1ad457a840100be00ec1e581c70b46079c5f18b8d18ce103c63c4b8d838a0aec03d8159078a0de428180c301922c9457c8087009e009c1ff80d116a600342488c7895eb071c2ba8af48b47195432983cb0b452c362f98c0a9173011445c4b078be6303257ac6550ca60f2c586428185021772568c5cd184d0f5e21f83d68b9b1954328824f0b9927d64fa8c3b0822318a4fac413082a30da4f6c90b13d726c40dd896693a718d42634935926a102c2088c32926b313c2038c36907720ec203840d187520ee6298413186520362028c788efb306402b8bce8e2f2f6c02b8c4e8e130f8c5c646ef8caa194c0e383c90b021562361c3cb0caa194c0e386c30ab2160c2cd8e37188d1b0e2bd857f0d8616242f38be68d87179c6c28c948c832e345c8870b160d18162b0855f189509ae2c782070e921bbc13545bf8b7e101c2068cce8b7f332c2098cd68b5b1584203903e8ab70e1c0ce453d815a24d2255c38f0a26397a1e7c525075206d20c4c20903110dce02d803909550bce3a4843d0d021b32162c0d3001909f6126822e83b3163c81441d784fa27d40ec81d7079e0dcc2b986410bd2033478284051df109f60ec81d70aea17a4568863d0aea15cc4e9880d03ae07644fa8373079e17a413e82f3058a14f406680c70a66333411e8a308a7b18f43208575101a075c2b7877b13d61c5c1c580c704bd0bce0668f2e84fb17a4202827d019a3d3213ec5e9179a2b420ecc1d7079e20341b989d30ae615bc2d686410b26076477f82f304fa1d9c6d5863910521df44f642f39e4610240668f2a83b3075c1e783730ade103c20289f51075075e29e85930c7a19042ad85ad0aea15bc2b989d306e620341e786c30e121afc0eb87670c7220a413e89ed17a2274c406863d0c82156c2d685750ade15cc1b983cf0d861c2435f81d70ece18e44f6853d0b2620a413e85410b7e07642eb8f1883b30bcc71d81d91d6914f62c9863d0c82156c2d685750ade15cc4e98373101a0f3c36187090d7e075c3b38639105209f42a0853d0c09075e5c985e90bd62bd45ec81d71d8d2e4e5c984051e1639bc0ec8f5e97273c8c77f8ecd1cca10246738f2b0192334a361c3cf101a0dcc2b9856f0aea190431e89f50d862e4c77f8e651e7e0b1419d816d1bfd2e4e2028f0b1cde2f347af46c393ea0f3c40683730ae615bc2ba86410c7a17a42f58af517b23b1c7208ed1058a075c5e286c283af39040eb8b9297b310147218bcd1db52f4677f8dab0efb0bcc75346058bd6175c76745bf8b7e368c6df81d91b1516fe2f585bf15e914f62f58af513da14f417985bf9b322f346c0453d8bae3a6a1e7cbd1079e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc01783d70e461a042ba875d15fe140c27c84f109fe33c411980c1087a2caa17cc00d01e60b1c2f28c9080ef0aec03b41ef83de30fc32a8585188d07ce32a86510af6093c2e941ef801a30dc0a68461188e2c540968bd3041e03045fa414d801a053407986550ca207bc59b8c4283df00340a68c3703de179461f41ef8aea053432a8653038e311c2c886210ab1053600680f3009e195432981c703de07cc2ba814d08720be4500414d83e615d40a680e3001a013c1e388710ca61944313863d0c860aec6318c75183a124400343c781c613c432884ff09520ffa0f9c1ef029a038c00680f309e2194427f81f30afe12a41e385e507ff31cc24a8a14878f319c6458439092a282a0f9c1ef001a03cc32881f318ce10e450741f383de17940f78565001a013c1e3875d15e207cc1eb43c783de003417bc5e717f907be00680f30caa19440f78b3718d507be0a680e3001a03cc1f6804f0caa194c0e3887105ee15fc1e384911406207c0f743c78caa19442e58c7c85ef05340718871001a0fb402782f70b4a10a45018491092a320217bc14d01c621c400680f307da013c17b83ff092a280c21482c7078d0bde071836709e2022421d81a5141624ec24a80ef01d6322c4f288bd069a0bda0f9c7570eea16b20a6c4f109fe053417184a103e50ffe64a812b16010be640d82f883e707cc0a6800d05c631cc3288c63091e28521ebc02f07ad0b1e32a8651166d07ce0a682e3001a03cc32a8651058e10e40f985750b960f1e2ba86550ca6071c64a83c70ab2164464843c7903e123c63e43b788c22ca20f9c00d07da013c32881f2862311fc343900085ef30b440d86550ca60dbc1ba81c70aea15642cb859306422fb464f82f513e10b1e00680f31036013c50083ed0caa194c0e384290aea0be20a6cb4f001a0fb40278651038e05342ba81f3885228220a6c3ed0caa194c27c84ff029a131c5ae84b1104228140f7c61f0ab1053632a8fab16b1003602786530ca2147c00682f70b0e05342bf82e310e2189c16e82c70ac2402c0db8773167e177c6eb80d516620c445ae8fbf1672015c0f781f303b20bc413184ad20ca2d62188c3ed0caa194c27c84ff0c5212c430784c710422ce48108b58858f05342bf86530ca2147c17188710c4e0b741b3804f001a2d0c60a816b05760bdc2c384f11f0e0b1c62190670eee3fb419d42c797320d9c1b7812b0b9a1144574414d85ee161c006851f009e13c427f84a10c0a053462585a90ee6177c6eb80d516da0b1c24983c716850b1e62584ff09e212841b38375078e2d0c18882c718290c461bc836f02f20c4445f80c3019a05a4320414d8a3e0bdc2c3800d009e0ffc0a683b70e361dd40db8757203200bc0648ad8876f161c1db43ff87fe193a1dbc1b716b50bde006851f07fe0fb427c84f109fe30fc1db84a11916123c17b84d1078e13245be84b3142113466118c8b06ce0dd45a982c785d20b1c4f343b787fe147c32986510afe0b8c438862705ba0eda006c51f07fe003417183c1076e136c2688b3f0422086459c8b3d19622d6226dc3ff0a3e003417183c1076e30541088219101a2f4a268c04f07fe147c00682e30afe0f041db858710e21bfc248871f1bae035426884db0ffa2f3c10785e315a22fc226dc3ed0caa194c27c84ff098e30bc258907510fe1df48108c2a89a3013c1ff851f0076003417183c10b1a0aec1db85870dfe1c7c6eb80d50922086400384d1019a3042268c21904221ff426843b790e230fc5a98491076d001e0b584b1000e1c321dbc36709f20dbc27883bb0a5e2aba006c03b0a3e0ffc027836709e20dd427f84a1001a30fc64582f7076e2df41e382e903ce07842bd811e878f00ec1b384f102ea401c06481a2876f308c24783ed06ce13e41b784ff023a12cc0b284c90b1e2f8c6448cb1076e2ab217bc569009e05345a987590e3e1c946eb8fdd078e2df425982f6878f00ec027837906ce13e41b784f100b60c440bc8be300f6030c06480cd03b211ec7c681a317f62e942568151067a27b2006c51f009e0de41b785870c0a003462584db01aa2e141e3831117da03341078c0c878f00341e344db809e1cb43ab875916b605341e3cc2d042208645f68c0d1962326a0a6c45d05b615ec08f8d1e801b147c27f84f109420fb427c800d023a12cc26480cd0be219445fa848f15a5003639884db0a3e13fc27884a10eb600340a68bcf043203345e5414d8422083c0668bf0801b147c32a800d1f562e0a006c03b06f213e41b7805b062a05e445c80c3019203347c68bfb0512053415d85dd01a22fac1e381c500ae083c5888b3d17222b940b4800c8eb7123c2498b6d17a62d0c10881751172305226dc4db0e630ffc322431180ba0c4406180cd139e1f3226dc5870a3e013c3c78fbf09b603543da44db8a3e1e3c02787311fba1ff43ad883b091e136a41dcc15188608645e2475b8b0e179c3ad848f101b311c6588bf48eb71d6c0b2816317291ff67df878f0f6b2da410c8b6719622e0a26dc4b309b505960b2875a8e3b0bc425682788c1f015c38e451f87fe147c63c456b84fe183a28fc5f10bc630042e68c7c89a32f2c2e685e317cd1176022856a88a7326c1718b5887ff15d402784f906de109c85d835981860f8c5d5435799e2047e1bc8367023d0be62d5855881e7140c27884550256) (q (ReplayFast.packedGroup 6 0x1ec0ac83731ac234f4015808f0d0619bc7f686f106760ce414f82bb05e2098c16940598076099c38586cd0de6179c7998cab14b1014e01d85a5038e0fb40a684291032059402c80bd00f6333c6fd81a1034e02c40fa80271b4e034479a812d1d46014c77d81291a7a24e408f82cd03c105960a68d1108c23c9a0a6c0cd1d92032466780c31a223cd403e80511bf6161c01d814d00f201bc23d816502d63a8c38587210da206a436b8da70bce0fcc79984ad1f420cd438a81510d4a06744f6416b987230ec2ce87710af6179c79941659a2230e461d81a70e423e9c751859d0ee105366888dfb0342069c3908ea30b3a0174414807b0272081208fc11f1d9217cc793411f849e033479985e51e4d03fe21d879281e703cc6bc84b51c2103ce25984b11afd02be0578d2d091e34ca057c4930922380a054c46119dd029e25d898680ef36b40d48d16809f056468d807d1c32360c6da804d015e1a3434481be809300d4868400d8a262c4a003c6530caa013c00683c90b021bbc024807718c6029c60e8007091a23445e68bfd0152319c079902118dd03ce2678bdb0432313c84d8c750b3231ba054c07700920034003848d11a22f345fe80a7183a318c377804f15ea164c2cb8c4f18ea0f545ed400780ee01240538c1d18c60034377858309be0aec02784f906de0dd427f80a918ce2bd42c98597189e31d4263832102ca001c5ba8279169502a603b8049014e3074631800d0dde013c05482e3169605ac637859b0b3a166462787170e1a31d2054c0770092318c00686ef09be0aec02780a918e5029e024807718c6003426f82bb0dde160402782dd08ba31cc5a58493014e319c054c55f18de166c2ce8599189e1c5c0798c74814f003426f82dd0b02117427884ff094a225c2d586ee80ef003411787bf023d0126024800d00ee1bbc2cc80a7192202a4586407780ee03fc02485a503b6003203bc0ff001a160427884ff078201da07fc04908da00342c083c90caa194c4688bcd01fe408458640ff88da00344688bcd00922c34236800d11a22f3402480ff0be6300207fc00d0b021bbc2cc846d11a22f3402485a501fe08440f982e308ba192a07fc00d0b02133c377859908da23445e6804909be0aec027814d01fd08460068581099e11b44688bcd0092013c2498b07029b0f042f98bf917e22f2c0a68c1083e717cc59e40ff960e157c2f98bf91796304402b80f38bf241d481886088093029c00686ef09be160411784f906de13c427f8211009210946428c5718f204ac57c80f30782117412a8c8b094a2d4c2498c890b32323426384b117a225e2079c00d009210940538c850152301463c821118ae1bbc2c083c9009e19543298c23049a2f8c8108c8880930844236800d0dde137c024889708b203cc07f827d021601ec02c845103e509f61b383750c3a0ba2126c20d213632342cc8c8881e7003444b80df0b0213fc1e080f2842300341e88bd881ff315c2c88c5e814f003411785bb06f20d9c07f825d014e02f422840a7801a08bc2dd837906ce03fc12e80a7017a07ca053c00d045e16ec1bc836701fe097462f800d045e106405380de83e7118459640ff801a11b45e688d104fa116426f83c906f2140c27884ff038e0304037808701fd076e7fc84de829b084484d40f388ba423a03bc45d0949003603b800d15ea1954126407780ee00340a68c5701e6179462d414d829a03cc32a8685192103ce03b846d01e60b1a0a6c3cb00ee11b407986550ca613c427f81c7029a30fc64484390b3615642bf8c8b18f21284247846d09f213c42968aca829b179403bc00d00ee05342dd81db06ae315c02784f906de10742ae835883b701dc2f1814d801a05346198c5b18be0ac4119812b15da00bc0f98c570ac217345fc804f058e10c40ed87230eae1a043ba843d163204b45eb820f177907ce2bd81f2849b161462f41f3884e0f120a6c1c707962bd40a68c3f190a15ec2d18be30076017c20e8b8d03cd053632a8685019a05320f7cd01203105360a681ef083a41820f7c04f09f20dbc0f7841d01860f8c5c841ef809e13e41b7820f083a030c384414d988e013c0e3814d181632442bd85a30d8505363ba8757009e32440958aff005e31fc37f901908a501de0068c4f05ee0f2c32a8653038e15642cd8c6e801b0034079814d03de0a0417c8c67076e31cc03b824d03e62bc402081e505ef3e9c63741f3801a03cc0a681ef05020be463383b718e601dc1268c6b0caa07cc68f82db183a084410c8bdb17fa15ac63741f3887e31cc278865109fe2d2c2548495159901de027812b0af607cc5fe8219041e30745ed803b0f1e11745fd8c7500ee2d2a126c281001a31ac17c8c67078e2bc412682f6878f0a040068c6b046607bc17c8c670ac2013c1bc8367011200bc21f83d704ba1c8c34080c1087a2c721dbc655078e2ff4637856b17b608441db43c784320ede1e08c1c85f30a040068c6f0caa1612140c65505f2161417c800d01e60b1c1db8c85050217b4602428185020f1a1dbc3ff001a03cc16385e501820eda1ffc00d01e60b1c17c837906ce11441ff808904ba00ec7d381e488a319541bc836f0bae17742ce828887ff053409680bd15ca083c57043c788c22c9217cc00d03de03cc1638c9105f232241e385ed18150f1e2ba82c7192210e42b2804f0eba) (ReplayFast.packedGroup 6 0xf9219fc483064607f2193c0d902ea00e4193433d889634fa19dc59f09910ce62cb882885f32e7c4a642f781ba14d41af8f8685cb0dc41b182e48143074412040998016026405042dd801602743bf42db801600e4013809502210b4e4618a1309aa285a073c00b0af6039a166c01120a10b1e5578ab309aa242a162c33f03d50ac605c8752851f0894151828e853f0ebc714404f8a4e05aa005c04f00150a0619e8ff684fb2ec46f342678146095a131c381106109561d18504849b1cfc1268213042a081c74e424d849a082443c424f853a3bc2126ce9304163b020b5c0b902d5065e1c0819684970fbc2314211873e2b0a100c33103a20ab4593400b90d6002c3f58201110908160038770837f02947c981be84033ff42a98545133607d67c985ce804b11c47f9401da10a2bf200ac0cd0851002e0c5800b0a9a009400e801503ea0814421824b04220d3c1a28111104a080442e829b1385084612583b5052a081442181f510aa0dfc0c5817f0016154c2a685450421092e2a2854d0aa60efc14a88850712081442181f510aa0dfc0c5817f0016084601280150bb60a9c41281e7106e07441108d47097204441a1885c840b0a941d381f510aa00741df83bd06560d3c1a283630f9221744e788fd0172201a0fac82503ea0d2c1c185451b3a0efc1b482a70fb2185c44241f5840a062c01280150f92044c0fa834b0706002c69583311d122172102cfff110907d60c587df03c30e0c0f0400b83ea002c3f541f581c63fbc44241bf8b9e3ff2005c00b0f92038c1e481bf01d2129c30e8854834b0e540d241f38c2e07961c782e88017002c03c887683c30ea41a941bf910203ac3e4404f8a66013c2a68545037d07066ae8f0309c23c5a0dfc47b0b5d013e02783cb079206fc23d8428837f002c42f411f8c4e193a027c04f077e047c299404f809e14ca08fc00b08f60a5406282a5054e0db441e882d0ffe068429e404f88f6013a078c11f1da5013e1a7801d002a01ea005c01d002a100403d804f0a9a151482581bf001603c42068405009e151400a83c91bfa033406180c919ee3b2c6898cd102f205ec1a48da91ac6079c0e08e6283b70ea456341bf90d606fc289886e837f03c4297852307de219a078c1bf01e1071676b8e43047a32fa078c04f07960f243e980f107920f2c7908c33080215342a2801d002a033406180c91d8a343c665807b038a39740f387711d42083c1338813101e0d245e041c587920f2c762854d003a0854216823710261af440585df070a1c2c125908d1d4103c6200801d002a01ec1e5800b0826315c1e487d3009e15342a2801d002a03c478481c5019a3b54109820d1cda1dc475641c58796002c2098c5707921f4c027854d0a8a007400a81c51cda03340618ed51a32204c0f3877111f23ab4133880e838b0f2c005841301e2013c0e28ead0a9a0f2c00e80cd01923b5466c8813040208dc245880a81e3002c209804f08020f2c0668ed50796382c06180c901e234620e2c00b0826013c1e581c50d821bcc0ed8ed50192030c66c8d19046e2b3a0edc0cd009d07161e5800b0826013c0e280cd1da907161e5872901923362027c00b079606fc02784050826103c7a340f18796336403e802f0a8a0f0c00e801500f619fc0948daf1ad203c402680d3031a07043478e6d0cae079c16687a880ef149473e404f87960f240278f21082a3c72027c40d08123ca2015c3af06a9002e200854d0a8a16bc027800b000e005400e854d0a8a0f2c1e487d30ee201dc0e28f311d46083c01541c5802a007420083c900ee076c06180c90016001c2a2854d07961f4c3b8804f00f607940f385b9057605641e184071d62337c68d81c500ae163c0f0820d1e2205e41e082db1b6a3dcc6b684950589078668d807d1c321f3c390818d011f360c0ba8d6c80ef00540058007003a15142a683c907961f4c3b8804f080201ec0f281e70b723c7c7a78eab0822083c2c48f450f9e03240618cd71c12345c0c6807d1ace1c840ba8076809f0f2c1e481bf03c23c7c7698f4f019a10447a2400b880215342a283cb009e002c2d78f4e80170f2c0278e6b07923c7c01a8015003a100403d81590a9a10447a280c9019a030c66b8ed31c12345c11b842d00fa1af436085df0d021c2c0478eab031a42341008d6705e2098c0ba800b1b59013e1e4804f037e07860ed80cd1dc6101c764404f880215342a285af002a0074200807b02b215341e583c903b60324061804f03c2101c2df8e611bf63444016807d046e10b435e86c10bbe1a04385808f1d4634f4846820102ea0bc4131800b1b4d07862a6801d07923cc47418cdf1a3608dc394826b0d823ac4379820104c60a7a027c015003a10041e481db0186032403d854d03c23a0c66f820704263ac4788820102f2098c02741e1880e085473041db83b63c9c2038f6483b7102c2018f30837f10042a2854d0b5d05ae1d78f8c82cb0e0c1de414d8d4e13a208fceeb09763652053c5b10b6a0a3a02cc53f20dd014e02e8128805700ec029840108163c9c06480cd0186333c7648d1100b23a8c0538efb00560ac40f081e51e6614fc11d88290d4a2732053c05d1a2237ec1f6867f0f1e369c3cc8f37099a06a4053402b846600ec02e807b1a2201f46fd8ec9065600ac6d387990352260c1c2848b04961f32015c03b00ba))) (q (q (ReplayFast.packedGroup 6 0x17cc712426b8b1e081c06480c3195233bc11b802d0e920bcc13586cb0862381435f86710e2638920ecc27b1c3d015e2c78057064e1b2c39690cd0e3a0762250c4cd01e6281200ac5a5002a107470b84991bb6082c6e982ed0bca06f224cccb11c550ade31982b70645124e28580ef0931122e1ca8bc287cf15c42b783e687ff06cc0d884eb07fd054e008800f02a500a60c383670051094e071819881cf0eac1b082b5056e0d9c07341f98756089414481f90ca20e4c1298367030e2c22129c3930ca20eac11280291ff6039a003c00704a5116614c853c889b0d1c25044498a3213421dac52708b1007e008801e85030e9414043b38a3a17121cdc0070b15020e2248082873310742ae4391873e2e8215fc37d057d0c6e1cc87c285af0eac1da429787222dda142c181050909f61978af284cf0e6450f41f587423e420e6c6511681071e1c281c683970e4413341c78aaa151c0e581c703e906fe016867d2029069613e8cec803719442aa854f0392073400d8869071239fc0d28e89037e2104411885b17020a6c27981ed1f3e176474d82a7076620d41f98b6110a506fe2aa8547037d07061a082e6803712ac00d41a5830a19440e0418d868e0b5a088c493194e122c65182391949008629081a4802739a400983a900420e9c3fa87f10fee0e943fc87ed0392071c14b81ed03a238ba010c013074e044442283a700422102088c18d02210b6605682d8831b004c1d28397003606340c0885b16a220d20c6c01b10a5044600983a5072e006c373883510b6287c411401380260ef2011ccc5031a354a009cef30706006c1c1838710a620d401180130222071c3e388230fd203a45d143139cb23b0c11b8cc883830ea41c48f9e80370704009801b060b10b403d41f597760c4c12b41c1804207020f8c0cd0a6507064ad886c82af18b41cd40d78c5a0c12010c51300420e547fe8533034611347fe85550a8e07d2010c1f10026008c010811102ae035c18d81c10f82218c1c48e89103a2164234c33311f9070628981c108d2136426a8dc90a6611ec43944698382144c6e485330f8a11ec26987bc838303bc0e0431b8046004c010811101ae055c0d381f10a26006c3d687e101da0c6c6e487e5029e048c69140d78a26185425280d70d6d0c6e26c84d50fba1f9423d904882af144c18d85fd0f95035e0ab80d68637008c0098021022207c42898dc90a5e136c29287af1006201407484d50383413c6b741578e5e185422584a681af15542a38b1b0e5e0e4c2e740218a2617f425481c101ae0d1c7c480210756137a010c5550a9e006c01088390bc202ec0568d0c81af144c6e485fd09c20d3c43285131b9217f4270834f0a9e155c31d80230036055c0e0852f1fa213ec29981f10ca2072c0e3831b01ae0e4c7cf83b10546032412b431b863611a470f84bb1af511a623d83ef03410c6e6d6812710ad035e0e3801b0a2637242a78fd101ae14cc079847908f6068423484d31066074440e40d781ae1a4c73541c18a2617f40f884a91b9214cc00d854f1fa213a440287cb02b2004c01181c706be2c6c1f88fc11006046407784f1068e05f46aa8d3b1aae0c6c3df84b107de0702278c8050a9e07242ab81c70ff2138431d862d0c8635246b98d4f04161fb2274cf850ff512a619584a909bd13862a780130036008c2ab81570c7605f458b811889bf153c2a381c9038e14cc7c2847b019a16bc126881089530cac289854f0026006c011835f16363f0408c8f830a6605f40ab831b0c9a109c13444a18282180a0f8c4a10656144c0098dc90a6612a43978615179207c432744a98a2614bc29287f7030214cc2368851109e11fc25483951ffa068c2dd8089089a2134284842b10e912a626f80130036008c08c84a902f9137e3fb80130036008c3db814f022e2d240ae81bb0fad128600d802309421edc26787f71f0621440a7812309b6213c5a484d50fae06ec6bd44db8a26004c011861504da04441e544d18c2a3e2a267c5130bf9128628984a10bfa1fda250c5330a26153c00d80230aae069c6e4885109420d1c7e888470c76055c31681271b620fbc26844a189422c6c427853310a2133c26984d188f6212a267c851034e006c01184cf095312a40ab44cf9b3e049c42384a99f122122250c3891091125667b85328927122c6e782371bc9122e11e823b1b890c161568304890711c47c044698a1e18541f383cb1a7e2f221fec3ef08d108b611683fc88bb0ebc05c81b088a70e1c28a8cfb08a63e1a22cc489028a132a00fc01f00320f22229c3cf08220db2214d00108521412073c225051e0a8c1448f9d01ce095a228c3ef097d011e2528047094111061e984408873269c0d5442d88f614ca214c7510d59094e124825306f5104603f803f0015102e7c683ff86be068a1f9c38f07c7185c57143d78a920d04157854b0a7e0ed21eac3930f761dec7e085c306ad0f462c88268809315b4248804880cb01941fc43cd8b62166c1ab4287850e159c00043cb8ec238ca041c5b301060f32005c00b19c50f2600587e2878f002c3f743c580161f521e1c00b13a9026e005809a876f002c2e443b580161ec21bcc00b0f2d0dd6005901281f3002c07c436f8016184207ec00b01f90d9e0058fca80c3002c0304359801640ba1abc00b0ab1009e005802686ab017c3674353807a) (ReplayFast.packedGroup 6 0xea47d78fef025a06d210ac095015103ee244814501f62222107c133027a03e2105c3ff041302d4058801a825f081c1d6851b03623e340a184f701f204bc0fc4207816a0912101c0bf1ec107e602e85fe83930d040e441f783da0c1a0f7d047099218d417741eb8b76180424541e58a2614ba0ecc5130a61004e151801283930abc0f241c78a260cda097c0f9025e021a07ac0f501f1070e2258578837f060c17b8506837b0d2c7ff8114836f0a2c0608292833708ac043418f9f263fd402c8ffc831307446e8416782ce062444980ef121d062607480ed12d9059e4ab88ef01d629d2009c01303f100a60098028825b004c208412b80260f32094c01307a903fe00983d681fb004c22940f980260b7204cc0130131002e009800a81e7004c1e340e780260f0a04dc0130135035600983b681a7004c16b40bd80260de2054c01306e901fe00980f880c3004c1b7405d802603f202bc01306cd00d60098060804f004c1ab401b804e004e00d803510da071c009405387620f12026c0ad006f08841394035803607c44414033869a0fca018c05d007615fc1024015806638940188e05002a104c70f4015809a37a401b80331c4a00542c38e11083a12a200ac04d1bd200540188e05006638942b080350be638ac70b8399083200c470280331c4a15843ba875721a212343b98dd7002a00dc20e8e1f1c2207bc3ac80d51c5a34d46bf8175064e03643398dd2806b00c470280331c4a01346f4802f195200d40958dd2809b13cc01985ef1c49005600a81bd1c5600cc712804d1bd2014c6ed820b05da374a029c04d196237a2026c0331c4a2eb45d7820f042a08646ed8dd31bea00ec19a8202802b00cc71280311c0a00546f4820f042a08646ed8dd31bea013465481f7025a33ba026cbad175e09441018e2a802b00dc0188033002a389201bce1f006e00cc71280571c22161c0188e0509420dcc0db8d34806f00dc6ed80331c4a01346e982150151013602b8e11006e376c0198e25006200ec0268de9043237d470f83c10cfe014c07984a7015e1334560404d8182013202bc0370a05013606681c2806f01340de80331c4a00dc6e982ed0be237a2026c0331c4a179c2f284f31bd100de0198e25041600dc3ba804c806f00dc70881bf1bd200c470280331c4a1d5c2688e170f2a031c654404d806238142b08bbc809315442e74037837e37a427981bf00fe37a2019c0331bb601346e981bf1bd2012469a8037018233bc02b8129019a034a02bc0331bb601346e981bf017a37a201bc0491a6a01346e980370066376c0188e051bea082470f80e7083e38440c480571afd039e0268dd30066376c6fa8209009234d401b83730f0a35fa024c0331bb601346e98037006238140248df50412076205ec427083e385c708807f88c203046774049806e01346e980311c0a387c02487250f0e12443218e2d059214e2026c04d0b2238aa026c6991c22400c2138e1708c233bc06085f51bd100de0188e050802387c2028e791c2100ce0188e0500fe34d40198597175a0e6c6e98037195204b4677804d015233bc6548e170062381421d8237087a1a04391818f081e387a026c42704d206f40668de9040e00c4702843103ed00de06480bd19de017470b8037009a1e2c708404d9afe01340188e05175a0e6c6e9856d0b2e20a4178807f1a6a0fb42018e1f01e60f7a01bc037006238145d6839b1ba6165c414805d00fe34d41308df519ca38442018e1f04f6084c054c4991bd101fe2cb81c900622eb45d7807f095a017441480390ece387c33683ab01e603640ba8715062e009c0308f8d045613d427584f706f6021c0cd82db05c2401a03fc07f0152109c02940a99c2e01fc029841f1c2204b4054407f8392017401c866d00fe0dcc06c8427083e009c0598e170152384203fc05d0cda165c41483ab175a0e6c6e980391bea07240188e0503d60c8c15a802701ce1004213841f1c2e38442308cef02ce01fc6f48ca9042603fa073c039039201742cb8829056a009c3368bad0736374c70f80311c0a02cc07384e107da10142668a0514ee074451b4031806209ac71240318062108c70b83551c22118467780c105e5106681f8e1086ab0b7c20c80311c4904ae09584de85e717cc6f440318062127c2d2864481a7017c17940319c3e13c46e980311c2209ac712858709b6158c2748de91a6a034c6fa83550dae1de42d4820b0932376a1aac26b1c4a161c01e84e91bd203546bf867f084603040e1c0a91c2d034e10b853a8063387c2788dd31a6a09ac71284e91bd200f426d8419006237d410b853b0b060d52018c05f018e32a40608cef00fa01ec2b18031038619fc6bf80d3009a13fc1058503a0c2376a27fc817068e199c3178775177a376a26dc26b1c4a103420a84db1c2113ce0668e1689e313a46f482ed037a09ac71284f10bca385a278c4e9019a37a2096c12d1c5513a613585f11c4913868308e1089bf179c0de42f39c22118470b426b884a15cc85d8e2a837f09ac70881bf1c0a0b7c71284df095106fe0df84df1c2d06fe0df8cef04d638447158c99083e0bca26fc26b040f134470841bf84d6384402f81bf1c2e17cc3c58e24837f06fc0648ca8837f15b41358e11040e08dc03e81bf0876136e70b84d1873238aa254c5f31c2d10c62028e1e84d717d41358e1685e7)) (q (ReplayFast.packedGroup 6 0x169c48e8e7f0d8a177402c826907ee3d5a022c42d008a11d40a682a500ca0efc1a281511166236449388c512020fbc14e81271b25053646c88b3076e23aa022c42d071239fc3628fff1d1212ac2ee85bb00b209a42bc83f708ea01141f9814d11aa228446382d91195053623a83ff076e221c45788ad029a22921ffc88d11b6110c47243f3819233fa193c91504a7227446c892311ee11c4193844280ef01dc1eb82530a4a079448642539f622414454890d1122060428983930a1a0e8c1f884ab1b920c1c30088ed1212241c215847108fe19ac33486630ea219dc3d28fe1092501de1eb8253120a1494466890d0a2601dc25588911b9238cc4768909029a241a129c905121a0f5c28983f3119a22a446f85bd030210ac23884ab08163724476889112120df4286808d029a21d4222890708fa1d0430a86a704a612921f9c90511520f24466424b885611bc125414d82fe38f423f814c87af242c09682a1121604b449488e9054e3e4c44d85dd077e06f47ff834b1186248447a83d5853603bc6a8412d825a242c73f8928825b235c474891b0b7a04b444d850d070202344c286e10df20092096c8d711d224a448583d5116204b4745892511fe2dcc3d186eb04ce230a1eac91b079311c41db4305855a0c0a173c8dd0c5a239a113c88f0c5a22620ffc2270f65019603283f682af0ab40ab40558db63f1a01fc2e7007e246c0ff838900aa394c474405587120c141d4837703c23a247de88d711ea230c5b788ff0b7a07440f68dcf1b8601546e8430585da22c217bc50d0b7a0f220ffc90b007f0b9c17b803f0542003415383bf0bba190c086cde70be2388201fc6c5001a15dc2e785b100b212ac7ff8e7f007e0454086889511e2245c0778d30821b12ac7ff811507123a240ff810d118e222c46488d307aa03bc694410d821a0a640cb82210fa20f5a01fcfff095633fc722803f001e0c121ebc4cf110d0bde17383f307fe233448288df032e224403b83d6821b16f444682f7021910460658e1487ff241446685bd07fe102e71a88a90302144c13689071f5e37242848089121210ac238887a87ff224428683c885ef1a8c286808d05ed0fce1f9890480cb01941ee42d5844a0eac16a43f385ce0fcc21683931636144c7e083f10aee0c64481890707a6177470043f385ce0894289812907262c6c7e083f10aee0a8c1f5842d1206241c1e98ddd0be238042c88dfc87bf224448380ef11d90f762cd906105190f5e17688a885cf0b9c48643d5919607b445a42e7923a0b9c2e888d9064e231414e8de5054a177471342e7923a0ddc15082e711650f26399808d071b1a8c17bc6d300490b9e17688ea8457017417b845c800f28d431185b505ce001c7eb41f98a32188c575414ba10a098a097c22b003503e61c38e5281cf0e0c744401f871a2b9c00f83c901f208240d184eb02950356092862d09810176103812f016203540fc805d06c2027407c80e70909089e35887a516e5073615783ad030a0734113838b0c360f520e4c617039100861be829d06660744050823f01120d6c01040a1853a02821eac3410c2e077457380bd01ce1e221e6c2790365019e05c806708b90bde81687a71fdd052614e8b6a828b0cbc17b40278b3a22dc0a2814907263ea401343cb854a3ef21e3c3ab204900865918020876f0a64110839f085625421bac3a9054e3ef20e5c36b03950dce08a8d30845f08bc68f84a283970e1c05181cb1576156a0fbc33103ed0c9e2de88d8845316f44ca41df86d22442013c05705e6097412d822906b2077c013431b877a03140ed426b87260eda12cc51704d5013614c804c842b17b41ba421186fe0dca01bc299006d06f61a781bc81af0e7406b40ff875603fa105c3310635035e09280d683d3143c1e541bf837608420dcc5bb0e5d04364638733111903ee0758a6a8153149c07d810d013a025410480a90365043629380fb021a082c0548209029504361c6810d0339020e29386511ffa14847d7902d010606fc10a414b9f1a0dac193840a808b3d2c7b484071e5901060f480450082008200bc063002d043e0c6810e802f052c00b81b8848f037c123825886e315bc58240e186e203841ac41b98296209c0dc4087844e021a1e2c03d0072128a1dbc631076d0cde1f483370c910f0e27684eb13a50ede31a863f05e60fa2072c53f01c90ec62a585ae86f33b847b583758bce3da20c3c1870d8d047e2fd811e80d313b41ab8069098d0dce15680e916990ba65448a8707a62a120f9c61706e607ca162c2af0c720eac1a082c50f120ba41b9cae7200d0dbe179842083df2a744af8afd14d104ee09d852703dd0a4e1c9861305250d9e5e3906108990d5e276870086ab0d6404343378c620bca193c4ef010d0b160a082c4857304fc15c42d5856a073215cc1350035012616a82b90916150c024400f8032003c08b43178e5e2c5c2e080bc860f0e4c58d42f781da05ca179c5c70b86009a178c0e100350bbe1d38fbc84cb1aac35686590e060992176c0ad088e3f6424142eb86962f02170c0ab0e090b761528ef285b718d4324428b8c2e0a2a16bc6350c62009a164c0e308910a4e2e3833685170d34324427b81ce06c20dcc527015206e2139c0f91f5d09ae1ee847717de1152130c34d05d50856293820903660854205424586d6021a096c52703b6) (ReplayFast.packedGroup 6 0x226c7ff8921022a230c5b78be480ef01dc54b424381fe0e245b780b50bba062405941f987120f8a0c9c2630e662b2a0c6ca0d05ee24f20b9ca7d1492065c4ac415f9d1603fe48589b102be03fc54690050d561a7c4a4896704c605c63888aae81ff057c1c789b112160abc4a48967048203fc55983410c2e07e416240ff871e0954355869f01fe1ccc04d8aa882bf26c41d1890b14de0df40af8a8d065e4014355869f02e2259c074818d04fa08dc0c94171a00a1aac37b82ad065e0e545038b1b0c022d7a0afca6f1362242c0b8817312ce03a417b8aa90a3a2c3c4fe81e303a2349c6e881150c2a1204397804702be42d2120c45914a905ce537837d121619440c18395008218e422c8a551ffa281c58d85bb0c0215dc3068aaf01da27f414e833303a20b4437a86fb0d521b7c0d68adf047e02ac08e821f02560c3472d417194de0df44d883a312162acc09182550d561ab4358869f0d361e940b8896701d21ccc131819315522abc044861508b229543308b1b161e1cbc31483610b82117c069832b02e6135c12c8aa082e3242c55982550d5a1a6c0918a6f072a2c6c55782c701da05c211ec9df127a065c5064235848e26fa0f5c2f71551073e74787a283671e6c37282fb0e1d063e1a38ca103ea0aac682418d82fe03a4156813082770d0409d40b5816a268a0bbc5670cb6116a0a6c47307f904fe0e889fc8277185c1578aea826f0d1c587831682631bdc34f819305960b3c11e8235057d02ce22c89de804300840e880b2821f116452640f586f60a0c19440b588b22922059c1eb05a1027e23a844080ef01dc4ae4041872a14844da804080af04ec382404b9c7a03bc57b402b885614340bf80ef08fe403432f869d0e9a1e7c3a28b870cc2119c235843b0962125a011caa9156e00fc011802b060e2abc0258a8d054608947c989670a1a05fc1c9805715660534059809f016a2e2c57d40b594de2abc4b3850d01120e345c340b3854608945858f9c80af10ac193404b8546004c05b80b300520b54039801a8057008c7c989670a1a05fc4fe8a5507420a6c01589b100962a3408786e70dd61bdc3d18b730cc22acc3148705076a053407a80b500ad043e4fe8a8d03da0e84138826f01560d6c3828ab30c5a0c0c1858aef023a06cc280842b064e2aba025cf9312ce14340bf8eb70ea62acc055842b09061d1432f8307060900ae4fe8a550536008c7c989670a1a0e4c1838aaf00562a340f6804b156605345378aef06fe0ab4077810f059e180412983f104d60d5c07a813f026a015a087c6f50dfa0e446c440f5821e27f452a8a8d03da0c1c557817f072629bc577837f09720ab407782cb043e0b3c0e7860104be094c1f8864506ae0c3c0bb8d4c80970e84093862d16e60c2c3d1835b1d1d00ae1838aaf14aa0e847c989670a1a05fc1c989fd031a2acc23f8131009600ac2dd842107d229bc300837f01ea066434e86a10cca1d44219849a81eb14340bf843f086e32d2025c307155e04c4286817f072618a431b86330cc20dbc179879f14de0fa434f874f0cbe2e1c3008fde80573e4c4b38307155e04c41a3829b01ea00ac34f804b170e29bc30b864880571e0401585f68263038c07781c914dd03d62d2864c809714340bf874f0cbe10d4581849a805711d403c8aa0804727f451885bd004603d44d8802b08ba0ac45598131026e2a343168273073a259c03286610a1a012c3cf40f5804627f4518829d0b7a0e8c07a896700ca14340c78a8d00961e7c120404b87020a7402542418cc22dcc3148ab304820a2c5374241917603bc164418f870214342de89fd068e011437086790332038c0e48a6f1c7a2abc30a8b170fce1cbc2538637084a09a2025c69f0db60664050824101c629bc0e78260808b012c14e8651014201141214023946216f44fe8a55004626c40c7896700ca0e044c286d90dca099c01b8b7f1519008e51882a914aa08841d089fd053a16f40c0818f12ce01942868381032e26145dc86d90dc20aac3cd8679006619840cc8a6f0c52038c16080ef057a2abc30a8b1b162e393c1288022831f0aa44fe8a31053a3ebc1488ffd031e34bc5379039066f0744726432788fe395c5b942618c2e0982164c2c9155d094e1c98252860b11fc557420f896e0414107817c85cf0f2452a42db80da006a129c2db066d04ae266835702563f02083c0ad090503d67d78fef00da03d207bc0f7020e006a123c2f71325089e1768a20829b0acc30b834d05b60dba03bca27032e2932032ca31011a259a022ca6f043e0e3c1e3403f808a01dc1eb803f029a24741bb814d01fa263c0f0842d064d00fe02283d7007e3e0c48e403f87ae01142918077007e01941c282a71f0610b471982a1077a068446285dd06d623ac491829b048e0f4c76740658a463e0c03283a7054a10b4719816501f2094c0d040659f0601920a6c3a90a460e24289831b0a61019646c88b3079223aa022c07707ae00fc0228377054e3ec41c2842d16660a840d085dd00ca249c45988eb05b22402032c3bf06560ef41cb8e691ffe06f4299846d029a089c03288e305b223ea113c8a3114e2294182889e829b226447388f311820f5448f40658856092c33b87a30cc2089c173850d0509011603b83d7007e10b402280fd0a4a133c0f08e33064e2472022c42d0342011448c88bd07de)))) (q (q (ReplayFast.packedGroup 6 0x1b6c3588629055606bc1a3811d06460d7c08d85bb027e08fa003c90b0042001c546839d003e29bc01b804f08ba2acc08e862d008a198201bc01f14de001c54680211216295402380a9006e0212023ca6f12162acc316812516e601163d08675098205c201bca3112ce0e0403280250a1a1b8433c81990e22218200fc007151a0084485832f055a043c0038a8d055a242c1978a3106fa0e740108a55053208841ae8ab30a4e007c554851d1fea259c0bf8ca10e1e02ac37a8f8d04220d7c5cb401f9462088414c85bd010628c44b3806502fe2ee2003c021006e001c0b584eb0275001e01b82af004219441c787b91d6e2acc10383ad030a28c452a83410c2e007c4b389cb02fe0e3c5548007085600942868aaf201a1b6201bc0211d6e081c4858a3114de0114554851d1fea259c074803702d6117427a84f7028602644fe817703a204c408a82c71a8100de4858a6f004201145548ff512ce03a475b85dd00ba06e40108eb714de01144858aa91fea259c07485dd1462295414c805d0c2a0e84110817f0a3a081c1d680890286026402384f509fa3e340558209006e0f843738455057e031477a404794620084537804515523fd44b3817f14aa177475b890b01d2017430a80890a3a011a044c3a104420a641d681b1015600dc37382bf05523bd202ec115058e35ba022ca3114de0df448585bd085611c40228a550456259c03280e90a1a38c2022c471085628c42de83ad053208841d0867b015606c40a1804512ce019428687270049011602e8b48804b0e0453c4021921628c400a89eb13621484022881512162a3409083a3072a02940c08b1b121629bc7d78089155216f41be82ad00c20cbc7f780e3205a2abc08b850901a210ac23880250e6e1cec3a087430d2e1c3c35d86e308c60c0411180210596074c0c840618532233a022c015121627ac1ca80a50a42060c02283ab01ea0abc7e189db00b2173c030857b038103d60228015121627ac8168fef072a28c402080ff163618e453783ab072a060c32881170f4e0ad419489fd01ea09dc14e833681ff005448589eb008228c41ca902d1fde26c45598123163629bc3d382c713fa07446c340459462005448589eb072a029455482e713610056022801514620fd400a804514620ea41e58015008a28c446b83a9144217747458a2701fe274400b81ed1bb103fe5138a43024a2dcc7ff86070f4228fc511869b09aa051200ac045002a078407f40b382b202ca07fc015139600544a481eb12cd02164e58aa8802b011400a83f5008a005453780850143013c22e82b115660474546862d055a0e7433087a115de3eb2042ca55053217741548de6810332841708ab2802b01140c2865101420e241d480810a3a3ffc7448fbd1ef60eec73f83f116de177431f801501fe076c1da808513c503fe07f8a810c5a299a07fcdd11c3a07441694081808a02841d48389030a04b47ff8e891cfe17740248173022a25ec69840498ca23fbc7d7804901023ff2050c045121629bc07f80b9075e0284554851d1fea259c0a38a8d065e0ab41ae8ab3116e0524557850b040227f20a4c6150902011a0a3c90b14de011407f80a115523fd44b380e913fa07447fa851d02d6117410384f509ee050c04c81771a4e0454098c615008d0286537890b01422a3419782ad021f013c1ae8ab2814316f4537822b12ce019439986a30dbe02844fe40ff921629bc0228a5501fe2aa47fa896701d20a642ee89fd055207446a88d1f1c9903fe1be85bd032e259c29083951fde3ebc81680e3011202544c286d90dba1b9435d8037015602d4546832f055a2e5c16740b5875a09ea03bc14702860262022c077008a28c41c480b50692034e30b842103be181a05ac04514620e2403b8a231d120d3c73f8a270bba27441968df2808b01dc0228159016600ce3038369006502ce4e58022808b01144d889a3071239fc5b789890bba0622022c07701660b740c08159004629bc7fa837d12ce0e8c4fe829d03a201145468aef055a055c5598b9b155e185422489d901c62a8409885a70f3e1aac36a866105fe086a022c0450d2229bc0a489fc808b29bc0ac80231fea259c0228361068e0eac1d18137161e2abc57e869d0d5206ac08e82b7206e034c13f822c808b0d1c1d18a6f008a1aa40d5811d013618dc5b24045868e0eac4fe81d1053a3fd44b3837d0d3a1b6457e8aaf0c2a19741d985bb0b82011411f80bd0112087c32582590f560f440db40b380ee09041c4834f1d122dbc05a810f01660cb46e3407780ee28c44c9838901fe0d2c51288d71462052c5138949129a288410589d082970d2c15781f881ff235c5188a2301fe0a945b180f9144e2744234894c81ff288c5188a211ffe28fc1138447147a1aac4cd869f15fa253203bc0ff1cfe01dc4cf814b12922054498851d032e26fa0a5c077133e0a6445880ff13463ffc4e280ed0bba052c4cd8372829726fc11a847112623ebc2088de680ef03fc0a58077054a0baa03bc14b02be03fc0c68fff1292205428e8077200a1aac357869f0dd6064c4a98267047906364e5803e8297057c07f838904860a941d382471ffe03e41dc8b6f022a0cac0c6851d07e218041288a6712b229fc0a5900484a3094449e89f30c16284a0c6c18d04a229f417b895884a325ec5d14247854a0e2401f88f51336) (q (ReplayFast.packedGroup 6 0x761cf8f6c802f01cc0bd82f08007001c541801b054a005c4cd82a7052a001c5328a45000602ac06280bf12fa0e8401040038036007c1d48f8d09ee13ac34581db000e0a9c00b82a50bba000c23b80cb15921e740bb8a1b15aa074400e40038036007c1d48f8d09ee13ac34581db000e0a941538017133629944be8a1b02fe07445b0800300ee2a62010ca4506fe088481e86e70db6286c0e880210bd208fa00fc0c1003d0086000865b050d007e00d82a5002e266c1538295000e2a0c2ee8b8112fa0dfc53283a1148a286c4e38b610442074405681f5153232846818629074a0d141558cfd064100761f78e70802f001c00b8a1a8037001c55b4017800e2adc15382a50ba22d142ee86911d1a2a0c0e88a44802b01d4037801a800f001c1848017000e0dd400f8007002e00540e68a8d0e222abc21085c3102a121c30b801d15660acc16b82f30c8a16541e1401d81aa1d545b94017800e005c1538e690029005e00b801f02b22b740038015003a005c11282a300421c441c9848707d6007c30b88150842170c4d884eb02b227b41d18967151a2abc09080eb08720b1c05782d700d100860518521052e281a00ec017002a007c30b8a0713622a3452a8967041627f200bc015000e005c32882a300263e6405b8028802f0054157801f02b2001c1c986170682072457381dd060e108450381f30226170c00c80bd0c8e19b41924015800e005c15382ef000e005c7c982a7003e0ddc0ac8fff022a005453e8a49134600dc176401596c600547ff897b0bba00844a9899f008a298c00e900480432e04011837f004e06ec01040279aa20a6c4c44021873a0ab41978121200a09946a84015802a0082011c95d12ea24c409089128043293401189a8802f007c0038021044a0a8c5378aa9002e259c286802b00262a3419782ad00660a7c1d7828906ba009c559403392ce05644d889ed166a4012015c96702b202ac05c89b113da2cd40d6402194de0084546801f065e0564003801712ce03a42ee802b060e0452015c15906a2356a011c2ed152d008600f80070726008452a8a6f155226c41d08f93075a259c0bf80e90a1a3adc559842b060e2abc0158311015618045c48f8c8043007c0ac81a714aa2aa400b89ed05d9007e0038309000e00fc7cd8022802f3e4c003400f87ba3f6a003c007001e0b7400780070066003c003834f001e001c7798007001e0e241fa8e891f0a2dbc1cb85dd002e288c51089d1144e264c19681ed015a34340318e9e802f177400b8a4913be27bc5264017852a088400b8021170201041c0801f134612e44d4401f8442007c5338267015a1bb40fa802599421ac417e81ae803f08840e884b9003e013408d80550dcd00860638fae802f08844c489e9002e0604056837d1941005e4f482ad13e5003e007800706960e240694015935206ec4ae400f800e39fc003800f1336005401088d714460be44a680e90bba3a2c51382ad065e0d745218a27075228844e8801703da3a7c0de8d4c8043001c01285dd07520084007899b0a3a0e247408fff022a0fc41dd8643008e256447a8a4913d2299c53f81ed01d635346b7801713b9011e08a83a9008e25ec6a38d6f1ae207442f782d3063635aa023c89b02fe0122012c015000e003c4cd80371702008428e83891d023ffc08a85dd0092011c0124049918623a45b088fe806f00dc47a404592a606ec4cf400f800e39fc0074037934606ec4ac4025931206ec49e400f825a001c1c4800f075217740128a23147a274419984711d1600dc513894d055a03a41ae8a431ffe0c6c08a8d6a804b001c2ee812d1d1600dc0128a4912a6293453089df01d2023402240259d16009453e8975152e28340bf8b60804b3a2c1d0822105320e247ff811516de0124027895902fe0e0401281b30db1013e2de83a106fa0ab44bd8b5700820234030404994ce27cc023c97b03a2351a01bc007001e0ea40c283890091003e0038389001e264c4d1899f137e0df414c82210b7a26240e8823f0db21b941338e891351003e0968007002a00dc17c8a2113a23fbc8168e8b144e04840f68fff0f4e003c5d381fd1b2100de00a812d037606040108037008101162de8a388083254c49e895916c2257201bc021025a001c7f78faf205a010404a8fff0f4e003c5d3801f017604846c68ce9015a2dea010ce8b000d007e52683c9152d001e00f80b3000d007e0038a6f003e028400f800702b2008c0108a6f151a0ab44d88ff512ce147451889fd15de074401b8aaf0c2a0114559848113b208bc5f08aa108e60004225872e808b0e8c093862d206a2dca01bc1d1053a0ab41c080ef05961bec36480791542169c10e402193fa04dc1a383ab1fea0084559879100e20ad40398118804312b42948a3114de12b40e88b0f03c6008409e807907f22a841f785a71ce242ec7364021961e0d1c1d5851d056e008431b80bd013608b41b285b707b203740be402187560c9419181fb06c2026a001c1770005007e5378a31000e05640118ff512ce0e040bf8a550532088400f83a100422a341568719010100861d0875302720eb4055818e803f28c452a8221053229bc003815900463fd44b3838102fe26c41cf801f151a0ab40568ca0803f29544d8839f1462088414c8a6f000e05640118ff512ce0e040bf804d015a1b9c37681f51942) (ReplayFast.packedGroup 6 0xe4076818713562a6c54e8a9f072e02d207ac05703423ec455189bd14760e1c729845914bd03b60d083871ca63a1c2ee8151152635f2055c0ab1f5e032429940ab8a2617f425580d701562a740768a748157144c06b853301aa05fc2fe81a1095603d40f78afd1cfe02aa07ac6a719f22a6c3ed8a9e81db06847c18fff1f122b044db80d314060cb40ab40c5899e068406a84ab01322a7453a8ab9001a1434062409981aa144c2858099015603b44d58a4f037e406a076c1a10a160034062c601018a3a2c06940ab834212ac53989a105da291a04cc4ab01320114534409981aa142c0d0851315fa1a7435086a90ea203b47e28293072602643dd82a10c0226ac0628b55035a2b7c0698a9f0156047431b81fb025618aa076c0d5008a068454d82f7145103ae07380d302a22b6a06ec4f70a5d01ae08e812100d6034a06ac97112e6144c06a85fd125d03564b889730a2637244b780d7034e03540d0895f03fe3e2406940d78c2a1cbc0f48bc9067a14ca06ac95f12e625c425581151126144c6e48e8b099e02ea069ca8501aa2a4454a80451496015c0d080d281ab1ba454a40d385da2692014c379005217bc2f48eec819738d400d40c78742073c33040c5965e0842060c1cb1f91007e5a2801e802f01b400b40bb82a2059c0d08a931a4101161d382a5077a0d8c05d80450a6502fe2de8976817b144c00340bb868a2fca05cc2cd00f502160428ad680c72f74507406180c601844aa406580ca357c6b484131acd01960328d6d080a358a032c40d080e358200dc01b00ca07840014065800e0ea40b28a8301722a64002897d02fe0ddc522806514362d8453240b981ce0d1400183be816f148c0ec40b58a1210a2059c2a703e2006a058ce210d32383a04ec09d135902be02b81a0815302a40b681611b7102a678a81631b49029627686b681471ba401f40a1896212cc6de409d8376258204dc4ed1b9102262be81c680eb26b45288aa705b22a1a038c3572091014e0998052804301b403980c901860d54010406b8a263dec29183450c72180c0ec90b50c9a106c3d540699eba179c7ab4041808201a41d48d9d00063bca034c01b00830124020405780ae01760038ac880af01242678aa280930db40618532808314942978513003900e6255826d022d00de4a680371256133c4a74037928a00dc445894d129e144c7c48f851b92250c1d3894b05b224fa01bc94d006e148c0f2894e806f25344a2894b024610b4499894709ae169c01b8735129a10b44a3853308da105a01bc697006e250406b89431d16253a01bc93307060d2c0738a25128624fc31681f6806b0a940038a64801708a44e04005801603f405480030009002e01a803700161a2a01bc00b10fa13ac13c875e8017002c05f800480170ea41c3819d034613ac43e81b50162002c0808152806b0ea41c38037033a068c2758f9510fa06d401c8034806f0e1c04e8095040602d2019cefd1d4a08347654029842a0de42f98f7e802f05e400b401d81462a8c23980291366007455a83ef0092135c03a890d074600dc08e84b50066198402083470f3e1e8c4b4817d0d3e19dc071810b08c6053453884e50352065201bc02913662adc00e8ab5014601241d1818100ae13d437480751546135c4868aab006e10ac12589690e8a19dc28687a30cbe12bc330404981462a8c23980291366007455a83ef156e0124486812300ba11e40348e09037625a47d885d100e23d42034c79d07ee166c6dc405d9e8a1e746d94057803a2ad40518aa3156e1d8c555824b0e8e19d40448e33156101260518aa308e600a44d9801d156a0fbc55b83a3009218a43168a8f068e015c02e824b029a2aac056847914ae01a47a2405d868e1d1c33a84bf023a0c94326878300d63d4a02bc01d156a028c55183ef08e600a44d983a3009218b454783470c52139c271828514ae2e3c1fc8f530f061932024c6610f421e8c33a867700ba12f2014cab70a4a1d8c55580291562142400e8ab508fe028c2158aa304961d1435c809b009225a47d8807080531cac55b401d956e14cc0668ab70a4614bc0518aa30ec62aac0578ab107a6007448684d90142027c764401d956e14cc0648ab70a66028c55185230ec62aac0578ab10a5e13b402b89b3003a295c277846d07a602944b4850d00521d1435c8fb90b7601c4061808d0d2a013c7d3828e805310ac241846301560fb4264807300da050409a8029048a0ae200ec1070e961acc00e811d0992167c26540af931e2ada052d009156d028e2168ab681432adc288850f08020d4a04fc5f10bd63cc47998f350ade113a04dc17f0856197a04cc513025102361af8456811311fc2698450810b0a541898239047632b2041c0c9161502062de89ac80ef36ec68e81a91c4101d655184d3156101c651985bd155501a65c783f880cf016c0a7404b86fa07440254065874e0a9472983bf06c60d14033404b855a0cb4025406387be03ec030c0e901da258a026c0ad009901762738462806f00dc25b4055823e0ec4313404f84b601cc0f3404d954a2a24556842b08c90126284809e808f142c41f4045818620aa021ce190bce386a020c347041d00de082851b02aa128c30c804280672ad40938a8e805720a41464029825e273a013cee71eee179c7b840238a8614fc31d402180e60b6a00fc5d11c95))) (q (q (ReplayFast.packedGroup 6 0x13401f4015800211ec0008017083a391c037800708ee030c064803f1b8a006c0b181691b0234e406c80670212005418a90a5010e007a000c001000501360b68dc48003391c0268e4300c2392402a8e410ce2016c23c8000814b00f4052404d809a00041cc8e4c814b1ad418e404d9c8e00b40268e4105be3922050c47b0005003603c800c813707c40014017869e005a04acdd51391020e0258e0b1c3201546fe404b809601840028df68097382402b8dfa804700f41f2850f163d00667418e6d00aa398a00bc01700060d3404a807901060d1c00e80bd0012035c011801914da25944fd8aa715162ab40258a2e8047190c1f3819f00b216ba00cc003010602541a3801d0012008c29980cd00f21e340bc80188047008c31f819f00b2173c2a8863a813314cc0014095813201e42cf80948133000c29181790136132204ac1791b96000a038c523014a0cec038408989de0372041c6e9000501d67658ed500aa3b8a035cec900c23b1200bc00302f614547c383610ed2032404a80a5002d0016209800480cb134c0024061881a001202dc4090009015e203800480ab1014002405188060012026c4150009012605e80f2808f012400d402d881e001200cc019005a17c407884b30962366a016c0a11b6a12ec7ba4019803217c46c980f1096a3b7200ccdaf1e9e12d47ad400d81be1314400849d0c4a0f1418e4009800e015c23d80091f061e32004c0570186001c0048019001a14943b783ad079900361c98b1b0012006438a800700ae0e4c23c847b00aa030c064800d000a11b405e80b300ba13dc0438fc107e2011c036817b004203dc17180d101b6020c1b58225067e177418f8075009a0f4c7808cd51d9e34547548f251cce00b45c94047800e00247d884ab022900667c180068013001c7c1800880270a6c52840098012001c02b839308f211ec02a80c3001a00142368fb1017a02cc7e083f10a5e13d427b852500260564010801902f204cc023822504920b942ee87cd00ea016c31e8061009a0f4c7808ecf1a2a3aa47928e670426359416180510e0d0136529804d135d016e032824d13f224dc07789e0808f015c00380bd07263f0405984ab01050066036807302fa038400c4013800e015c05e839307e23f040618479016600fc02d8013008e0ce4321806b0eda0a32023c00700ae11e401f8393001211ec02a800d000a3ec4023401380b6001c02b8479007e02f41c983f1001211ec02a80c3001a00147d8801300d6190c023c4ab008d016e0038057017a14bc292847b00b5011e023806480b7016c05c406b8bba01aa004c00700ae0e4c05e800880d702a40ae4055807a0152004cfc10a5e1efc00440619ec63df42028f4280bb0794003400d800e015c0598393001a0efc7de836b003302cc06483c104ad0046008801900f5015e299800680ab1cf4044831c8007001c0018ab6806b365c2f88dba804b075c2b886488007001c50d80031a0e000c0038035069600944cd80f9018217445a285dd049e2912012c00700063bcc0128928806b000c1df40258036001c02a8a99138e25f45328469074e05945414003800e0a540598003006a0a9452283830696015c49483431b3a0da4081801b170208841d0800715321fcc4e3897d04ce0e0405686ed004a031a02bc00306960a9401a80b3000e039c02b8055133617442ee8f1906622a6202bc00301ce001c0598035168a266c02ac01b000e2a644e3820b12f9011e0ac8060808b07140228caf0472336a022c237047639ba01cc3d3000b00e402a80d3000a2a7c02b81a103fe26aa002c039000a015c4d54005807200140228aa2800b00e40d38aa300722a745508005008e02dc48184790131015601c8057135606845508005154612ac02281ef0d3a1aa456f811d008e240c12a80c5153e11e431c8070808f00e455085131b9214cc23c80aa808b00e406b8aa0807302bc02e8039099e011400280d503c21cac53d8afd158900e602e8039000a011c02a806b0712144c7ff81151d12372405d406b808e29ec02e8055008a001406a87650a1a1ba455f4055808e00e44778039000a03540228afd121e3ffc48a40478696125402e404580ba0114023806b099e01544d0406b80ba011c289881500ba011c022869d0d5200e44778adf04aa01ac53b405580ba12ac023c0450d3a1aa401c804711de078407188aa808f011453d869d0d52011c12a81e11379011e022805514ee0784023405581d20e0c1a5805501a618e4157864d05022edc39c40e9808a29ea02ac1e101ea1a72023c03914ee0e0c1a58e89140a2a4c07540458d3a1aa402e8055008e038c12a8045088e296a023c057137a015435087510d3a1aa402e8039000a035400684cf1ffe180407488ab1372011c4db40e980ba133c56f80e31d162a4a02ac05501a6017400280d50d421aec34d803901da00fc074832f0422180400680fb137a0f3c08e816e81f71a8400280d5065e03a434d812102dd03d63549005137903b650c805c80ab017415d83450c7219343248571131e3a2c02a40e380ba00e4022844711c100e64ad805c800b00e44cd800480732a84374800580722af455080051376068407182ed14b9038e07c8aa0816b17ac2f18de28073015c07a8ffd1f62281c2bb85cf0b6a18047f780e3205a0e5432881a10a2a09b46e480ab007e) (ReplayFast.packedGroup 6 0x2c18c809b003216ec02c80170013016c2278009210d006600c85e300bd006604d8015801a026c2f88ef08017026c7d3800b001a14fc0508015002f17c477881c31d9e015c1fd8ed8802b026c7d3800b001a14fc0508f7f03863cec0078f57002701547b8400d8bd6178c777400b8ade15c4055801d013603247d3804700163bcc73480a5000e0454006401181961772007c0a107f5003604d80a102b200340098011105e003c0b1815b1add004e02d80a1013617ac086807b1c4d003e02d80a10136349401a85eb02d201ec6db400d82b2379c6a8801102b620bc6cb400b8136341a002c00b0376019a000c099002e0014012809b00f201b4000808d07f2016c0398005177e1e0c03f801719ee030c2d7859701360a3400e800901120a7414d8a1c800b005c0008cf7019201cc03c80c300b601b404683f9010613ec27c84f709ea026c00280590f7e3f5401f800d001e2f540098ceb04ea0cd41248021010e014c5d9401381360934044800913fd003e02d8059013600ac1d580a7051e173a006c0170461001600b800100e601e402d806d011a0fe404d8005007e0c742be864e800b005c0008cf7019201cc03c80c300b601b404683f9010613dc27a809b0006037c18e802300d6096c7d3817503362664013807700c201a2001c5eb0099000600b807900da026c05680010076003406180c91fca41841fd800f00060164126825b01120e6404d83fb00b2009c77780050145003600080ad00f2026c00680cf1932004c01480790029004e34c8000801b004c00680008027013c05e809b015a01e4000807300da1a641fd80130a7e152404b85d30051005602c83fa80270fe415c8070801b01e403685368003025402e8079002e02b40008353002600ec00640139e0e3bec02b8f110f063c52006c079015a0d4c000809b001a00fc04f804300f202b41a9809b001a00fc000809901920054061801b02b20104009801913ee1dac4d68219011d006601c843f13f2013459d8018802701e4000800d1ee2015c7a9400d80f202b41a980990192030c000809b0f063cd4773807b013600dc01c89f700260a741468a2b085e096a000c099000200b405680170186032404a8cf700a202f404d806d00f2005c1a9808b00aa01844ff800d0f0601ec03f80790f06083401b80651d520ce41b38ab4801b00fc326864f003200cc2d0803080030254036807300f200b404d80990192022c02580ad0002003402c87bf008a005c00f8009007627fa022c219041a0064756857b040900ee04d8ef2803f016404d8a5900320efc4fb89f91faa00e4792400d805a02b404c804b0002032403c8017013600340268095003e00ec022801919ee273201dc69119d614fc2a0857f0092018c10c8f2119b23d6411d848f1481007e00b809b0012130c00e40198426086400c400d80f202541a940018192005c03c8073013600fc76a83530f7e037c18e801f010a096c000857d001a085c4048eda800700ec001406b80d6000a011c023000501c60388002815b1d8c00140ab833e000a054c6c50005029667f8002813b263c00140959c66000a046c52300050216287800281071494001405b88f2000a028c52f0005013e29580028097000c03c876301361e0c76c80030192030c719807900f61e0c04d8017077e01cc5df8037009613740228a2b139a00e41098e5c809701e403d87830136005c1df8073177e01b4045837104b6013c2d7839b013a164c7928eaf1ec60bd41744037813627e414e829b145a294c046828e805b000c3b1801700f200dc02585d51e0a0d4c0168ef68097026c75d804b1dee1efc3388f0b0bce3c22025c0051e121e0c78640378006010c3b1801700f2026c02d806100aa012c06180c9006e3bf43c18f00806f000c03083530f7e19c406f84b7010a342c12d8037175205d44b58be91b4206a425989908097000c00b80790baa0d4c77c404380061d8c00b807900e602540218ded014a37ba021c003012a1d8c03c804b1c12010c2ea8e1306a601446fd40438136378404187bf0ce2010a041c0830f06387203dc05904d1012e00180950ec601e404d80a900f602ac041804b0f0602c2055cddf0f7e19c470685e71c1501ee00180c900e601e400b809b00f6018402a80ab06a61efc33880df063a143c6e6811104b615f400682131012388a055c0830f063802054c0030baa0d4c0548e0700aa37e2054c05b005a37da04ac69900061d8c03c806d0a66000c04d80c301920e6483083fb001e016401d81a50222096c04a40a580c201546f58bbf1be1016602c800901c9007e00184790136007c06f80c90089028e001847901360e640528ece802b005466f402b8136030c015409d871609740468bb506b102264e6829913ad01ee03080551bc619c46ee405f80be01be213878280bf02841cc804c80770fec29f878d00be00ec67581e700f607540448020809b0274026806f00c23c8a04ecf331ede015c7a840819eee3d7402a8f3c80ff3b6476780551dcd01d604e85bd006e06ec040898c80df013479c406b86a601fc0114067817e00da026c00500aa3d52003c0a3000e24a201fc075003f01ac02b80051da5006e00d8d111a2e015c68d401b8036343c0028d18803701540308d12802b0054667805719ad005603080051995000604c80151c7e0004723807908ee)) (q (ReplayFast.packedGroup 3 0x26c000800f00b6028403d809b01420004002801300ae17c476740059eae17c476c40018002016c02f80591fa900060618003091a032402d809b0b7600340088015000202d400c80070bd63b2c6618d090aca01f421f802f07b61c8c3408093012208cc0c580750152001200ac06f001b16ec050809b001d002e04e878c8013005400640038142000c3c1805b0012028403d80028013002404d80a100b6002c18c800f80fe17ac04040098d32000e04d80170012000c1cc800c80070024050805b00160c6404d8003007d00360068f7e8013016c02c800f0016002400b80a100b60c647ab801380263cea00bc0a100b6) (ReplayFast.packedGroup 0 0x26400180a10016016c050809b000219c401e87bf063a3e9c00440018142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27400 : (runProg 6 (evenMask 217) (s27400,get4 s27400 0) p27400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h63 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have good : Claims4 f s27400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4220,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R Z5373 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,(R Z6468 u108 108),Z1818,Z1818⟩,⟨Z2946,(R (R Z7449 u55 55) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z226 65),(R Z4656 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,(R Z5638 u48 48),Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z6644 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3375,Z7544,Z3375,Z3375⟩⟩,⟨⟨Z496,(R Z5000 u62 62),Z496,Z496⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z7090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3574,(R Z7693 u55 55),Z3574,Z3574⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5194 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z6278 u55 55),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),Z7308,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3827,Z7835,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4292 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z5426 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6510,Z1856,Z1856⟩,⟨Z2990,(R (R Z7475 u55 55) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z286 72),Z4922,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1229,(R (R Z5712 u32 32) u48 48),Z1229,Z1229⟩,⟨(R Z2183 u108 108),Z6887,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3454,Z7588,Z3454,Z3454⟩⟩,⟨⟨Z518,(R Z5037 u48 48),Z518,Z518⟩,⟨Z1408,(R Z6144 u108 108),Z1408,Z1408⟩,⟨(R u109 Z2365 109),(R Z7173 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3633,Z7735,Z3633,Z3633⟩⟩,⟨⟨(R Z720 u80 80),Z5237,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6322 u80 80) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2616 113),Z7347,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4402 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R Z5492 u62 62),Z1118,Z1118⟩,⟨Z1945,Z6550,Z1945,Z1945⟩,⟨(R u124 Z3087 124),Z7502,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R Z4946 u84 84),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1317,Z5768,Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R Z6975 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3491,Z7637,Z3491,Z3491⟩⟩,⟨⟨Z548,Z5089,Z548,Z548⟩,⟨(R u124 Z1443 124),Z6194,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2507 113),(R Z7208 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3679,Z7761,Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z803 u8 8) u32 32) u48 48),(R Z5283 u62 62),(R (R (R Z803 u8 8) u32 32) u48 48),(R (R (R Z803 u8 8) u32 32) u48 48)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6374 u108 108),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2768,Z7390,Z2768,Z2768⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4520 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,(R Z5554 u48 48),Z1147,Z1147⟩,⟨(R u39 Z1984 39),(R Z6602 u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7524 u108 108),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨Z455,Z4969,Z455,Z455⟩,⟨Z1352,Z6052,Z1352,Z1352⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7017 u108 108),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3533,(R Z7663 u55 55),Z3533,Z3533⟩⟩,⟨⟨Z571,(R Z5139 u32 32),Z571,Z571⟩,⟨(R u93 Z1485 93),Z6238,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),(R Z7250 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3732,Z7789,Z3732,Z3732⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5341 u32 32) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7427 u80 80) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4254 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,(R (R Z5380 u62 62) u84 84),Z991,Z991⟩,⟨Z1823,(R Z6478 u55 55),Z1823,Z1823⟩,⟨(R Z2970 u60 60),(R (R Z7454 u80 80) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z247,(R Z4905 u84 84),Z247,Z247⟩,⟨Z1195,(R Z5656 u32 32),Z1195,Z1195⟩,⟨(R u109 Z2122 109),(R Z6660 u55 55),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3384,(R Z7550 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z500,(R Z5006 u32 32),Z500,Z500⟩,⟨Z1385,Z6114,Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z7112,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3582,Z7699,Z3582,Z3582⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5203 u48 48) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R Z6294 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2579 49),Z7314,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3848⟩⟩,⟨⟨⟨Z35,Z4316,Z35,Z35⟩,⟨(R u93 Z1077 93),(R Z5454 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),(R Z6518 u55 55),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2999,(R Z7481 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z298,(R Z4926 u32 32),Z298,Z298⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5720 u32 32) u48 48),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2187,(R Z6944 u80 80),Z2187,Z2187⟩,⟨Z3460,(R Z7593 u55 55),Z3460,Z3460⟩⟩,⟨⟨Z533,(R (R Z5049 u48 48) u62 62),Z533,Z533⟩,⟨Z1412,Z6152,Z1412,Z1412⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7189 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩,⟨⟨Z729,(R Z5253 u48 48),Z729,Z729⟩,⟨(R u93 Z1582 93),(R (R Z6334 u55 55) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2652 u60 60),Z7356,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4426 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z5516 u48 48),Z1128,Z1128⟩,⟨Z1960,Z6558,Z1960,Z1960⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7506,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4953,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1327,(R (R Z5781 u48 48) u62 62),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6987,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3498,(R Z7645 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z556,Z5093,Z556,Z556⟩,⟨Z1451,Z6202,Z1451,Z1451⟩,⟨(R u113 Z2511 113),Z7213,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,Z7771,Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5313 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6402,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2780,(R Z7402 u80 80),Z2780,Z2780⟩,(R Z4104 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4534 u32 32) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z5598 u32 32),Z1160,Z1160⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),Z6610,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨Z3320,Z7531,Z3320,Z3320⟩⟩,⟨⟨Z471,(R Z4974 u48 48),Z471,Z471⟩,⟨Z1356,Z6064,Z1356,Z1356⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7064 u55 55),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3539,(R Z7670 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z578,(R (R Z5146 u32 32) u62 62),Z578,Z578⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z7259,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3738,(R Z7804 u55 55),Z3738,Z3738⟩⟩,⟨⟨Z934,(R (R Z5347 u48 48) u84 84),Z934,Z934⟩,⟨Z1762,(R Z6434 u55 55),Z1762,Z1762⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7432 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,(R Z4170 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4270 u32 32) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R Z5397 u84 84),Z998,Z998⟩,⟨Z1830,Z6488,Z1830,Z1830⟩,⟨Z2979,(R Z7459 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z269 u8 8),(R Z4910 u32 32),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1199,Z5663,Z1199,Z1199⟩,⟨Z2151,(R Z6676 u55 55),Z2151,Z2151⟩,⟨Z3413,(R Z7562 u55 55),Z3413,Z3413⟩⟩,⟨⟨Z506,Z5015,Z506,Z506⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨(R u109 Z2357 109),(R Z7130 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3591,(R Z7712 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z689,Z5216,Z689,Z689⟩,⟨(R u93 Z1534 93),(R Z6304 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2602 113),(R Z7328 u55 55),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z5459 u32 32) u48 48),Z1091,Z1091⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨(R u124 Z3028 124),Z7490,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4932 u48 48),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1286 93),(R (R Z5736 u32 32) u62 62),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6951,Z2197,Z2197⟩,⟨Z3465,(R Z7612 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z539,(R Z5068 u48 48),Z539,Z539⟩,⟨Z1421,Z6172,Z1421,Z1421⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7198 u55 55) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3647,(R Z7748 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5263 u32 32) u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1604 u127 127),Z6350,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2708 113),Z7368,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4446,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R Z5533 u32 32),Z1138,Z1138⟩,⟨Z1969,(R Z6574 u108 108),Z1969,Z1969⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7510,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z406,Z4957,Z406,Z406⟩,⟨Z1333,(R (R Z5809 u48 48) u62 62),Z1333,Z1333⟩,⟨Z2241,Z6995,Z2241,Z2241⟩,⟨Z3505,Z7649,Z3505,Z3505⟩⟩,⟨⟨Z561,Z5105,Z561,Z561⟩,⟨(R Z1460 u84 84),Z6210,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2515 113),(R Z7234 u55 55),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,(R Z7777 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z894,(R (R Z5322 u48 48) u84 84),Z894,Z894⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R Z2784 u120 120),(R (R Z7407 u55 55) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4132⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4556,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1171 u55 55),(R (R Z5606 u32 32) u62 62),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6618,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3326,(R Z7535 u55 55),Z3326,Z3326⟩⟩,⟨⟨Z481,Z4982,Z481,Z481⟩,⟨Z1360,Z6072,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z7082,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3546,(R Z7678 u55 55),Z3546,Z3546⟩⟩,⟨⟨(R Z587 u4 4),(R Z5152 u48 48),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u93 Z1493 93),Z6260,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R Z7279 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3763,(R (R Z7819 u55 55) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z958,(R Z5354 u84 84),Z958,Z958⟩,⟨(R u39 Z1783 39),Z6452,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7438 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4276 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,(R (R Z5406 u62 62) u84 84),Z1007,Z1007⟩,⟨(R u68 Z1848 68),Z6500,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2986 124),(R (R Z7468 u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4915,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u56 Z1205 56),(R (R Z5700 u48 48) u62 62),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2159,Z6684,Z2159,Z2159⟩,⟨Z3430,Z7572,Z3430,Z3430⟩⟩,⟨⟨Z510,Z5023,Z510,Z510⟩,⟨Z1403,Z6136,Z1403,Z1403⟩,⟨(R u109 Z2361 109),Z7139,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3596,(R Z7723 u55 55),Z3596,Z3596⟩⟩,⟨⟨Z696,(R Z5224 u32 32),Z696,Z696⟩,⟨(R u29 Z1564 29),(R Z6312 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),Z7340,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4378 u32 32),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R Z5468 u48 48),Z1108,Z1108⟩,⟨Z1936,(R Z6542 u108 108),Z1936,Z1936⟩,⟨(R u124 Z3035 124),Z7495,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4941 u32 32) u84 84),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1304,Z5754,Z1304,Z1304⟩,⟨Z2205,(R Z6955 u55 55),Z2205,Z2205⟩,⟨Z3471,Z7633,Z3471,Z3471⟩⟩,⟨⟨Z544,(R Z5078 u84 84),Z544,Z544⟩,⟨(R (R Z1438 u32 32) u60 60),Z6184,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u49 Z2492 49),Z7203,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3672,Z7754,Z3672,Z3672⟩⟩,⟨⟨Z776,Z5271,Z776,Z776⟩,⟨(R Z1654 u128 128),Z6365,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,(R (R Z7379 u55 55) u108 108),Z2731,Z2731⟩,(R Z4078 u32 32)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4486,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1143,Z5542,Z1143,Z1143⟩,⟨Z1974,Z6582,Z1974,Z1974⟩,⟨(R Z3206 u128 128),Z7517,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4964 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z6036,Z1345,Z1345⟩,⟨Z2257,Z7003,Z2257,Z2257⟩,⟨Z3527,(R Z7656 u55 55),Z3527,Z3527⟩⟩,⟨⟨Z565,(R Z5122 u48 48),Z565,Z565⟩,⟨(R u29 Z1474 29),(R Z6220 u55 55),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2521 113),Z7242,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3725,Z7784,Z3725,Z3725⟩⟩,⟨⟨Z907,(R Z5330 u84 84),Z907,Z907⟩,⟨Z1736,Z6418,Z1736,Z1736⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7419 u55 55) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4146 u32 32)⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4596,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1177,(R Z5612 u48 48),Z1177,Z1177⟩,⟨(R u72 Z2071 72),(R Z6632 u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3337,Z7540,Z3337,Z3337⟩⟩,⟨⟨Z489,Z4992,Z489,Z489⟩,⟨Z1374,Z6080,Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z7086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3566,Z7689,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z599 68),Z5172,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1497 93),(R Z6268 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z7298 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3799,(R Z7824 u108 108),Z3799,Z3799⟩⟩,⟨⟨Z979,(R (R Z5366 u32 32) u84 84),Z979,Z979⟩,⟨(R Z1813 u103 103),Z6460,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2895 49),(R Z7445 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),(R Z5375 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z6470,Z1819,Z1819⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7450 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4702 u48 48) u62 62),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,(R (R Z5645 u48 48) u62 62),Z1187,Z1187⟩,⟨(R u109 Z2115 109),Z6654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3376,(R Z7546 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z497,(R Z5002 u32 32),Z497,Z497⟩,⟨Z1382,Z6106,Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z7091 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3575,Z7695,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5197 u32 32) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z6280 u55 55),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z7311,Z2575,Z2575⟩,⟨Z3830,(R Z7844 u55 55),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4294 u48 48) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),(R Z5438 u48 48),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u68 Z1857 68),Z6512,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2991,(R Z7476 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z287 72),Z4923,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1230 72),(R (R Z5715 u32 32) u62 62),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2184 u108 108),(R Z6932 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3455,(R Z7590 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z519,(R Z5040 u62 62),Z519,Z519⟩,⟨Z1409,Z6146,Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R Z7181 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3635,Z7736,Z3635,Z3635⟩⟩,⟨⟨(R Z721 u80 80),(R Z5242 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6326 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2617 113),Z7348,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4404 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R Z5494 u48 48),Z1119,Z1119⟩,⟨Z1947,Z6552,Z1947,Z1947⟩,⟨(R u124 Z3093 124),Z7503,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4947 u48 48) u84 84),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1321,(R Z5769 u48 48),Z1321,Z1321⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,⟨Z3493,Z7638,Z3493,Z3493⟩⟩,⟨⟨Z550,Z5090,Z550,Z550⟩,⟨Z1445,Z6196,Z1445,Z1445⟩,⟨(R u113 Z2508 113),Z7209,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R Z7764 u55 55),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5292,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z6378,Z1659,Z1659⟩,⟨Z2769,(R Z7398 u80 80),Z2769,Z2769⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4526 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5567 u48 48),Z1148,Z1148⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6604 u108 108),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨Z1353,Z6054,Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z7029,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3534,(R Z7667 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z572,(R Z5141 u32 32),Z572,Z572⟩,⟨(R u93 Z1486 93),Z6242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),Z7251,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R Z7792 u55 55),Z3733,Z3733⟩⟩,⟨⟨(R Z931 u84 84),(R Z5342 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7428 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4256 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z993,(R Z5383 u84 84),Z993,Z993⟩,⟨Z1824,(R Z6480 u55 55),Z1824,Z1824⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7455 u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z255,Z4906,Z255,Z255⟩,⟨Z1196,(R Z5657 u32 32),Z1196,Z1196⟩,⟨Z2133,Z6664,Z2133,Z2133⟩,⟨Z3385,(R Z7553 u55 55),Z3385,Z3385⟩⟩,⟨⟨Z501,(R (R Z5007 u32 32) u48 48),Z501,Z501⟩,⟨Z1386,Z6116,Z1386,Z1386⟩,⟨(R u45 Z2336 45),Z7122,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3585,Z7700,Z3585,Z3585⟩⟩,⟨⟨Z671,Z5208,Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z6298 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),Z7315,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4330,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5455 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6520 u55 55),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u63 Z3012 63),(R (R Z7484 u55 55) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z300,Z4927,Z300,Z300⟩,⟨Z1254,(R (R Z5723 u32 32) u62 62),Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z6946,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3462,(R Z7598 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z534,Z5058,Z534,Z534⟩,⟨Z1413,(R Z6154 u55 55),Z1413,Z1413⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7191 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3642,Z7743,Z3642,Z3642⟩⟩,⟨⟨(R Z747 u47 47),(R Z5258 u32 32),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1590 93),(R (R Z6336 u55 55) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2662 124),Z7357,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3935⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨Z1131,Z5522,Z1131,Z1131⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7507,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u72 Z395 72),Z4954,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1328,(R Z5797 u48 48),Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3500,Z7646,Z3500,Z3500⟩⟩,⟨⟨Z557,Z5096,Z557,Z557⟩,⟨(R u124 Z1452 124),Z6204,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2512 113),Z7215,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3688,(R Z7772 u55 55),Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2781 u120 120),(R Z7403 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4536 u32 32) u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R Z5601 u32 32),Z1165,Z1165⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6612,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨Z3323,(R Z7532 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z472,(R Z4977 u62 62),Z472,Z472⟩,⟨Z1357,Z6066,Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z7068 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3540,(R Z7671 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z581,Z5148,Z581,Z581⟩,⟨(R u93 Z1490 93),Z6254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R Z7268 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,(R Z7808 u55 55),Z3739,Z3739⟩⟩,⟨⟨Z936,(R (R Z5350 u62 62) u84 84),Z936,Z936⟩,⟨Z1763,(R Z6436 u55 55),Z1763,Z1763⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7434 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩,(R Z4172 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4272 u32 32) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R (R Z5398 u48 48) u84 84),Z1000,Z1000⟩,⟨Z1832,Z6494,Z1832,Z1832⟩,⟨(R u124 Z2983 124),(R (R Z7461 u80 80) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4911,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,Z5666,Z1200,Z1200⟩,⟨Z2152,Z6678,Z2152,Z2152⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩,⟨⟨Z507,(R Z5016 u48 48),Z507,Z507⟩,⟨Z1395,Z6130,Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z7131,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3593,(R Z7713 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z692,(R Z5217 u48 48),Z692,Z692⟩,⟨(R u93 Z1535 93),(R Z6306 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),Z7334,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4342,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5462 u32 32) u62 62),Z1095,Z1095⟩,⟨Z1930,Z6536,Z1930,Z1930⟩,⟨(R u124 Z3029 124),Z7492,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4935 u62 62),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1287 93),(R (R Z5738 u32 32) u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z6952 u108 108),Z2198,Z2198⟩,⟨Z3467,(R (R Z7614 u55 55) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z541,(R Z5073 u84 84),Z541,Z541⟩,⟨Z1427,(R Z6174 u80 80),Z1427,Z1427⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7199 u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3649,(R Z7749 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5266 u32 32) u62 62),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1637,Z6354,Z1637,Z1637⟩,⟨(R u113 Z2713 113),(R Z7370 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4450 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R Z5535 u32 32),Z1139,Z1139⟩,⟨Z1971,(R Z6576 u108 108),Z1971,Z1971⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7513,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z4959,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5841 u62 62),Z1335,Z1335⟩,⟨Z2244,Z6996,Z2244,Z2244⟩,⟨Z3506,(R Z7653 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z562,(R Z5110 u48 48),Z562,Z562⟩,⟨(R u29 Z1469 29),Z6212,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2516 113),Z7235,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3712,(R (R Z7778 u55 55) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z900,(R (R Z5325 u62 62) u84 84),Z900,Z900⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨Z2785,(R Z7409 u80 80),Z2785,Z2785⟩,Z4134⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4566,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R Z1172 u55 55),Z5608,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6620,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3328,Z7536,Z3328,Z3328⟩⟩,⟨⟨Z483,Z4985,Z483,Z483⟩,⟨Z1368,(R Z6074 u108 108),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z7083,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3547,Z7680,Z3547,Z3547⟩⟩,⟨⟨Z588,(R Z5155 u62 62),Z588,Z588⟩,⟨(R u93 Z1494 93),Z6262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),Z7281,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3793,(R Z7820 u108 108),Z3793,Z3793⟩⟩,⟨⟨Z959,(R (R Z5358 u48 48) u84 84),Z959,Z959⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨(R u56 Z2859 56),(R (R Z7440 u55 55) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1011,(R (R (R Z5410 u48 48) u62 62) u84 84),Z1011,Z1011⟩,⟨Z1850,Z6502,Z1850,Z1850⟩,⟨(R u124 Z2987 124),(R (R Z7469 u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z282,(R Z4916 u48 48),Z282,Z282⟩,⟨(R u56 Z1208 56),(R Z5708 u32 32),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2161,(R Z6692 u55 55),Z2161,Z2161⟩,⟨Z3434,(R Z7574 u55 55),Z3434,Z3434⟩⟩,⟨⟨Z511,(R Z5024 u48 48),Z511,Z511⟩,⟨Z1405,Z6138,Z1405,Z1405⟩,⟨(R u109 Z2362 109),(R Z7152 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩,⟨⟨Z714,Z5225,Z714,Z714⟩,⟨(R u29 Z1565 29),(R Z6314 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z7341,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4382,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1111,(R Z5471 u62 62),Z1111,Z1111⟩,⟨Z1937,(R Z6544 u108 108),Z1937,Z1937⟩,⟨(R Z3051 u127 127),Z7496,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4942 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z5755,Z1307,Z1307⟩,⟨Z2209,Z6971,Z2209,Z2209⟩,⟨Z3472,Z7634,Z3472,Z3472⟩⟩,⟨⟨Z545,(R Z5079 u84 84),Z545,Z545⟩,⟨(R (R Z1439 u32 32) u60 60),Z6186,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2493 49),Z7204,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3674,(R Z7755 u55 55),Z3674,Z3674⟩⟩,⟨⟨Z778,(R Z5272 u48 48),Z778,Z778⟩,⟨(R (R Z1655 u80 80) u128 128),Z6366,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2734,(R Z7384 u55 55),Z2734,Z2734⟩,(R Z4080 u32 32)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4494 u48 48),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1144,Z5545,Z1144,Z1144⟩,⟨Z1975,Z6584,Z1975,Z1975⟩,⟨(R Z3207 u128 128),(R Z7518 u55 55),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4966,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z6042 u80 80),Z1347,Z1347⟩,⟨(R (R Z2263 u48 48) u60 60),Z7004,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3528,Z7657,Z3528,Z3528⟩⟩,⟨⟨Z566,Z5128,Z566,Z566⟩,⟨(R u29 Z1477 29),Z6224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,(R Z7244 u55 55),Z2522,Z2522⟩,⟨Z3726,Z7785,Z3726,Z3726⟩⟩,⟨⟨Z908,(R Z5331 u84 84),Z908,Z908⟩,⟨Z1737,Z6420,Z1737,Z1737⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7421 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4148 u32 32)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R Z4602 u48 48),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1179,(R Z5615 u62 62),Z1179,Z1179⟩,⟨(R u72 Z2074 72),(R Z6634 u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3339,Z7541,Z3339,Z3339⟩⟩,⟨⟨Z491,Z4993,Z491,Z491⟩,⟨Z1375,Z6082,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z7087,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3568,(R Z7690 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z605 68),(R Z5173 u48 48),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1499 93),Z6270,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2555 113),(R (R Z7300 u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3800,(R Z7825 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z980,(R (R Z5367 u32 32) u84 84),Z980,Z980⟩,⟨(R Z1814 u103 103),Z6462,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7446 u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4210 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4230,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,(R Z5376 u84 84),Z988,Z988⟩,⟨Z1820,Z6472,Z1820,Z1820⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7451 u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4704 u48 48) u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z5653 u32 32),Z1192,Z1192⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3378,(R Z7547 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z498,(R Z5003 u32 32),Z498,Z498⟩,⟨Z1383,(R Z6110 u80 80),Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z7092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3577,Z7697,Z3577,Z3577⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5198 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z6284,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),Z7312,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3843,Z7846,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4296 u48 48) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5444,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1860 68),Z6514,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2992,(R Z7477 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z288 72),Z4924,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u72 Z1235 72),(R Z5718 u32 32),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2185 u108 108),(R Z6934 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3456,Z7591,Z3456,Z3456⟩⟩,⟨⟨Z522,(R Z5042 u48 48),Z522,Z522⟩,⟨Z1410,Z6148,Z1410,Z1410⟩,⟨(R u109 Z2412 109),(R Z7184 u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3637,(R Z7737 u55 55),Z3637,Z3637⟩⟩,⟨⟨Z722,Z5248,Z722,Z722⟩,⟨(R u93 Z1580 93),(R Z6328 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,(R Z7349 u55 55),Z2628,Z2628⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4414 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R Z5501 u48 48) u62 62),Z1121,Z1121⟩,⟨Z1948,(R Z6554 u55 55),Z1948,Z1948⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7504,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4950 u62 62) u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1322,(R Z5772 u62 62),Z1322,Z1322⟩,⟨Z2235,Z6979,Z2235,Z2235⟩,⟨Z3495,Z7643,Z3495,Z3495⟩⟩,⟨⟨Z551,(R Z5091 u32 32),Z551,Z551⟩,⟨(R u124 Z1446 124),Z6198,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2509 113),Z7210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,(R Z7769 u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5293 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6382,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2777,(R Z7399 u80 80),Z2777,Z2777⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4530 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z5579 u48 48) u62 62),Z1149,Z1149⟩,⟨(R (R u39 Z1999 39) u47 47),Z6606,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3318,Z7526,Z3318,Z3318⟩⟩,⟨⟨Z460,Z4972,Z460,Z460⟩,⟨Z1354,Z6056,Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z7039,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3536,(R Z7668 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z575,(R Z5142 u32 32),Z575,Z575⟩,⟨(R u93 Z1487 93),Z6246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R Z7253 u55 55),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,(R Z7797 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z932 u84 84),(R Z5343 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,Z6430,Z1760,Z1760⟩,⟨(R u56 Z2852 56),(R Z7429 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4258 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,(R (R Z5385 u48 48) u84 84),Z994,Z994⟩,⟨Z1826,Z6484,Z1826,Z1826⟩,⟨(R u124 Z2973 124),(R Z7456 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z267,Z4907,Z267,Z267⟩,⟨Z1197,(R (R Z5658 u32 32) u48 48),Z1197,Z1197⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨Z3386,(R Z7557 u55 55),Z3386,Z3386⟩⟩,⟨⟨Z502,(R (R Z5010 u32 32) u62 62),Z502,Z502⟩,⟨Z1388,Z6118,Z1388,Z1388⟩,⟨(R u45 Z2338 45),(R Z7124 u55 55),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3586,(R Z7701 u55 55),Z3586,Z3586⟩⟩,⟨⟨Z682,(R Z5211 u32 32),Z682,Z682⟩,⟨(R u93 Z1532 93),(R Z6300 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),(R Z7316 u55 55),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z5457 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z6524,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z3018 63),(R Z7486 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4930,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1255 29),(R Z5732 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6948,Z2189,Z2189⟩,⟨Z3463,Z7599,Z3463,Z3463⟩⟩,⟨⟨Z536,Z5059,Z536,Z536⟩,⟨Z1415,(R Z6156 u55 55),Z1415,Z1415⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7192 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3644,(R Z7744 u55 55),Z3644,Z3644⟩⟩,⟨⟨(R Z748 u47 47),(R Z5259 u32 32),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u93 Z1591 93),(R Z6342 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u124 Z2668 124),(R Z7363 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4434,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,(R Z5527 u48 48),Z1133,Z1133⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7508 u55 55),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),(R Z4955 u32 32),(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1329,(R Z5800 u62 62),Z1329,Z1329⟩,⟨(R Z2239 u108 108),Z6993,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3501,Z7647,Z3501,Z3501⟩⟩,⟨⟨Z559,(R Z5097 u48 48),Z559,Z559⟩,⟨(R u124 Z1455 124),(R Z6206 u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2513 113),(R Z7223 u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3707,Z7773,Z3707,Z3707⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5316 u32 32) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6406,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u120 120),(R Z7405 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R (R Z4546 u32 32) u62 62),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1169,(R Z5602 u32 32),Z1169,Z1169⟩,⟨Z2030,(R Z6614 u55 55),Z2030,Z2030⟩,⟨Z3324,Z7533,Z3324,Z3324⟩⟩,⟨⟨Z475,(R Z4980 u32 32),Z475,Z475⟩,⟨Z1358,Z6068,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R Z7078 u55 55) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3542,Z7673,Z3542,Z3542⟩⟩,⟨⟨Z584,Z5150,Z584,Z584⟩,⟨(R u93 Z1491 93),Z6256,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R Z7272 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3741,Z7810,Z3741,Z3741⟩⟩,⟨⟨Z941,(R (R Z5352 u32 32) u84 84),Z941,Z941⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨(R u56 Z2856 56),(R Z7435 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4274 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z5401 u62 62) u84 84),Z1002,Z1002⟩,⟨Z1835,Z6496,Z1835,Z1835⟩,⟨(R u124 Z2984 124),(R (R Z7464 u55 55) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z275 72),Z4912,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1201,(R Z5667 u48 48),Z1201,Z1201⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,⟨Z3422,Z7568,Z3422,Z3422⟩⟩,⟨⟨Z508,(R Z5019 u62 62),Z508,Z508⟩,⟨Z1396,Z6132,Z1396,Z1396⟩,⟨(R u109 Z2359 109),(R Z7133 u55 55),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3594,(R (R Z7714 u55 55) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z694,(R Z5220 u62 62),Z694,Z694⟩,⟨(R u93 Z1536 93),(R Z6308 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2604 113),(R Z7336 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4350 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5464,Z1101,Z1101⟩,⟨Z1931,Z6538,Z1931,Z1931⟩,⟨(R u124 Z3033 124),Z7493,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4937 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1292 93),(R (R Z5741 u32 32) u62 62),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6953,Z2199,Z2199⟩,⟨Z3469,Z7624,Z3469,Z3469⟩⟩,⟨⟨Z542,(R Z5074 u84 84),Z542,Z542⟩,⟨(R Z1434 u32 32),Z6178,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7200 u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3652,(R (R Z7750 u55 55) u108 108),Z3652,Z3652⟩⟩,⟨⟨(R Z773 u80 80),Z5268,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1643,Z6358,Z1643,Z1643⟩,⟨(R u113 Z2714 113),(R Z7377 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4452 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5537 u32 32) u48 48),Z1140,Z1140⟩,⟨Z1972,Z6578,Z1972,Z1972⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7514,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4960,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5855 u48 48) u62 62),Z1343,Z1343⟩,⟨Z2246,(R Z6997 u55 55),Z2246,Z2246⟩,⟨Z3509,Z7654,Z3509,Z3509⟩⟩,⟨⟨Z563,(R Z5116 u32 32),Z563,Z563⟩,⟨(R u29 Z1470 29),Z6214,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2517 113),Z7239,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,Z7782,Z3719,Z3719⟩⟩,⟨⟨Z904,(R Z5328 u84 84),Z904,Z904⟩,⟨Z1734,Z6414,Z1734,Z1734⟩,⟨(R Z2786 u120 120),(R Z7411 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4568,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R Z1173 u55 55),Z5610,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u56 Z2042 56),Z6624,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3333,Z7537,Z3333,Z3333⟩⟩,⟨⟨Z486,(R Z4986 u48 48),Z486,Z486⟩,⟨Z1369,(R Z6076 u108 108),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z7084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3563,(R Z7682 u55 55),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z593 68),(R Z5160 u48 48),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1495 93),Z6264,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z7285,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3794,(R Z7821 u108 108),Z3794,Z3794⟩⟩,⟨⟨Z960,(R (R Z5363 u32 32) u84 84),Z960,Z960⟩,⟨Z1799,Z6456,Z1799,Z1799⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7442 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4286 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1015 u4 4),(R Z5420 u32 32),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1851 68),Z6504,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2988 124),(R (R (R Z7470 u55 55) u80 80) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4919 u62 62),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u56 Z1214 56),(R Z5710 u32 32),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2170,(R Z6694 u55 55),Z2170,Z2170⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z5027 u62 62),Z512,Z512⟩,⟨Z1406,Z6140,Z1406,Z1406⟩,⟨(R u109 Z2363 109),(R Z7159 u55 55),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3620,Z7733,Z3620,Z3620⟩⟩,⟨⟨(R Z718 u80 80),Z5229,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6316 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2614 113),Z7345,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4384,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5476 u48 48),Z1114,Z1114⟩,⟨Z1940,Z6546,Z1940,Z1940⟩,⟨(R u124 Z3080 124),(R Z7497 u55 55),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4943 u84 84),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1315,(R Z5756 u48 48),Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z6972,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3488,Z7635,Z3488,Z3488⟩⟩,⟨⟨Z546,(R (R Z5083 u48 48) u84 84),Z546,Z546⟩,⟨Z1440,Z6188,Z1440,Z1440⟩,⟨(R u49 Z2499 49),Z7206,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3675,(R Z7759 u55 55),Z3675,Z3675⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z5275 u62 62),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6368,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u56 Z2750 56),Z7386,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4496 u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1145,(R Z5546 u48 48),Z1145,Z1145⟩,⟨Z1976,(R Z6586 u55 55),Z1976,Z1976⟩,⟨(R Z3208 u128 128),Z7522,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4967,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,Z6046,Z1348,Z1348⟩,⟨(R Z2266 u60 60),(R Z7009 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3530,Z7658,Z3530,Z3530⟩⟩,⟨⟨Z568,(R Z5133 u48 48),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z6228,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2523 49),Z7246,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3729,(R Z7787 u55 55),Z3729,Z3729⟩⟩,⟨⟨Z927,(R Z5334 u84 84),Z927,Z927⟩,⟨Z1749,(R Z6422 u108 108),Z1749,Z1749⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7424 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4604 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1180,(R Z5620 u48 48),Z1180,Z1180⟩,⟨Z2083,(R Z6636 u108 108),Z2083,Z2083⟩,⟨Z3372,(R Z7542 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z492,Z4996,Z492,Z492⟩,⟨Z1376,(R Z6086 u55 55),Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R Z7088 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3569,Z7691,Z3569,Z3569⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5185 u48 48) u62 62),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6272,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R (R Z7303 u55 55) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3813,(R (R Z7828 u55 55) u108 108),Z3813,Z3813⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5368 u32 32) u48 48) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,Z6464,Z1815,Z1815⟩,⟨(R u113 Z2928 113),(R Z7447 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4236 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,(R (R Z5377 u48 48) u84 84),Z990,Z990⟩,⟨Z1821,Z6474,Z1821,Z1821⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7453 u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z244,Z4904,Z244,Z244⟩,⟨Z1193,(R Z5654 u32 32),Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z6658 u55 55),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3382,(R (R Z7548 u55 55) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z499,(R Z5005 u32 32),Z499,Z499⟩,⟨Z1384,(R Z6112 u80 80),Z1384,Z1384⟩,⟨(R u109 Z2328 109),Z7093,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3581,(R Z7698 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5202 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z6286,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2578 49),(R Z7313 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4314,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5449 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1863 68),Z6516,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2997,(R (R Z7479 u55 55) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z289 72),Z4925,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1241 72),(R Z5719 u32 32),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2186 u108 108),(R Z6941 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3458,Z7592,Z3458,Z3458⟩⟩,⟨⟨Z531,(R Z5045 u62 62),Z531,Z531⟩,⟨Z1411,Z6150,Z1411,Z1411⟩,⟨(R u109 Z2421 109),(R Z7188 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3639,(R Z7741 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z724,Z5252,Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z6330 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2647 56),(R Z7355 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z5511,Z1125,Z1125⟩,⟨Z1950,(R Z6556 u55 55),Z1950,Z1950⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7505 u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4952,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1323,(R Z5774 u48 48),Z1323,Z1323⟩,⟨(R Z2236 u108 108),Z6986,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3496,Z7644,Z3496,Z3496⟩⟩,⟨⟨Z555,Z5092,Z555,Z555⟩,⟨(R u124 Z1449 124),Z6200,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2510 113),(R Z7211 u55 55),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3683,Z7770,Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5305 u48 48) u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6386 u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,(R Z7400 u80 80),Z2778,Z2778⟩,(R Z4102 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4532 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R Z5593 u48 48),Z1154,Z1154⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6608,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z3319,(R Z7527 u55 55),Z3319,Z3319⟩⟩,⟨⟨Z462,Z4973,Z462,Z462⟩,⟨Z1355,Z6062,Z1355,Z1355⟩,⟨(R u45 Z2306 45),Z7054,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3538,(R (R Z7669 u55 55) u108 108),Z3538,Z3538⟩⟩,⟨⟨Z577,(R (R Z5143 u32 32) u48 48),Z577,Z577⟩,⟨(R u93 Z1488 93),Z6248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z7258 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,(R Z7798 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R Z933 u84 84),(R Z5345 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z6432,Z1761,Z1761⟩,⟨(R u56 Z2853 56),(R (R Z7430 u55 55) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4260 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R Z5388 u62 62) u84 84),Z996,Z996⟩,⟨Z1829,Z6486,Z1829,Z1829⟩,⟨(R u124 Z2976 124),(R (R Z7457 u55 55) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4909,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1198,(R (R Z5661 u32 32) u62 62),Z1198,Z1198⟩,⟨Z2150,(R Z6674 u55 55),Z2150,Z2150⟩,⟨Z3412,Z7559,Z3412,Z3412⟩⟩,⟨⟨Z503,Z5014,Z503,Z503⟩,⟨Z1392,Z6122,Z1392,Z1392⟩,⟨(R u109 Z2356 109),Z7128,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩,⟨⟨Z688,Z5212,Z688,Z688⟩,⟨(R u93 Z1533 93),(R Z6302 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z7318,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R Z5458 u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),Z6528,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z3023 u60 60),Z7489,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4931,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5733 u32 32) u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,Z6950,Z2192,Z2192⟩,⟨Z3464,(R Z7601 u55 55),Z3464,Z3464⟩⟩,⟨⟨Z537,Z5063,Z537,Z537⟩,⟨Z1416,Z6170,Z1416,Z1416⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7195 u80 80) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3645,Z7745,Z3645,Z3645⟩⟩,⟨⟨(R Z750 u47 47),(R Z5261 u32 32),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1593 93),(R Z6344 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7364,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4442,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,(R Z5532 u32 32),Z1134,Z1134⟩,⟨Z1967,Z6572,Z1967,Z1967⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7509,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4956,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1330,(R Z5802 u48 48),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R Z6994 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3503,(R Z7648 u55 55),Z3503,Z3503⟩⟩,⟨⟨Z560,(R Z5100 u62 62),Z560,Z560⟩,⟨(R u124 Z1458 124),(R Z6208 u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2514 113),Z7225,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,(R Z7776 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z883,(R Z5317 u84 84),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6408,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2783 u120 120),(R Z7406 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R (R Z4548 u32 32) u62 62),(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R Z1170 u55 55),(R (R Z5603 u32 32) u48 48),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨(R u39 Z2031 39),(R Z6616 u55 55),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3325,Z7534,Z3325,Z3325⟩⟩,⟨⟨Z478,Z4981,Z478,Z478⟩,⟨Z1359,Z6070,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z7080 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3543,(R Z7674 u55 55),Z3543,Z3543⟩⟩,⟨⟨(R Z586 u4 4),Z5151,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u93 Z1492 93),Z6258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z7274 u55 55) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,(R Z7818 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z944,(R Z5353 u84 84),Z944,Z944⟩,⟨(R u39 Z1770 39),Z6450,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z7437 u80 80) u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4275 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z5403 u48 48) u84 84),Z1004,Z1004⟩,⟨(R Z1843 u4 4),Z6498,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u124 Z2985 124),(R Z7466 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4914,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1202,(R Z5675 u48 48),Z1202,Z1202⟩,⟨Z2158,Z6682,Z2158,Z2158⟩,⟨Z3427,Z7569,Z3427,Z3427⟩⟩,⟨⟨Z509,Z5022,Z509,Z509⟩,⟨Z1400,Z6134,Z1400,Z1400⟩,⟨(R u109 Z2360 109),(R Z7138 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3595,(R Z7716 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z695,Z5223,Z695,Z695⟩,⟨Z1553,(R Z6310 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R Z7339 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4352 u48 48),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,Z5467,Z1107,Z1107⟩,⟨Z1934,Z6540,Z1934,Z1934⟩,⟨(R u124 Z3034 124),(R Z7494 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4938 u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z5745 u32 32) u48 48) u62 62),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,Z6954,Z2203,Z2203⟩,⟨Z3470,Z7625,Z3470,Z3470⟩⟩,⟨⟨Z543,(R (R Z5077 u32 32) u84 84),Z543,Z543⟩,⟨(R Z1437 u60 60),Z6182,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2490 49),Z7202,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3671,(R Z7752 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R Z774 u80 80),Z5270,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1653 u80 80),Z6362,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2719 113),(R Z7378 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4470 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5540 u32 32) u62 62),Z1142,Z1142⟩,⟨Z1973,Z6580,Z1973,Z1973⟩,⟨(R Z3205 u128 128),Z7516,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4961 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,Z6030,Z1344,Z1344⟩,⟨Z2251,(R Z7002 u108 108),Z2251,Z2251⟩,⟨Z3512,Z7655,Z3512,Z3512⟩⟩,⟨⟨Z564,Z5117,Z564,Z564⟩,⟨(R u29 Z1473 29),(R Z6217 u55 55),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2519 113),(R Z7241 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3722,(R Z7783 u55 55),Z3722,Z3722⟩⟩,⟨⟨Z906,(R (R Z5329 u32 32) u84 84),Z906,Z906⟩,⟨Z1735,Z6416,Z1735,Z1735⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7417 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4572 u48 48),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1175,Z5611,Z1175,Z1175⟩,⟨(R u72 Z2069 72),(R Z6630 u108 108),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3335,(R Z7539 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z488,(R Z4989 u62 62),Z488,Z488⟩,⟨Z1370,Z6078,Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z7085,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3564,Z7688,Z3564,Z3564⟩⟩,⟨⟨Z594,(R Z5163 u62 62),Z594,Z594⟩,⟨(R u93 Z1496 93),(R Z6266 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z7296 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3797,(R (R Z7823 u55 55) u108 108),Z3797,Z3797⟩⟩,⟨⟨Z962,(R (R Z5364 u32 32) u84 84),Z962,Z962⟩,⟨(R Z1812 u103 103),Z6458,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 (R Z2863 u55 55) 56),(R Z7444 u80 80),(R u56 (R Z2863 u55 55) 56),(R u56 (R Z2863 u55 55) 56)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4288 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5421,Z1042,Z1042⟩,⟨(R u68 Z1854 68),(R Z6508 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2989,(R (R Z7472 u80 80) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z285 72),(R Z4921 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1222 u8 8) u32 32),(R Z5711 u32 32),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2182,Z6704,Z2182,Z2182⟩,⟨Z3452,(R Z7584 u55 55),Z3452,Z3452⟩⟩,⟨⟨Z513,Z5036,Z513,Z513⟩,⟨Z1407,(R Z6142 u108 108),Z1407,Z1407⟩,⟨(R u109 Z2364 109),Z7165,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3632,(R Z7734 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z719 u80 80),(R Z5230 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R Z6318 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R Z7346 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1117,(R Z5489 u48 48),Z1117,Z1117⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨(R u124 Z3082 124),Z7501,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4945 u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1316,(R Z5759 u62 62),Z1316,Z1316⟩,⟨(R Z2211 u47 47),Z6973,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3489,(R Z7636 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z547,Z5088,Z547,Z547⟩,⟨Z1442,Z6192,Z1442,Z1442⟩,⟨(R u113 Z2506 113),Z7207,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3677,Z7760,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z802 u8 8) u32 32) u48 48),(R Z5280 u48 48),(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6370,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2759 u62 62),Z7389,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4516 u32 32),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z5549 u62 62),Z1146,Z1146⟩,⟨(R u39 Z1981 39),(R Z6588 u55 55),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z3209,Z7523,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),(R Z4968 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z6050,Z1349,Z1349⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7016 u108 108),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3531,(R Z7660 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z569,(R Z5138 u32 32),Z569,Z569⟩,⟨(R u93 Z1484 93),(R Z6234 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),Z7248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3730,Z7788,Z3730,Z3730⟩⟩,⟨⟨Z928,(R (R Z5335 u48 48) u84 84),Z928,Z928⟩,⟨Z1753,(R Z6424 u108 108),Z1753,Z1753⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7425 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R Z5633 u48 48),Z1181,Z1181⟩,⟨(R u45 Z2084 45),(R (R Z6640 u55 55) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3373,Z7543,Z3373,Z3373⟩⟩,⟨⟨Z495,(R Z4997 u48 48),Z495,Z495⟩,⟨Z1380,(R Z6088 u55 55),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z7089,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,Z7692,Z3572,Z3572⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5193 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z6274,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),(R Z7305 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3823,(R Z7833 u55 55),Z3823,Z3823⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5371 u32 32) u62 62) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6466 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2942,(R Z7448 u80 80),Z2942,Z2942⟩,Z4216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27400 ok27400)
