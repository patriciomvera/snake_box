import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s38389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 972867689532129302) (lf 57349)) (node (lf 1286289) (lf 7379454313390888255504) (lf 1286289) (lf 1286289)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1130538757407031332) (lf 7047258181) (lf 7047258181))) (node (node (lf 747680011046158471) (lf 900827137522073616) (lf 9076861025044543668262) (lf 747680011046158471)) (node (lf 57727112241161) (lf 7379409283991684235292) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557845983428) (lf 8265006135112823734324) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906676909) (lf 138004547862598) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 1008913530189774888) (lf 1071986461069115472) (lf 96216999387275)) (node (lf 855780147877691534) (lf 123155772080156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 117661435084876) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 1152999579059339272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777031044682629126) (lf 1135012667535654947) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 6715389554328785485864) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1130534357749841932) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 9002749775282748817420) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3539297) (lf 6789149506826970382372) (lf 1204359)) (node (lf 29140078370853) (lf 7084333429808762830864) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342585993) (lf 13087408144) (lf 1153049060304551992) (lf 11342585993)) (node (lf 128104447402121) (lf 9297915703657241051164) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 138005084799056) (lf 1958063) (lf 1958063))) (node (node (lf 1140973581) (lf 1008913530458210348) (lf 9076897092324469669996) (lf 1140973581)) (node (lf 1369129474180087848) (lf 6715389548831227346974) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12618104422856248672326) (lf 1130493675550572552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050675216444) (lf 1153012773199069192) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 1062934733740933134) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227943) (lf 9002893890470824935436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 90165322760228) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7379517363785671557136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 7896017207143898185774) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 1008913529384468508) (lf 140750642348100) (lf 24740957921293)) (node (lf 15772016811) (lf 8264925057125391384604) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 123157516910646) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 7822230222052832739358) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 1130533257969762312) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 118756383178760) (lf 3187075) (lf 3187075))) (node (node (lf 14564139145) (lf 16912769148) (lf 14564139145) (lf 14564139145)) (node (lf 499739) (lf 7379562412976084877352) (lf 499739) (lf 499739)) (node (lf 193520556802128) (lf 1130537656821645332) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391803) (lf 972859992413749262) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 734172510832263184) (lf 828753596270444582) (lf 1006706695)) (node (lf 127005875298439) (lf 7822338300747308433424) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453701) (lf 7896125293534955274286) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 1130531062973005892) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 1008913529518686238) (lf 127557845188678) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8265006121918684200988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 117660629778496) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1130538762775740532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537312389) (lf 963870381587324982) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 7822320294045380313118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1108004264716713992) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 6198817656675055681552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372394033306) (lf 8265105207707556298792) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 9076861011850404134926) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 972885281718435862) (lf 90119)) (node (lf 1581201) (lf 9297915697060171284496) (lf 1581201) (lf 1581201)) (node (lf 12819292335) (lf 7527091331768779194412) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740061023700435124228) (lf 954852740864573456) (lf 101160439038008) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557845983368) (lf 109963242962996) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127590605) (lf 138005084799046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671497359) (lf 11275624488) (lf 140753998102608) (lf 10671497359)) (node (lf 1071961176664227982) (lf 6641584558137745408030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 123159530176596) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815033) (lf 6789140484234552836104) (lf 7986815033) (lf 7986815033))) (node (node (lf 12282159251) (lf 918844280247222307) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 7822194198753371848744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1130538755796418572) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 972868788372684812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3228009) (lf 8560036937906308562980) (lf 1335435)) (node (lf 99517413531813) (lf 8264925050528321617936) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1107976778201088038) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 810737553593761820) (lf 107757508804676) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 6715389547731715719196) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 8265006136212335362102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936169) (lf 127557845606504) (lf 17248936169) (lf 17248936169))) (node (node (lf 5435957263) (lf 11544059948) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 7895981169550786134046) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 1130504670667014152) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719069) (lf 8560117987306438590472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1515671) (lf 14227767363) (lf 1515671) (lf 1515671)) (node (lf 101717107974313) (lf 7379508369780556333096) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 747682760227078164) (lf 6376054815) (lf 6376054815)) (node (lf 3260715) (lf 1062926485121794060) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 1062939679261327396) (lf 9463472261)) (node (lf 30239724216359) (lf 9297978747454954586128) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 7084369475098456277038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365787996326) (lf 1130538758749208632) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42334217805837) (lf 13087506460) (lf 1098997069488488516) (lf 42334217805837)) (node (lf 3020251149) (lf 7896017197248293535772) (lf 3020251149) (lf 3020251149)) (node (lf 14899822734) (lf 9298059838636526469184) (lf 14899822734) (lf 14899822734)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 918841538447507508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 7084369466302363254814) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 1130537656016338952) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 1098953083654291464) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 6198808649475800924176) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 9298023796645367906344) (lf 1007679) (lf 1007679)) (node (lf 17248821469) (lf 1130511268676403222) (lf 17248821469) (lf 17248821469)) (node (lf 3408193) (lf 738668409583337486) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 878294295977984016) (lf 882796791127900198) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 8265096187314162008080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1098986071620747332) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 13087522846) (lf 135254426697798) (lf 112711552966797)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9298077857433082495048) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 6789032397843495747592) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14295408773) (lf 12214362166) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 7896125284738862252062) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 1153049057083326472) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 6715326490739862650896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 137999715713060) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 972868788909555732) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 1044953870872936470) (lf 548883)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 100067101294636) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 137999849930790) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083120300038) (lf 1008895936393117712) (lf 1062950674377605176) (lf 9740205152083120300038)) (node (lf 7046897705) (lf 6420223628153316507676) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 112162266251316) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 17181925446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 1108015265201700972) (lf 11745222795)) (node (lf 3154485265) (lf 7527028273677414498334) (lf 3154485265) (lf 3154485265)) (node (lf 9003002018649834406084) (lf 138553498501216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716105719864) (lf 8560027915313891016712) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 6641611585233067819048) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130504671069667342) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 972878683977482252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 828752496087728164) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 7084360451406527102992) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 138001057890360) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 900827138327379996) (lf 1071964470836248644) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 9297933718055750565916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 109963377180726) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843176) (lf 130856380489838) (lf 15973843176) (lf 15973843176))) (node (node (lf 5435957257) (lf 900827139535339566) (lf 5435957257) (lf 5435957257)) (node (lf 16308936883) (lf 7379481342685233922078) (lf 16308936883) (lf 16308936883)) (node (lf 1108004270019068054) (lf 137997836664840) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606975708) (lf 882780299124572168) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1220745) (lf 1135024764781297750) (lf 1220745) (lf 1220745)) (node (lf 12416639145) (lf 98967321215016) (lf 12416639145) (lf 12416639145)) (node (lf 14967038111) (lf 85222083837972) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 1044953870201847820) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 140748494864420) (lf 10000375941)) (node (lf 100617059377319) (lf 7822284257551779889168) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 7379562416274619760686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 138001863196740) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 9076861041537218084932) (lf 112709673787531)) (node (lf 7315234853) (lf 7822239228152575868956) (lf 7315234853) (lf 7315234853)) (node (lf 130856783528078) (lf 8265060184905422045248) (lf 130856783528078) (lf 130856783528078)) (node (lf 8389566517) (lf 1099008061853302892) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 1008905279020490804) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 7379562407478526738462) (lf 134702322573461) (lf 134702322573461)) (node (lf 778323) (lf 140754333794312) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 1044909887320621064) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 9298059825442386935848) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 138003206029334) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 972878684111699982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 783715955024183312) (lf 118758396526630) (lf 4764917767)) (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 140754334285892) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980976582794) (lf 864783498371137576) (lf 140753998102598) (lf 7527046286980976582794)) (node (lf 3154436111) (lf 7896125283639350624284) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509879364) (lf 117661166649416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 972854494452875272) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 918841539252813888) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 9298113863140357341214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 85221547048972) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 639588118269378572) (lf 3178773) (lf 3178773))) (node (node (lf 14966579343) (lf 7822131135164449013776) (lf 14966579343) (lf 14966579343)) (node (lf 4094009373) (lf 7822203208151649861676) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 138003206144036) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 1098959680724140052) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 140751985098774) (lf 1204357)) (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 7896071249239915102252) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 138003206160422) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 1134996725959720976) (lf 1071975470918910008) (lf 13490004103)) (node (lf 92919941079177) (lf 7379454319987958022172) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 8265105214304626065460) (lf 1663115) (lf 1663115)) (node (lf 1958123) (lf 138004279394384) (lf 1958123) (lf 1958123))) (node (node (lf 11745353871) (lf 900827139401121836) (lf 9076861061328427384936) (lf 11745353871)) (node (lf 4362444841) (lf 9297915704756752678942) (lf 4362444841) (lf 4362444841)) (node (lf 9003002017000365523092) (lf 698139315229851656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 747672309632122888) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 1008918479804039244) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 7527055300772736909352) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 137998239399950) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 1153022669072302092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1153022670682914852) (lf 2483101701)) (node (lf 125905692565637) (lf 8264952072126085890064) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1044936279022436408) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 954870333855924252) (lf 1062957271447371844) (lf 13624500363)) (node (lf 11745468587) (lf 7379481341585722294300) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 8265096208204882935862) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986913395) (lf 17181925592) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956873) (lf 1135002774548742190) (lf 9731956873) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441764553) (lf 138003205914632) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249050817) (lf 9002893888271801679880) (lf 17249050817) (lf 17249050817))) (node (node (lf 14564139157) (lf 1135030264486920288) (lf 14564139157) (lf 14564139157)) (node (lf 12953526441) (lf 7896026211044618059816) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506487) (lf 1108004264985149452) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1108004266595762212) (lf 13221666949)) (node (lf 127005875314855) (lf 105562780467216) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 105564793733166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474212521) (lf 118760410406980) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 954852741804097566) (lf 129749620490310) (lf 95117487743109)) (node (lf 130303739125925) (lf 7379562406379015110684) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 140754334613612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 12080144436) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 140746615816200) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 7822122127965194256400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 112161460944936) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 140754333909014) (lf 942147) (lf 942147)) (node (lf 3260741) (lf 1044913185855504398) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 819734300642795536) (lf 1062968270456193062) (lf 11208302727)) (node (lf 2751782921) (lf 6346391615862070296604) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906181) (lf 7379562419573154644020) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639725) (lf 16846094406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 900827139132686376) (lf 134154915053648) (lf 25840603766799)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509764628) (lf 7896161338824648720460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805189939383) (lf 6789041405042750504968) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327059) (lf 963875879145463872) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 1130531059214909452) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 1153003977374351372) (lf 3211543) (lf 3211543))) (node (node (lf 1302673) (lf 6346436645261274316816) (lf 1302673) (lf 1302673)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130533259848810532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391829) (lf 140751985082388) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 747680006213517334) (lf 90117)) (node (lf 1581213) (lf 7527028265980833103888) (lf 1581213) (lf 1581213)) (node (lf 12953575607) (lf 9297969755648862617644) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 140748495478820) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 918823943845543952) (lf 882806687403638840) (lf 1122313)) (node (lf 3825541157) (lf 7526983236581629083676) (lf 3825541157) (lf 3825541157)) (node (lf 118760746287240) (lf 9298023803242437673012) (lf 118760746287240) (lf 118760746287240)) (node (lf 16980484301) (lf 130852286480454) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956875) (lf 1134999476013858856) (lf 1108015258624950352) (lf 9731956875)) (node (lf 1071961176664260774) (lf 138548935098396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 123158993305676) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805122822326) (lf 6124994647185017716744) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10256777044239291965458) (lf 12886237248) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7010591510958326464662) (lf 7084324435803647606824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1098963530625744908) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 9076536751577721241612) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335431) (lf 3162467) (lf 747687702794911780) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 7379481334988652527632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1071947981182058534) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 711654505380560924) (lf 9076861034940148318264) (lf 13490069641)) (node (lf 101716168319113) (lf 92369446043676) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 7379562420672666271798) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 138005219033168) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 1135001672419213347) (lf 1153056760375722092) (lf 44531361898509)) (node (lf 1369119578441187344) (lf 7084324430306089467934) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 12617996332616565440534) (lf 747682759421771784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050138345532) (lf 828737102924939272) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237141) (lf 1008922875703066708) (lf 1237141) (lf 1237141)) (node (lf 4362543145) (lf 95668786282536) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 140754333843470) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 1153029266142167052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 118758262226980) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 7527091316375616405520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 8264952088618760306734) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1130534360702631992) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 1044953873959944260) (lf 42333143965709)) (node (lf 15771984011) (lf 9297942725255005323292) (lf 15771984011) (lf 15771984011)) (node (lf 16040681615) (lf 138550679928886) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 1099005862830047336) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622493385) (lf 1071941932593037320) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1044909887320539144) (lf 3195139) (lf 3195139))) (node (node (lf 972878684649324680) (lf 16912449603) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1007677) (lf 7527136365566029725736) (lf 1007677) (lf 1007677)) (node (lf 15101321433) (lf 140754333892628) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 6125057700878335901710) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 734173610343907344) (lf 972878685722312742) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 8265060158517142978576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1062957274601717828) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 1134996726899245086) (lf 129756868476998) (lf 95118293049477)) (node (lf 129753983303820) (lf 9298023790048298139676) (lf 129753983303820) (lf 129753983303820)) (node (lf 16309199059) (lf 9298167925027583557696) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 140754334679156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147990677) (lf 1008906383028650038) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296204436) (lf 9298059819944828796958) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 140751984984072) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 117659019165736) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 972859992816402452) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 118757322702870) (lf 155655)) (node (lf 1843345) (lf 92368640737296) (lf 1843345) (lf 1843345)) (node (lf 12819292319) (lf 7822239236948668891180) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 954870333050617872) (lf 118759604404280) (lf 9740205138888510980100)) (node (lf 57728185999397) (lf 9297870667660967264284) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296242312) (lf 7822338320538517733428) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127590573) (lf 135250333057094) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 11274838056) (lf 1099005866923688040) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 6715371534432717832222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 138552693194836) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852597305) (lf 738665110377365512) (lf 7852597305) (lf 7852597305))) (node (node (lf 14429642899) (lf 918844286085726280) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8264916056523206393896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 140746883817484) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 7231952416195958210572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3309929) (lf 8781397866791225835556) (lf 1597579)) (node (lf 95119098552453) (lf 9297942718657935556624) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 140754334040102) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 810733699330375708) (lf 118760409710660) (lf 1138699)) (node (lf 828755251310133384) (lf 7084324429206577840156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939107644646129676) (lf 9298023804341949300790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 138004280311912) (lf 17248919785) (lf 17248919785))) (node (node (lf 1140957193) (lf 11543273516) (lf 1140957193) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 9297933719155262193694) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568621101266) (lf 882790748243132424) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141304224653533) (lf 9002839845076273135624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1777815) (lf 14228676692) (lf 1777815) (lf 1777815)) (node (lf 12416639157) (lf 7822230227550390878248) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 1130504671472320532) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 1098955282677628940) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 1071946878650286116) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 7527091332868290822190) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 140749837656120) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 756694358199435294) (lf 1108004268743245892) (lf 81000833945388945089052676)) (node (lf 7315234859) (lf 9297969746852769595420) (lf 7315234859) (lf 7315234859)) (node (lf 15973564558) (lf 109964048269376) (lf 15973564558) (lf 15973564558)) (node (lf 8389566579) (lf 140754334580840) (lf 8389566579) (lf 8389566579))) (node (node (lf 1220629) (lf 954862087988478004) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 7527091324072197799966) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008925627905638600) (lf 1107970729612066824) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3350935) (lf 1107960283043250184) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 6346382602065745772560) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 105564391079976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821465) (lf 85222218055702) (lf 17248821465) (lf 17248821465)) (node (lf 3440961) (lf 972867688995258382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 774698303698001936) (lf 882796791798988838) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 1130537660042870852) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6346382602072256233604) (lf 774711505823563816) (lf 17181638726) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 9298059818845317169180) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 112163608428616) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 7231754255613330292744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295670933) (lf 13087719478) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508519) (lf 8265060166213724373022) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 9076861008551869251592) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 90170356006948) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 972878684514353172) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1062968269382451222) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7084324422609508073488) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 7379562415175108132908) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 91269867634726) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152083120300036) (lf 1008885487811190800) (lf 140749837041720) (lf 9740205152083120300036)) (node (lf 7046766601) (lf 6641584557038233780252) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 14496784464) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96217938911367) (lf 819749701120606252) (lf 1108019663248212084) (lf 96217938911367)) (node (lf 4362461225) (lf 7822176178857304195102) (lf 4362461225) (lf 4362461225)) (node (lf 8117540287063797563540) (lf 698134917183275016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715971502136) (lf 9002749773083725561864) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 14429642887) (lf 954875284275494988) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813353) (lf 6715398561528040243240) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 1130511268139532302) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3244397) (lf 828752496758816804) (lf 1089541)) (node (lf 125905424130181) (lf 7379508356586416799760) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412128261) (lf 9298113870836938735660) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 138001057972280) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 918820090991370268) (lf 140750642266180) (lf 13624254603)) (node (lf 1044936279962468488) (lf 94568469331996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 7896125297933001785398) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181819116) (lf 138004682965102) (lf 17181819116) (lf 17181819116))) (node (node (lf 10035389073414974177288) (lf 918829992434565166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 7527055295275178770462) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101206) (lf 85221278613512) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153060609606910172) (lf 972885280778911752) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1515669) (lf 14362001475) (lf 1515669) (lf 1515669)) (node (lf 106115288703145) (lf 7084369471799921393704) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 137998641971220) (lf 1826975) (lf 1826975)) (node (lf 3162419) (lf 1062968268711362572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1044953871812460580) (lf 11074117765)) (node (lf 96218610196615) (lf 7896071233846752313360) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 7896071250339426730030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 107762542051396) (lf 15638257833) (lf 15638257833))) (node (node (lf 95118293049483) (lf 864780749256523806) (lf 1153055658179723332) (lf 95118293049483)) (node (lf 7315234829) (lf 8264961085922410414108) (lf 7315234829) (lf 7315234829)) (node (lf 53331750395977) (lf 9298077853035035983936) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 1130537662727225452) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836931262867980292) (lf 1008913530995081268) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 7527136360068471586846) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 1062924286098538504) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 7084252365015470014480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 109962437656616) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 1044920335768289302) (lf 876647) (lf 876647)) (node (lf 3178821) (lf 9076626824669780443150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 810727101253836816) (lf 1062940778772955174) (lf 4765048839)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 7527091336166825705524) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 10402529350) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 878307491728326696) (lf 127557845188688) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8265060165114212745244) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 9298167929425630068808) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 9002641686692668473352) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 954868685058244672) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 137998105182220) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 972855594232954892) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140077751713934) (lf 8264852992934283558928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7895990184446622285868) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 1044925283906158628) (lf 1925283) (lf 1925283)) (node (lf 3178833) (lf 140747421122580) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1153049058022850582) (lf 1335429)) (node (lf 1368227) (lf 9297933711458680799248) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 8265006130714777223212) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907717) (lf 9663963152) (lf 1098997068683182136) (lf 9731907717)) (node (lf 128104447402149) (lf 7527028272577902870556) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 117659824472116) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 129752774836304) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 918828892922937388) (lf 1153055660595642472) (lf 6420178585566483398790)) (node (lf 3020234769) (lf 92369580261406) (lf 3020234769) (lf 3020234769)) (node (lf 9003002018649834291348) (lf 698140414741495816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056427) (lf 747672310303211528) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 1135019267223158860) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 7822203205952626606120) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 118757658837006) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 882782497476739084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 882795691616272420) (lf 4630585349)) (node (lf 125906229436549) (lf 9297969740255699828752) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130531062167699512) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 1071964470836330564) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7527055294175667142684) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 9298113876334496874550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 11677319203) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 1044920334828765192) (lf 14564384981) (lf 14564384981)) (node (lf 17248821441) (lf 9076680864566774104072) (lf 17248821441) (lf 17248821441))) (node (node (lf 1515657) (lf 15033720928) (lf 1515657) (lf 1515657)) (node (lf 864792845495992488) (lf 8264961092519480180776) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 193520556818524) (lf 1130531059751780372) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211577) (lf 140751985016844) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 140751985213476) (lf 13221798021)) (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7527172397661583638574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638012073) (lf 118760410144836) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787525) (lf 963859941058854942) (lf 134148203872326) (lf 112709673787525)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 9298113881832055013440) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408787) (lf 864791188308672547) (lf 14295408787) (lf 14295408787)) (node (lf 828761849185206420) (lf 9298023791147809767454) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 1044953869933412360) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 8264843985735028801552) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 8265096200508301541416) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 140747018469390) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 1098997067475222566) (lf 10134610055)) (node (lf 7046766631) (lf 6420178592157042720796) (lf 7046766631) (lf 7046766631)) (node (lf 119310502109321) (lf 7527136372163099492404) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307900154029) (lf 127553751547974) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750411) (lf 918826693899681832) (lf 135254426697808) (lf 25840603750411)) (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259798) (lf 639585918575034376) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 1008911880586788928) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 1062934733606715404) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 6789140486433576091660) (lf 3277079) (lf 3277079))) (node (node (lf 1581215) (lf 6420223621556246741008) (lf 1581215) (lf 1581215)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 9076861015148939018260) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 972868789043773462) (lf 155653)) (node (lf 1843357) (lf 7822176171160722800656) (lf 1843357) (lf 1843357)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 140754334023716) (lf 7852630117) (lf 7852630117))) (node (node (lf 22541129293831) (lf 918841536031588368) (lf 972885284000137272) (lf 22541129293831)) (node (lf 2751766537) (lf 7822131141761518780444) (lf 2751766537) (lf 2751766537)) (node (lf 127556839309448) (lf 105565196386356) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484269) (lf 138004682096710) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956871) (lf 1135014319756378152) (lf 140753326932048) (lf 9731956871)) (node (lf 1071952929991475342) (lf 6346436652957855711262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 138552156323916) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 675614715594063880) (lf 7986913385) (lf 7986913385))) (node (node (lf 10256777044238822162438) (lf 12885450816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 7379472340983537303592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130537656284774412) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 1153011673955860492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3178857) (lf 747687703466000420) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 7822203192758487072784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 109962706092076) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1098969578946330662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261177481) (lf 734173611149213724) (lf 1153055657374416952) (lf 110512261177481)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 7527136373262611120182) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 17181139024) (lf 16040960233) (lf 16040960233))) (node (node (lf 1140973577) (lf 1135001675037114412) (lf 1153056760912593012) (lf 1140973577)) (node (lf 1369129474180055056) (lf 7527046288075924013086) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12618104422856248672278) (lf 1130494775062216712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 828737103596027912) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659209) (lf 1008922877850550356) (lf 10134659209) (lf 10134659209)) (node (lf 11511056563710617616424) (lf 6715425583125804515368) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338135) (lf 738675560972320788) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 118756651614220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 118758262308900) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7822239221555506102288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 9297969756748374245422) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 10940022812) (lf 1062968272469459012) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845455) (lf 7527172407557188288576) (lf 16040845455) (lf 16040845455)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 864790095440904244) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272277) (lf 1130534357481406472) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1062924286098456584) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 516147) (lf 7822284270745919422504) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 1130494776001740822) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 711647910458277904) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 9298077826646756917264) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1130533261996294212) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 10940039198) (lf 130856380121158) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 123158187999296) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 140754334695542) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295474325) (lf 12214255651) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 9003056017858387312648) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 6420178585559972954128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 9298167911833444024360) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131)) (node (lf 3260743) (lf 738671708118220820) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3473755) (lf 118757322784790) (lf 548871)) (node (lf 1843393) (lf 6420241635954756255760) (lf 1843393) (lf 1843393)) (node (lf 12819226783) (lf 8264961094718503436332) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1130511269750145062) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 963859940119330832) (lf 118759604486200) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 86871887822876) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7896125296833490157620) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 138005219033158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 13087604776) (lf 1108013066178445416) (lf 96217938911371)) (node (lf 3154485289) (lf 7084306415907579953182) (lf 3154485289) (lf 3154485289)) (node (lf 121510330671253) (lf 123159664394326) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716105818216) (lf 738665111048454152) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 140746884603916) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 828739301948194828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1153012775078117412) (lf 1335443)) (node (lf 125905692598437) (lf 95667175669776) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 882806692436803640) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 819744752848519196) (lf 1044942872669372484) (lf 1006739467)) (node (lf 1044936279962468516) (lf 7527046286976412385308) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 105565330604086) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462198504) (lf 129756868862060) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 94568603549726) (lf 12282405043) (lf 12282405043)) (node (lf 999917878962176150) (lf 1130511267736879112) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445872513900345131228) (lf 1153022668803866632) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563860617) (lf 1008923975214694486) (lf 14563860617) (lf 14563860617)) (node (lf 106115288719529) (lf 8264952085320225423400) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 882790749048438804) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 1107962482066587660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1098968476817162276) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 7379562399781945344016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 140754334187576) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 878294296917508126) (lf 140751985475652) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 98966515908636) (lf 59926403964941) (lf 59926403964941)) (node (lf 130856783528078) (lf 7822338327135587500096) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329415253) (lf 1071986464089030764) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190509587) (lf 963869282075697204) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 1130538755527983112) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 140746615734280) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 6420169578360718196752) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 7527172394363048755240) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 137998776188950) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 8560027918612425900046) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 774708755769425936) (lf 972885282792177702) (lf 4764852231)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9298167915131978907694) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1130538759554515012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 783718705078321192) (lf 140753058463814) (lf 7526974222789667537028)) (node (lf 3154468879) (lf 109961632350236) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 9298113886230101524552) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 630578719320277000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626117) (lf 918839882200645667) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 85221546967052) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 1153055654153191432) (lf 3244303) (lf 3244303))) (node (node (lf 10671546511) (lf 7379409277394614468624) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 7084333445201925619756) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 137999715794980) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 118757188485140) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1098997066401480726) (lf 1106053)) (node (lf 352291) (lf 7527046280379342618640) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 7527136367765052981292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 137999850012710) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907719) (lf 1008913528579162128) (lf 1044953873154637880) (lf 9731907719)) (node (lf 57728185999369) (lf 6715371533333206204444) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 201218077835310) (lf 16846094416) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 10671480967) (lf 864785690750451747) (lf 140753864687732) (lf 10671480967)) (node (lf 3154452497) (lf 7895963155152276619294) (lf 3154452497) (lf 3154452497)) (node (lf 9003002018649834406036) (lf 1130480481410842632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1024123) (lf 1153011673687425032) (lf 1024123) (lf 1024123))) (node (node (lf 14429905047) (lf 1008918477656555596) (lf 14429905047) (lf 14429905047)) (node (lf 3825655861) (lf 7084333443002902364200) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 85221681184782) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 8707691942095406694412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3309933) (lf 972878685588095012) (lf 872488965)) (node (lf 99517413499013) (lf 7527082309176361648144) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 116559775957036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 118759605100600) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 918841536836894748) (lf 118760409792580) (lf 11476787339)) (node (lf 1044936279962452104) (lf 6641611578635998052380) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886822541) (lf 9298077847537477845046) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181819112) (lf 138005085618292) (lf 17181819112) (lf 17181819112))) (node (node (lf 79724190736521) (lf 918841538044854318) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951382) (lf 137997836746760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703836) (lf 8560172030501967134728) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1777813) (lf 14362894422) (lf 1777813) (lf 1777813)) (node (lf 12953526453) (lf 7379517376979811090472) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 137998642053140) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 1071975467966119948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 1062968270321975332) (lf 13221601413)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 138001863278660) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093899) (lf 864777994370547742) (lf 14496170054) (lf 112710479093899)) (node (lf 59926403915789) (lf 9297978754052024352796) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388905489) (lf 112163071557696) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 1108015261108060268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 1135006073083625524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 7822284265248361283614) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1130481581190922252) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 1098953083654373384) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606868) (lf 7379400270195359711248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 7822338313941447966760) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 1130531059885998102) (lf 843811) (lf 843811)) (node (lf 3195205) (lf 118756785831950) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 140748629082150) (lf 9597689991)) (node (lf 57727112241189) (lf 138548129792016) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101424440460528091144) (lf 8264961099116549947444) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726061) (lf 16844980294) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980976582788) (lf 900812289282998307) (lf 129756868477008) (lf 7527046286980976582788)) (node (lf 7449468943) (lf 9298077833243826683932) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879316) (lf 123158724870216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 65428660084791) (lf 9076428662987640897544) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7822230220957683957892) (lf 963875879145439267) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 9298122870339612098590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956932425629850) (lf 118757658820620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 1153002877862707212) (lf 3277077) (lf 3277077))) (node (node (lf 1302685) (lf 9297870661063897497616) (lf 1302685) (lf 1302685)) (node (lf 8389107741) (lf 8264925065921484406828) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1130531060825522212) (lf 1990851) (lf 1990851)) (node (lf 3211601) (lf 1044953870738718740) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 9076861016248450646038) (lf 1597573)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 9298023798844391161900) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520453) (lf 10939924496) (lf 1108004267937939512) (lf 11342520453)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 138004547862608) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 918841537910636588) (lf 1153056760107286632) (lf 1187857)) (node (lf 4362444817) (lf 6420241643651337650206) (lf 4362444817) (lf 4362444817)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 972868788104249352) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 13691543628) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 7895990182247599030312) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 882782498147827724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 882795692287361060) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 98965710602256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1062950677531951160) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1098986069003206724) (lf 1155085)) (node (lf 15772000427) (lf 7822203199355556839452) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 116560447045686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 11678277678) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 7379508364282998194206) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 1130531058946473992) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304157438144) (lf 1153029265873731592) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1777801) (lf 15033172035) (lf 1777801) (lf 1777801)) (node (lf 516157) (lf 9297978760649094119464) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 1130533258775068692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277113) (lf 9076842996352382992396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 1153049058962374692) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 9298059812248247402512) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 109962840309806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 138003206406212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293082253) (lf 1008895937332641822) (lf 135247849717830) (lf 95118293082253)) (node (lf 95119165653132) (lf 7822284264148849655836) (lf 95119165653132) (lf 95119165653132)) (node (lf 1513262256791027728) (lf 116561118134336) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104664461525) (lf 1108016360619688046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 864791194952532022) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 105563719991326) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810635) (lf 738675560435449868) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 1071975467697684488) (lf 3260681) (lf 3260681))) (node (node (lf 14832345237) (lf 9297861653864642740240) (lf 14832345237) (lf 14832345237)) (node (lf 2056363) (lf 9298113868637915480104) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 1044953870336065550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 864770297587589136) (lf 1108004266729979942) (lf 11208351879)) (node (lf 31338833174537) (lf 6641539521041959993372) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 138004279394374) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603750407) (lf 918841537642201128) (lf 17181638736) (lf 25840603750407)) (node (lf 105015105872015) (lf 8265105201110486532124) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771155) (lf 9298113888429124780108) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928259766) (lf 639585919246123016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447049751) (lf 1008911876090257472) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 6420241649148895789096) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 1130533258238197772) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 738667310071709708) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 6715371526736136437776) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437)) (node (lf 3490133) (lf 738672806958759958) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 972878684648570902) (lf 548869)) (node (lf 12953297041) (lf 8264898028930557345808) (lf 12953297041) (lf 12953297041)) (node (lf 12953575583) (lf 7084369473998944649260) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 828753601303609382) (lf 7315693637) (lf 7315693637))) (node (node (lf 40134926016521) (lf 954842291477176336) (lf 8707746009480191049784) (lf 40134926016521)) (node (lf 7046766629) (lf 7895918118056491204636) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296242312) (lf 7527172400960118521908) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906480301) (lf 134150821412934) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938927759) (lf 11274616867) (lf 140753863868496) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 6420223629252828135454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 9298167936022699835476) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 6125057697579801018376) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256777044239291965446) (lf 13087801408) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 7527046293573482151976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 1107970729880502284) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 747674509326467084) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3211625) (lf 972868789983297572) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 7895990169053459496976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 774708756574732316) (lf 1153056756886061112) (lf 13490266249)) (node (lf 128104447385737) (lf 6641602571436743295004) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936173) (lf 17181925456) (lf 17248936173) (lf 17248936173))) (node (node (lf 44531361898505) (lf 11543085091) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 7822194193255813709854) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 828747552714588168) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 972878683709046792) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237129) (lf 1135023665269669972) (lf 1237129) (lf 1237129)) (node (lf 106115288719541) (lf 7084360464600666636328) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 1130493676355878932) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 118756651696140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1044925280483409956) (lf 4630814725)) (node (lf 1368103) (lf 8264961079325340647440) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 98967723868206) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 1107986673805738040) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888517) (lf 10469531676) (lf 1071975471724216388) (lf 24740957888517)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 15973728458) (lf 7822320312737077985344) (lf 15973728458) (lf 15973728458)) (node (lf 9224480056519836713138) (lf 1108013062084804712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 918833285130903604) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368585) (lf 1098963530357309448) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 1071931485487415304) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 5829873768000938803216) (lf 253979) (lf 253979)) (node (lf 516123) (lf 8265006128515753967656) (lf 516123) (lf 516123)) (node (lf 15101305049) (lf 1130504671606538262) (lf 15101305049) (lf 15101305049)) (node (lf 3375425) (lf 738668408912248846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 756694357259911184) (lf 1153022670817132582) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 112159850332176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 10603749406) (lf 134154915053638) (lf 112711552835717)) (node (lf 129753983254668) (lf 7527172387765978988572) (lf 129753983254668) (lf 129753983254668)) (node (lf 16309215443) (lf 138551351017536) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 5239505895649074839560) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796951) (lf 7822338308443889827870) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 9076842994153359736840) (lf 3293453) (lf 3293453))) (node (node (lf 10551960965571011592206) (lf 6641539514444890226704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 123156577386536) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 90170355925028) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 972867689397911572) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 1098960780235767830) (lf 548875)) (node (lf 1008911880251736208) (lf 6641602564839673528336) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 864796144030826654) (lf 9297978762848117375020) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 91269867552806) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152082650513412) (lf 963877532305375248) (lf 1044936275599687736) (lf 9740205152082650513412)) (node (lf 3825541129) (lf 6346436651858344083484) (lf 3825541129) (lf 3825541129)) (node (lf 5167996939) (lf 9298077846437966217268) (lf 5167996939) (lf 5167996939)) (node (lf 139104127393965) (lf 17181139014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 783720904101576748) (lf 1099008065946943596) (lf 10671480971)) (node (lf 4362461229) (lf 7379454321087469649950) (lf 4362461229) (lf 4362461229)) (node (lf 134704470204565) (lf 138552827412566) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818168) (lf 972867688592605192) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14429708439) (lf 13422362691) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 94569274638376) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 828747553117241358) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 828739302619283468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3178861) (lf 7231952429390097743908) (lf 1597587)) (node (lf 99517145063557) (lf 6715425569931664982032) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 112161729380396) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130511270958104632) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 1062957271447289924) (lf 9597722763)) (node (lf 1044928033423917192) (lf 7822194192156302082076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 9298059833138968330294) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198504) (lf 138004548747372) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5435957261) (lf 810743601377476654) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 85221278531592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975724) (lf 882780298453483528) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14564139159) (lf 1008923977362178134) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 9297969753449839362088) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 1130511268542185492) (lf 1827031) (lf 1827031)) (node (lf 3244337) (lf 140746884251660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 1107975676206120996) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7527136352371890192400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 100067235512366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 107762541969476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 1153049061109858372) (lf 95117487743115)) (node (lf 3020201997) (lf 7084369465202851627036) (lf 3020201997) (lf 3020201997)) (node (lf 15973728398) (lf 7896125303430559924288) (lf 15973728398) (lf 15973728398)) (node (lf 8389566549) (lf 1130534364192292972) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801122323) (lf 1008905283517022260) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 140747891343368) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 118756383260680) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 6641530507245635469328) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 7822320299542938452008) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 137998776270870) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 828740402130911246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 878296495001272336) (lf 118758396444710) (lf 2617434119)) (node (lf 2751782949) (lf 117657408552976) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 140750642962500) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046280383705464964) (lf 878297596123529256) (lf 1108015258624950342) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7822338307344378200092) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 116561655005256) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 630578719991365640) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108525670533) (lf 918839882200670272) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 7896161313535881281566) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 137998105100300) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 1153056753664835592) (lf 3457297) (lf 3457297))) (node (node (lf 12819095695) (lf 7526983229984559317008) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 118758262661156) (lf 1990891) (lf 1990891)) (node (lf 3440973) (lf 118757188567060) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1108004265656238102) (lf 1138821)) (node (lf 417827) (lf 7822194185559232315408) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 7822284272944942678060) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 118758397141030) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342520455) (lf 1134986279256350736) (lf 1062968271664152632) (lf 11342520455)) (node (lf 101716168335525) (lf 7084306414808068325404) (lf 101716168335525) (lf 101716168335525)) (node (lf 1925323) (lf 116560312827956) (lf 1925323) (lf 1925323)) (node (lf 201218077802542) (lf 127553751547984) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 140753998905462) (lf 11745222791)) (node (lf 4362461201) (lf 8264898036627138740254) (lf 4362461201) (lf 4362461201)) (node (lf 9002984002601856041108) (lf 698136016694919176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072827) (lf 6789149491433807593480) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532435) (lf 1008918473160097859) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 7379481348182792060968) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 137998239318030) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 9076626823570268815372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 8560118002699601379364) (lf 1409359877)) (node (lf 125906229502117) (lf 7822230214356251344912) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 8265105209906579554348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 138003206307896) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 954852741669879836) (lf 1044942872669454404) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 7084333436405832597532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 112162400469046) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17181802728) (lf 138005219836022) (lf 17181802728) (lf 17181802728))) (node (node (lf 9731956877) (lf 1008913530592428078) (lf 9731956877) (lf 9731956877)) (node (lf 16308920467) (lf 8264925058224903012382) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509781) (lf 118757658787848) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050849) (lf 8707745983091911983112) (lf 17249050849) (lf 17249050849))) (node (node (lf 14563844233) (lf 1135030262339436640) (lf 14563844233) (lf 14563844233)) (node (lf 12416622761) (lf 7527091329569755938856) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348688) (lf 118757658886164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 1098997065730392076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 1098997067341004836) (lf 11074183301)) (node (lf 100616656707719) (lf 9298023783451228373008) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027664485213765386246) (lf 9298023799943902789678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241449) (lf 118760409694235) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835723) (lf 918841536971112478) (lf 127550328799302) (lf 112711552835723)) (node (lf 95119232770189) (lf 100066027552796) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 7896161332227578953792) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 1130538762238869612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 12080930868) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 7896071241543333707806) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 698139315498287116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 1107960283043332104) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 7526974222785304559632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 9298077839840896450600) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 1071941933532561430) (lf 876611) (lf 876611)) (node (lf 3227973) (lf 118756785913870) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 810727102260609040) (lf 1044953871946678310) (lf 10134560903)) (node (lf 3825541159) (lf 6198817663272125448220) (lf 3825541159) (lf 3825541159)) (node (lf 12101532530700077006856) (lf 100067638165556) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127639757) (lf 14496784454) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 900812295390167080) (lf 130856380121168) (lf 1171471)) (node (lf 96218744414351) (lf 112160655638556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308434414017740820) (lf 138551887888456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805995245751) (lf 1152998479547695112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 117658348077086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1044920335097200652) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 972859992279531532) (lf 3162391) (lf 3162391))) (node (node (lf 12953313437) (lf 86871082516496) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1062939682415673380) (lf 1990819) (lf 1990819)) (node (lf 3244369) (lf 1098997066267262996) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1153055655092715542) (lf 1138823)) (node (lf 1466531) (lf 6715398548333900709904) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 9664225296) (lf 140751985377336) (lf 13490004101)) (node (lf 128105521160359) (lf 8264898035527627112476) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 138004682096720) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 1008900885470511148) (lf 9076870070726705397868) (lf 9346855575561)) (node (lf 4362412049) (lf 6641602572536254922782) (lf 4362412049) (lf 4362412049)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 8560036922513145774088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145159) (lf 13690830915) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 8264925063722461151272) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 1130531059349127182) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 972885281047347212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 972885282657959972) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 7084369458605781860368) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 138550008840236) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1130533261190987832) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888523) (lf 1008895937198424092) (lf 1107993268392165444) (lf 24740957888523)) (node (lf 11745452171) (lf 7895990175650529263644) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 117659958689846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 7527082316872943042590) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1062934733338279944) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 74772159971336) (lf 3162371) (lf 3162371))) (node (node (lf 1777849) (lf 15033983072) (lf 1777849) (lf 1777849)) (node (lf 499763) (lf 100066832859176) (lf 499763) (lf 499763)) (node (lf 193520556818512) (lf 1130534358286712852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 9076861010750892507148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 107213658325027) (lf 9076861023945032040484) (lf 1105927)) (node (lf 127005338427527) (lf 109960827043856) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479126669) (lf 1008893184392585246) (lf 17180524614) (lf 112710479126669)) (node (lf 129753983303844) (lf 7896071240443822080028) (lf 129753983303844) (lf 129753983303844)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 954863187500105782) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 7527172388865490616350) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 1098997065461956616) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 116559507521576) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 828752501791981604) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 1108004265119367182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 1153049059096592422) (lf 11208417415)) (node (lf 57728185999399) (lf 7084261378811794538524) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 7896071253637961613364) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676941) (lf 129752774836294) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 954870334661230632) (lf 140753058463824) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 116561923440716) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 972855593964519432) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10256632915856606773254) (lf 1008913531800387648) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 6641602578033813061672) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1071941932861472780) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 972867688861040652) (lf 3391773) (lf 3391773))) (node (node (lf 15100797073) (lf 7084306408210998558736) (lf 15100797073) (lf 15100797073)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1130537657895387172) (lf 7852597349) (lf 7852597349)) (node (lf 3539285) (lf 738672807629848598) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p38389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac7ff4005a08e001494452ab843609a2954c75901154a9e30a865c90771a4c409883a800b4104147800520654a9628783570dd500161368005254709e481251ab80ce49fc045400580ce108c10d8641235609a47ff836506f2413c926851f0fbe1f9442588390eae1dec0458005030947fe1098065012718e48ff40918122000404952a186f209a294fc421007610ea942c42925094a3635d928ca52713bc949529d8d761c9c372529b8d56414294cc77f0f154a5e16083e0a3c7478c3ea52958d761bea949c1b51fc94a2682090452512411a942c05925094a3637584ed0a0a4a32948c2130c760932947c64123554a3621d903ca5134a24319928ba506412a944d1d9250f00cc01d80371fca40f428384290c2a4a1623c8452a3df084c1b491ef01214a0e3549050a503019c048927f8ec249f63e287e923f549ee0de9044a4f30054012861f0a0a114a93bd265011d49d642592738eae023a938c08f08421d643b0884d0f8a1f543f4843b08b613b428e854aa4df204c3d2526da3f24714412526b806e068c7f2526985e6092a933c5ef0dc949963b092638f8a1fa48fc52618686055292fc42308ad497608e81251f92482417b9227096a0b7a299c4230fca115a298c5310ac614ca92dc53b09c214ba92cc6bb0c3e17e292bd24d249f493c0c251c98c3e14148e447cf88521f3a92ac03b011d494e028925183b64822927d2370fc9493631b851f08b5492e4159249811e0e2e409875e87130e241e6838aa48f012409a9214a48b184c32e524380d202b400952418dca0cc4374523d842648f23b6c8410ed948fe109827d049647b4047523d8c5e01bc126523b842604fc1b4824d247306143d1923790721dea91ac22f02e60d8a919c5af0a5548c60b285990a2948be10c805304791bbe24884c88dd31bbc2f086e8a45b1b443698cdaa457133c26380b7023548a631182448a0314042ba5227815e03aa912c6bb0dcd488e35d861f0dcd48860628fa8a43f10241c1521da43a43ca416c7c510590b5642587df23f10896108803f05aa089290ed0f90e16423290dc6bb22ad48660b8835ea42f02bc08d5215815e03ba381c7170e791bfe37f85e90e05484e10d92118c8e09aa907c4052301211e214858d0b1e11523e1c3cb0fa21f0a3dbc8470f6d483616f82e7057603b2905c6fd0df60e042965209815e03b2903c1cf039203b2902c4e30d8d480e10e82bb006148068fc91d70121476603391d8a3ff0dac12651fd804617e28fdc63b23f3108c22c5113a2261c2c84e51f7884601cc22d51f5865a0f828f9c707212947c610d86450bf147be12691ed8ea61d5a8f5c5ad099147a603a91ba9deb04bc0988ef4a3cf479c51d86cf146d479e36886d314d5479604687958f2a478e4268758905320a43d7c8410f5d4786327824b23bf1d4c41251dd90961eaa8edd1c50fe547662118459011a475e3ef884b0ead475623984671a61474e15c83009b83391419f8dc0a3a31b3c5d551cf89e2473642a87fb908e1fea8e4c42908f6013c22948518b1647243a6c8510e9a472e40b85baa393162c38f484587ce10523a7c74f1089471e2be871e8873108421c51c590961f7a8e1c36b1769470610882248e3f1c5438f51bd8e3246f28dfc4210c0211b421c51bd8d7a15d28ddc2b9016a046a8dcc6e10e6103d60c785b103e503c6078801701e946de2ca843f097146d636e86d70bf120161f9866d0e45149629288050f191cce2cd8732a3670864026862106aa0a8c12151b180b2113a8d7c7590e8b004c3a28742a35b185422651ab84360ddc14f82688a17180c11244ff89fe142c2ba51a983a2469e2da820ea34b02d417b811aa3470cd41f051a18b2a12f28cfc32d0709467684690f30e1243ea3ddd16b0f751ef641c87bca33710a410c805b006146662708574a32f0d3c1f051958b2a15d241bc84b106d464e8b58826a323188c02d84508fb7204c3ed516b909a1e523cdc6bb0e01050e0a183e08e971d2c3cd40bb839e02ea3c4d16b0f11463e2c7918d892212e28c5c22b0061460e8c187888eab1e243aa88150b7946263238268a30f086c135518582320c1a8c1c85d102905a60ad81690061460615c8306a2ff1654289517da2da16f28bdc7d70ecb21043b247758eea05528bcc8390ee920ce4208832a2ef1aec37251758e2e1cca8b9c84d0fa945c640a880190ba20028b7c77f102d45b68988816a2d7217442748058e9e20128b4c7b516ba45961018a8c8f6b07ec8b247818f6a211c3c0516783f633528b2c1f515c9458e3ea884d104d458636883ef0e41457e15c8302a2bb177437e515b8ea221628acc0bd0cd2454a8abc6430df945361f6914c871b0e34185c3d50615455610e821f07c1454e15c82e2a2a312542ba514f8e2e1a3c39a48238e2a208a8a6c7150b161b44390514ba26e10528a4c7c90eff214c3bf514784520b728a2c42b085a15d28a1c4df09e9450626f8524a27f052c3648514a27b0cb489dc2b907c144e60e2858b03a944de89887c89047162c39047cf8c3e114a3a9c84b0f391d063a987ce8bb71d0441185daa26b0504018513389c21452898c85310a144be3e3912d90ba1e223c7c81f0f1d44ae05e82e28f0b176c412884b10451d463a88784a25307142bf83e703a917060e385a707fa07a22dfc5c10a9a16fa893c497098d) (ReplayFast.packedGroup 6 0x1e744258757011109a6037923a8197165428a400581963c3400281c120890016820826901963c3403c90250c7601dc7ff805f0846411c81982770a361e9c3e287e9000a18fc229400584d2017c82080cb1e1a01dc7ff8079204a40cc13b851b0f4e1f1441e80751f920bc431d8097000a117c823865d0c224124945865f0d25032e82281bf019509ae4268830819740cc820904504d2017c135807f00fa3ffc1be80cb209d132e2658565099d09a63ec82688ed3212c3b4477b85a6181c25281f08eef019c09f875e8ee74774191475f86de147c91c929084d309a4822432584260c92134c26920811d7634987438f4e1f1441e47018c2a1c02229d04f0a3e1172134c26908a609ae812903300e6001422f904701061194155903d0c2a197431f904f06fa4a22134d04504d2019c0388f0d035a3ffa134c1ab04d6411c320821b20663ffc3a1904f06fa3c34150826704d210241c383d525060c1a3a1cfff04d6032c229c1bd1e19032e7e490470c82086c8198423000a117c0418465250e0a3c092903d011210a430a8759109a1d0c3b187731bda114c8d6928500aa12747f28f7d027a04fc0569243019a032c44382d302a24124439867324b20d8a135c1ab04d51c06283928485c321743df83ca84d7411c3209033000a117c7ff826b209e0df478682a1248a0b821bec36d0a3e001422f904708ca4a1c147903d085218541be8453250a01547f28f7d027e04ac0c2808908af1dec41c875c86fb1414170c707209909ae8238641043640cc002845f04d60a84935865d04ce09a4922903d0c220bdc1be904d2092115c02580491fca0d8c7be82e120a20d0c25282d317fa2ffc2ca84c088af411c3089049209a178c819800508be37ac0548135020206dc7be82e100623f941b182d3029241441a184e517fd09ae7ff90470c82086c819800508be3c342329287051e40f421486150cba115c04487590ebe1d5c426881310961dcc3d887771bda114c942801700aa3df4380836504d60ba494d92c506451c067ff8fe5027e40cc8238641000a117c0c2817f0a3a078c2a58701209a0d8c1058343145e094408d4ded89da141c2828fe5209a04fc93044579bda37ac08e812b24e23df2002d04708ae001292bc5ad0b99414630a8613256a40f222bc4570fb306fc8224457a4f6115a3eac5cf23f1115e786904100be115c03f9025034640cc13e8fe50eeb00dc95b44579e1a41047ff8457208a40cc02f928708f215042a3903d20a24a1c819842300be19040da8fe5027e1dd4827851f06da495a3bacfe520661f5438087d9209a20e41a184ef0ee91f567f28701209a182c277843a8e03184c35d86eb0e021746196835a88af3ffc78690332082115c3ea90452066017c94385d120a3409413e808f23da146a3ead04500be3ffc82890250c82108c9439245011641343ac884d0faa19742fd8615207a4a4c21d505184fa18ec8f7445788ae41122e8c07d20a1115e1368fff1e1a40cc02f9287011e1d7c40987a50a36409403e8fc9024a06d422b451b86d24a4222bc05f1ffe108c1368f0d250e023c3b087c50fd24934827875f10261e943ac884d0ee61f548198023004a3f9409f851b02aa13b422b826d00be14742a581fd041627b40be8a412522095c812451b8c7e4a1c211833b0686413430986bb251a1b9c2fc86710ba1145e28b855b0a35024e039927d01250016002927b1e194b161699048a58710a422952c18ad6159429552bba43e1024951c3d5060149d62fc82c10d360c1a192c24b064a47768ee879ca4d71904150847d254d02164258776800b411c0428004a4a315ac29546318852015495d4085a08202141368067051e09e40929033204a3f2410d864104d20de4318904e810b4104042904500ce173c9439276a47f124426640938426024a31cc0650c7248fa0f8c65f0cdd02160f880852545412e0ed80ec907704fc0c240858c82086c0f8826d04d20214147812520663f241bc904f208218c6320821b04da099c17f904b0c620ba494d92bd20921f9c32f883a83e307c48205051824a3f220f8c06720a2413c0f8902524de3ffc9359250a4df108c1b7924d2522497693787e6a4a34144827806724ea4af20f8d051209e086c033811d1bda37ac092812b1f923df405792bd0fbe212c3ab92bf006600ec01b903d1fca10a492881db006212cc25781450aea07c492e9216a57f019c04752bd8c6e47e295dc4b508a14ae60958f7d007600dc81e8fe5096a4942828d29b20824144822527f8b5e15d2299c77b107214ca828d051204a019493f9287011d49f693e87a6a56f47ec93ad2750fbd4ad6277904ca0a3410410d90490c7e019c8288267256a023c9439044a56b0ba43b087c5107a04947e482ff2096197c3198692a56718cc8fc525180a2047409292511f91414608e812502563f247be905120894ac60ed805101d949c6057821b085201542288453006212cc25784e5256141468288deb1bda195c32d92b3207a4a1c03386a90b96412c3199270a56710a402a845108a612cc25784fb256315d42d781f1242e094437f5263a4c61e9a957c06723f14ab61be837f07c118162e791d88ba34124303903d0c0a41342fd85d10b9e41140338429250e11e4282808d08a646b43b0801b00aa1f143f4845b0a3a152c2c784bd09264964827924d2513)) (q (ReplayFast.packedGroup 6 0x3f1413d92d324f93f9e26d928f24dd093e30380ad00820b4c066917b087105fe0de90270ebe117c0d390230376108c0de8fe708fa18ec8fd824f0fc21f943f492370f4e05fa811c75f037606f422f928d25ae408a7f3c45f20524984813845f00d640ea127d1e1205d05fe03582130376069c0d8903520023f9c1b4813f008a093c0bf8744a0774a9481a905320024b3c81d52e3893e46fa967c369259d4b8694784daa07740ec82152df892212da96ec1bd09014b6e4259256a5b3186c22a52d780d647cc82152838b1a144a81dc47b2075477e8ef9282a5ab1aec82852d3904a4b468e291faa59f18bc8ef824ca59b198440852cb8d421aca8edd1db09b549be020926ea593182c21d52c7849a497422d52bb89b6193c24e92c8a53716cc20581f2a07f0bc412547478e8e03fa818c04f1ffb18542284a418d42132a439c63f0cb91d7e0de8fcb207e1d7c4398049034e04ec0dd92b914824a6c9304a41a08a40c47fe902306d204a41788a412576288a81fcfcb258e01e43af88730092411409d80a904da410c03690530c5a04a48fc87e3238a1fdc41284db24fa193c24e903f259317ec22850598a3e4162963c1bb0ebe069c81a9001204e4a941b4927b20854b161b4927aa3df02cc076475fa08a1d7c0de904e8ebf21cc0249045037a06c40dd91ef0c2a4b0c3af8450a5730a8403c80a8a53b18fc94a475f8b2a41148f781a72002132c905851524d64a6c94e8fe720b21d7c82152b584361914955803106660522814d029206e09ec8104873837a21ca3a3c76d0e8d21ce4398fcaa567144c2b584b890e706c48228873209e069c425918d208640fc7bf90011fce108c0368041024602b4250813f13124aca947c7f70fad21ce0de8fcb037a4a3c82284cb20864ad403c864510e604a452f52b59efe048c056902700da47ec3f1876d05e203fa439c0a110e54ace3a387f709b54a9681a905304fe409a950c50f0f9d4a6e81a8277204d4a3e947804f0c2a114494d92c2a53b18f494a475fa04e04fc3af529b8b2a132c24886a509794a4e24a80baa523379c6f48574871b10241c6528fa08a06f48f747d58faa10e2946d02304ee40c2945d16324f9477e8ef927ca51349f43008045104e4a1e8b9843aa50b127426d528380d60bc4317824aa4fb1804327527ba3f649c692e9268a4df12848df5261a4c23f2c8f99026a4b301b48f951b9a37247ea926c61b08a1482e2b1856b099147ce8fd863b05e246e28f7d04308ce414a8f0c06d23f618ec178827723731fa43d3824aa0530a4413b9028a2c31914133504fa086118481f484b8ab2212a42ec5ad0ddd214e8bc8012909b197c3ae484b8aba1322420c57f0b7520fe323920a903f09f48f7481d8c5e413a409c5fd23c11d7e039875e902310a492c480f80e649ba406c4232499146e039851a90171c148f9450b8422142a402c7151009202638b91b883ab07140ea41e5838e07920f5c1c703d51c9638a87248447084411142278422089a0ebc1c503ad07660e281d883a707140e94435884210d221bc421086d10f6210843c83d3071c0f441e7838e079a127c213049d116e211845a8497084c12547d18e2a4582390c7150e411176211845c8e471c5439147918fa21e423c3c7d10f0d1ea640f87a88ffb207c40e47c5903e1ff23b0c7c50ec11f9e40987e68ecf204c3b347f1907e1fc23f5c83f0fd51dbe41f876e8e93214c3a443cb90a60f2a3f6c8530fd91ece42e87b28fef21043fb4763909a1d8a195c84b06551cfe425873e8aaf20442ab47c1901a155a3d9c8090aad1ea640785568e93202c2ab43cb8f820f2a195c7b306550ade3d482b680271d2400947478e8e004a39fc73f002549b603692b2a4d301cc9485229843248a2902c719240908963048224a3f701cc8fd40f5839603d2399c7170e6546c621491b0a35b10a48d651a580fa46920a4c1cd02911b1e38c86c6858b087416242678436099a132c21b04c907860e481e0848b086412242438432090a11fc219047d090610c824084c7086c131444f8852113a22ac42908a9199e38d86668e631c5c398472f8e2e1cba396c7170e590ce610f8338847b086411e41f3839607ca39ac7170e69208e1fa882288a310a4228444d88521132826c07f2099498e03f928ea32310a48c8514f8b36453a930c06d00e63f0a921c3d5079e0e1291dc4e10a5548e635086b082ff03ec0bf52118d421ad2827c27b209d18c630d8630a27b102489e429d80f20a7422947a78f8a1e9a8f0c2910c9d462624884bca0a3190c37d504f84260bcc8f050478c5a498a822d0472089413610d838123114126936864ea08f06f400250418ad614d281ec21b06f2191c13250338b66409624884c688a7086c2294fff89e23f9640b87f990a61fe27e4c02702e914362d9820e8a031434280443b884210ea126c21304993df631692649e1b01fc10d8381242137b630c929c9bd718b48fc4a2f8d761bf2443c111006121ce10d86a104cd20f61099268907302cc2ba48318c0218a4327482d82560232002c00520811f7e316926c88b31aec30f92a488a7191c95040059e1a019c002846b0c5a108c22984588fb31aec3dfc6470df51ec61bc86fe8f3b1d84416864e899f20b43b04453800a11ac31682930fce1f7c409884b10561d5c0478091257241242fe864e86fb) (q (ReplayFast.packedGroup 6 0x1d642e7863b22e645ac21c843b2102127425084ed05360a7c7df905f214602bc8e082270d2e4c14163833b22423fec3758051237a077c0795119a60e04ac8f244b3a5fe12cc7b544afa5fe3dac25784b380ce43ba257d0ef25fe3dac88c80330076434401b8ffb006a3efc0d9927720be1dd47f0869525fe3b5c76a82b300fa02bc2148219006205140ad9123096612bc2628574a2334bfc7b5911908d618b49329286a56f01f49455287a6924bfc0478f6aa4ef4bfc7b5911921de11ac3168067007249da939c039025647949004775a50e4bfc7b5877520be00e434a8fe120b24204032934924e64adc8775277a69249da95bd309250f4bfc9438f6a8eeb4bfc7b58775250f4c3c8774775a1de4bfc7b587751ff600dc34a8fe120b242040329349256d407627792c88eeb1dd488c8695250e4bfc7b58fe120b24204032934900ae4c8480e814126121d5c996808ea58f14741b292c6a6131a547f0905926111dd699987751ff606e488847758d2a3f8482c908125fe3dac03293490ee94cce34a8fe120b2420497f8f6b00ca4d2485193332695465e00b80b5232e090a999d33726654cb601d803521a23efc057919aa50f3f8403d90ef25fe3dac996911908d6407434a905921024a1c97f8f6b08d64d24032835326971dd47fd5287a5fe3dac7f090ef265a446423580150d2a416484080652692090c2fd86230c424344242912100762ea404787590da64a1a80ec6951fc24164840901d26924b14851532d8d2a3f8482c908121de18ec03d901d25fe3dac032863d0c2e4cb4851865d08be440c098881ea6933f8434a826d20b24d24840505980fa41629a4d2ff04f23daa9a3c76101214d160298240a65f188c997534380ae4c829a0c29b04854cfe1f086bf06714cf6311805b25d14cee133913d25554ce603f837725554cde02b862106b2090a99ac055089d4cce3859120a403180c98351238c46016c22a4fe19fc21a5490091190d52448a996c1bf2221480697f8f6b024a0a4c97f8f6b00c243bc235862d24014c6e316846b0072180c3ce51d7858a0f8288fc66505893f36301862925e64c1a34ad32d1f9a3efc88f8695223218a48eb92ff1ed6440c98d90eea66304ac048532f80b64b0a3cec79d01194cb634a911925fe4cb47b54fcd8d2a446497f8f6b1f9a4cb623590eea64f127421c4fcd9f9a43ba825c82b071602427e6d11f0d2a446431491d725fe3dac0338fcd023a47e48ec87e3006600e401d80370fee417c8688ffb0c46440c99584db254a17fc24e84892242142422a4fcda5fe3dac033911f0d2a446431491d71f9a015486890498c0241227e6c4cb015e4bfc7b58067223e1a5488c8629264e00dc7fd904b093a440c0988fcca65718a482453278d2a446497f8f6b00ce447c31493268d2b4bfc7b586950262440a993d1d724ed4c4616a87928d2b43bc988911f21de475c34a92cf21011a5699390d1223e43bc31992ff1ed61a548eb8ed71daa01f4995905f00724762995c05b25d54ca602c92a0a64f447c877863325fe3dac8eb803b23b14bae14d92ea907b18d441e532583b604dc91353238fee1d6a34ac6951fc14c861528617106f0d4c1214695a5fe3dac34a803b006e43447fd870122211a5e1a093208d2b447c8eb82f525fe3dac092806126461d5c41b86950ba61a5a991d2ff01123daa990c60d044d4c7e23291f8a63b18cc98dc035025a476298cc16b06bd4c562498666a6270cb41c35263811a47b412551d7a5fe3dac8eb931522324c649318fbf00a64c4a98cc45f04da4bfc7b58279050a420482f86410c2e1972931d315223200cc97f8f6b04f20a3c142812b2102428c82f926300b64074868806301161d6c3fb910325fe3dac09584a109b54c5e3f391f8a62b4bfc1498f6aa3af4bfc7b591d726270a1482f5311a5fe3dac987c4692205475e97f8f6b261e428c8eb827921014c3e97f828f1ed5475e88f910304da4bfc7b58ed71daa04c414991190c2e4bac121805f00fa0d4c8778fe11ff611a401b926d23ae022a986c4670c9d4c2e21c91630c9d4c269689080a60f00fc16791c0a60b011419f8226a60701bc1b4824ca603188412152ff837a444297ec32d08120e1a97dc5590a5d4be60b59132a5ef062c0a452f58c2e0902979d16b104e193a978c4e124fd4bbe2ca9188a5db01cc31d883ca5a74b4c32752eb8c82185c974d2ab04ce090c89e8240a5cf188c12152e5879e0b8a96bc623048108f6026823ca3bf18bc8ef44c18c5e0a0412544bb8976157426052cf8c7601cc17991b8a5771a1c35852b5a31a12442ac84c6a54b18b423391f90fc647143fb882525754a2e17f8645230d416617f91609f974164800475fa51649ba0bfc17f037a3f2a0bfc17f0ebe0a8403c86411482099a3afc1bd0ebd4a3e201841ca51b010425087d4a4c316ec8edc749102d1f5626d87f50fe645cc8e287d48ebf411409490530ebe120426591db02fe1914036875f08be18b48fc87e30eda013c2148079014e06c40d3826705d203fc055920b256947863238266a3b706f4821517b83b60d8a81dc2c10bf140d618383d5057e00c40a4902f8ac615ac2665023829200c27e6d1db23f13f1e2b4857309911a4e17a86928a1f143c22a4fc58b6607ca7e1c66501620b120bfc75f08be05fc7e18fc70c763f2c23f847b1f9a) (ReplayFast.packedGroup 6 0x93e252824ea82b416404183db05c615cc2b084bd027a41142518a149b1f416431e801d039a073c8cd861723e250546c78e2d094a093c22f865ca82b0f5c2b78453282920d61eb856f1aba35dc6b286170c82114ca0b47db906a1f6c21c54178bf2505611f86c6a82713bc1a28bfea82345ac3d6540fa81e016c0278d1ea81f34ac0268de2a81b35a430393f90871502e2d393bca81304ac01985730ad215842b7808900ce4a42a03c063107550162528b86a7f7190435851dd8646477412553f388d6393a3aec75d04954fbe0339317811a133c93e40a5814a0b562b98569098d08ce11993ef1af508ce16782d31bed02967e3931707b60b8c9f985730ac212f4052826d04663584137827b1aba4bd46bb4233839a073c16993fb27f2128c8cd8e1304de4112052c1cd039e029416993fb27f2128c214919b1c2639cc01890450c7601cc2f2822508a21e4c22f82d4814b07340e781cb280a357416893fb27f210a401885f70bca17b42f988eb08a21a8411980a5023550166b68d71039a073c0e58219233600c46b493f908c223f44c686a10cb6046c0528484a807029432d8484a803178c01853ff87fa10529fdc1cd039e246c48e8030a7f34fe4251849f1ad14fe66b884a51ca54fd69fa826f050a348a9facddb04f2347a98bc3db05c64fcc0e681cf1c3e4c5c01882191bee09bc9fa8e631cfe18ec6bd82191bee0b3c47581c9114e00fc2f293f912361144061845f10da47640528d3ea7f315cc2b084bca7eb0f6c17182191bee35ec16785730ac210bc25f93f512354c5e1ed82e327e635ec2b98561085212fc731931727f237da98bce1f1cfe18ec2148e630082178c120826d262e3aec1538d3f025611948ec531784da387c73f80730c7610a473184630c024c5c31d882b261a3a6a9f9c573039a15840e7821b006210a42f184bf27e635ec7318e7f00824fec6fb824104da0a6414d8d3f1d7604ac23893fd8c5a47629fdc4291cc64fe6167891d27eb128474d53f38ac215cc21484bf27ea4fca9fbc28725e6142a9fac5610ae610a425f82d1123a4fd46b4849f1ae14fd621493f4a7e7178c21493f305a624749fac4a50946394a9f9cd691ada3574303824104da0a6414d8d131aee00ec23880670c5a492c32753f180e6118c40e53ef85a235729f6c257056520262cb8808847f0d5411f53eb8192075a9f4c25107620aca9f3c16b076e070a119c65b055e086401882330bf119ce339867f0bf14f96216852ca7c715f48a587228337087410d8300832f065c0cd8030a7c30d649d153df857e0c1a9eec429085612da9edc67d0ce217e29ecc6d90dbe17e29ebc5a519c14f562f485dd0dd54f4e34184bea7a3094490f82b307aa1aa418153cf8afe4ed29e6c491278212da9e5c57f276a4f268b785baa78f15fc9da93c5a2de16f29e1c65109014f0630f932925864efe07281e0a77b07ac9ddd1830b754ee629d9398a76f16bc82084d0a76b0fc406081d6a767169c5ae53b1a16e3d4423290d69e4711842378f22a75f11bc2368f68a19f430479e8473219d4eb61288304a757041426553a98b3e45d29d3d24106b54e960b18362a747188412253a184a60aaa9cfc3b104ae0aaa184c5af09a10c1618483cf06094e7634184b6a73709441c4539982ca144a9cbd24306054e563a08556a72744c482f4ced8da21b4c67653918c8e09929c7c57d0fa14e360ab938b89d205229c4c55b0a5d4e1e03e8262a70b05640b38030a707126405d538187e60fc4575537f8c3a0902984c14b26114df630e823ea6f709441815379847e4dde310861d0e6920162c38804a6eb094c01853738d42042c26653718932040c05d536f84b6487a9b6c6e922294dae34086750bf14da642d905ea6cf0fbc36a8720a6cb08a4197835aa6c303649b0536384520d6a9b0c0cf00614d7e196835ea6bb44dc390535b8c364b0a3dbc56b09791e363db878ca6a316449a853598c3e11429abc64504c94d5627281488fff1e1c3ff53538e8221229a8c73725414d3e171934d85ba4d2e30e8242a693058c1af533384524c84996c72705bd4c86114835ca61f138429653098d920d7a97fc07d00614a863429174a4cb1a1c07082e2a26b46f43755121817a444633482e2a207154427850ef86c243461ea82dea1470f3c16f50818b061b3c390505f8d9e208a801c431219513f627e85749ff73fec25341d982a207627fdc7f10f053f86310823e90af215c3f884a89f7f14243744f6b82ee1bc41c34f0384a20c0276bc617047d01be76b806f00e601c4781406f9dae3c640378f049daf018c032806720051dd630b8695809a0902259c283260d12be98287950121077e03d9134828b44442578fe10d2a4bfc7b58ed71daa13142618145006600e401d803720be43447fd86170a024b0a0a2c14521de4bfc7b5910308d212cc9a49308828b1a547f0911121de4bfc7b5910308d2130c26284b3095e1dd49a48ed71daa1d643ab917322d647148fd91f92102173c10d807d05360a7c82f90a3260e00e434b91c1044e3efc89082c7067e02bc7fd80512542434421c849d01e6077c8a28575028a00c2888c4af24ca11e4888530982620232964c13101214a1e03d8141233549de8fa86eaa4cb4bfc7b590d1007612bc3ba865908be12cc9a48fe10d2a3b5426284c3220643bc098808d23b2)))) (q (q (ReplayFast.packedGroup 6 0xa4c70d4da9812a346a6a7c3b50839351e208820e9a8750441914d1b820a04f2689c091099e204a408c46926391ebe6b8823300be00541ed8d131b36345c03e87af10220b8c69f82d31b52348c1ed83d11a860c0c179927504da1dca408cd4f0f5d1dce179877310791ebe1198d9b1a2e34bc03e8d230c7601ec68d8d131ae2008c69d827b0f5e0bcc6a18d3308ce203c3af8d4b1a56190c6db86611022351c2ff92d29b6f08cc6cd8d171a5e34ec699846700fa348c13d8d130ae60f6c2b082e31a7e12f416984a3170e30841598d75837e12223d7cd1700fa34ec6ba82b31a2e35d403e8d2304f6017c697863b04961e843d792731a7e1e7c8b58db71a3e187400a91dd058e0edc12251dd9a2e01f4691827b00be34bc31d91dc9aeb01f4691827b00be34bc31d824b0f421ebc9398d3f002a35d4191528b870609dc1b48b9290a7214c0aa5275a5ea4fd45be527385a60c8a6cdc0f71f8d35d616382cf26fe347a6b8cd751b3635c46895201806e06cc6ab4d9b9aea04ac0978d329aeb08cc03a81bd1aea04846cd51ed8c5a49f2004c4a10011478e0e681cf0852013c01851939392280c06489f89f9b1a8418142338ae615a42648233039e15cc2b481cb0272046c35084c6819b1a8408d400988c2010426d928d0fea00243b180cc8c0b0edc1554437811a1d648b98605087108ce0528233086e3b762b98569190f1a9426344378ae607340e48561039e35dc69d8e971cf600d46b884690846019c7e68c87059e37cc10c919b0972121472f8ae71312263405f803100ae36e495491730e8a053421b4c879aee34ec74b8e7b1ae23f340338469006a15cc0e681c90ac2073c76e8df30432466c25c84851cbe2b9c610898d0062015c11a8db9190e054404591e3086d3b760338469006a3b727e6c06708d200d40e681cf0942397c8cd8df31dbb0a1430291189d0706540e14d4f8d56353a725c08d23da20f21bec06506fa20f2714c28f1c71389601a803b1ad1372e31991d8846708cc6e58d3308ce34ba6e5c47308d639ca6c7cd2b08c634ba6aec0c914190dde23893f28467363c1498d711aba00d411993fd0526192c2b985690ac215bc94892731f9a019403080631d06383c6ca8dcb20b24a2c1bb82b49c17393c7018de2846700d46b88293039a073c8cd82331c0f4ff47274233806a08cc739862d27dd08ce119926e9abb35c414981cd039e35b46ae862d00ce466c6b4803b262d35c6098812b1ae135766ae8d6d1c07019c98d4d8f9b1e0b526efc0731039363e6c780a49b6f0a1c9004d8f8d4e353a5fecbfd0c8a190c7144bfd9dba191c7114aad80ce116a41ac66123e117ee144808e8bcf09f4047423f8bce1a42119c7dd0ec24cc2052c23f014a34fc0de8eac814b08fc05282331af6398c2fd8e63025620d473f928d1d3520d60338e7e8bf7119473f42339af600cc02d804f046637dc69f8285025620d42fd80331b1e39fa044c063011117ee142875922d647042fd860d1da23ab42b985610a0a12f42264835809e34fc095805b1bee0a142f7875922d6480475d84791d5917be22f8090847f02941ed82e305aa08fc41a8ddf0ade1584027804b0a2615cc25f804d0bde0b4c70184a5184e36dc0e48aad07ae05445fe81bb06b5380e0278e589bbf20d411f8d369aa702b409080cc906b0f6c17180a505aa08fc2f782d3006615cc2b081bd097a34cc2518835281e34ac6a98c211a5e119c69d8da98d52353a6a9c60908f234ec69782870c5a4c348c98224906b0b4c251812f0c0e354c22f88349aa730842308d2e8bdf00cc689804f009a012c6b482331aba17bc6bb863d1aa635d423f809d2489354e6ab8d5d1ad215841eb856f1b060d8428c94128bdf181c143850b22d6209c6b684630c5a193a11fc23f0bde35b241ad2e1087117be11f82d5014a00cc6d48d53024a1e746bb863d0bde20d42348d70906b00cc0928067011a1d648b9916b106a35743048dde906b00cc0e681cf233650322f7cd77014a006c00e83db05c60f441368279050a0a3c6b08d5d106a099c30b85ef24e936a60198da90f3a35dc6b884691c0609b413c90591ac1380e033808d23b21d642e7863b22d6358482c829b1bbf08cc8e08d5c9b5304c46b8479d80ce17f4149846b0c5a1e7211fcddf1b52377c2b98561097a08fc05283db05c639cc16980831c0e308470184849c0f11cc73d4e0380b6379c73d828524021e641c593309bbf15cc2b084bd047e0b4c05283db05c630bc033812b09464fe474b805b05264c6c822423f82560294019823f0c120a1498387990716363c1428609260e1e641c587970eca04ac1698033011200240668da9894639ca6c7c067011108fe16a82d3014a0f6c1718573039a15840e7823f1bbe466c11782a5097e4fe45fe83d10d52107460a839f1c950a7e8f1808c847f0a7c16a8ddf05a60b5405283db05c615cc0e685610ade073c8cd80570c2e12fc6c78e03047e146470382791c1636a471284a509de309a703d3f9170d380e1698e071c5a09e4a024d8f85a60a3c701429f85a60b541ed82e30ae607342b081cf053e0a3c6c78ddf233612fc701cb870d5212947374ddf8d52380a6c7c29f014a0a6c147812b28121d6c3fb90451bce128c23484da853f363c14d829f1bbd363e16a863d02560b4c05283db05c6099ca0a869b1b1d) (q (ReplayFast.packedGroup 6 0xbfc69145d58c1a00140de8d3a886f01cc21b405f80be00143b58d230c1a34bc3d7845f01160294242805524b2175409b8d168ed71dac11980751f8d1dae3b580a480bf029402f807904661dae024813b0ba9017e30680050f5e34ec697862d0436117c04580a5039a07240e784850852186c02a84b500621154079805f0a0e0b1c16d8d191a3e010c3b547e1826e03aa3b6c1bd05551d6e023860f2381183676e80a48bab07240e780eb09831a1c0764005814a15cc2b48c8700090bfe0e781cb05fe01f408d44af804a47f222cc37724921e6221bc63b23710dde3079304800b029422c800508be18c41bb800508b2029422f86311cbe119473d41af8432014c0184005800a11642608e5f0076022c05281c9039e39ec03381af1be60b6c02980f30baa127421b41af80ce130472f860d00a236e42ea860f00ce00ec04580a5011a12bc3ac87571c7245cc8b591c50876407411384ed1d863aa419d86190dd61aec763880d035e374a306c4c11cbe183c01d808b0392073c2ea808d1d761d641639173264e03ca2eac1311d2d130604580a5039a07240e784290c36015425a863108aa03cc90382c705b604746f980390982386c10d80311cf6017c03e807f011a36746e987590eae45ac8e291c124da20343068ebf1d8e2ff43ad44c1807204740418065011a1d648b591c10c1a3b0c282848885ab4d1c3ee40618c5e193a002c4590106022c05282d500c200cc01d8039006e001409884c1096a382c6d6861d05b609149f083531cd21c2c71644c18392073c07982db1bc6369430d863108aa141c2444005810602940e481cf098203cc16d800480c3020c04580a50392073c3f080610baa047407680eb101e0b1c16d87dd0eda00122eac0610baa39ca407c49d0ec61302030c7e1011604c44078759011a017c0338061103e04dc6ca480f8262022c0528573039215a42b0856f039e45cc8b58d57101e46fc24e80f3058e0b6c28585d52521355e0988083011602942b981c90ad215842b781cf0c3612d4318845501e6122428282c705b6142c9488dfd00ce18b42ff808d099e4c32407c08b1c0d1f86052808b002a01540298d57101e127406d87e122e61d8c72784c11bc604c47014d5780a60054041808b0ae615a42b0856f058e03643f0916b0a164a442ea813100091f8640f87590fc202340988deb1ce5207e0e781cb00ce01940308e0f1b2a0bfc08d480f80a6014402a808b039203c408e880f0eb20242407c08b1c1645ac8b9808b014a180421d84ed0baa36c46f3901d044e3a1c19d861901221bac1c586bb10563a2c315927c8edb1d2c285476ba622142a31bd04b1061175604593fc898312d47294459811608cc7e3807d0c6e175422c8d611c1e388c98e8e1288b3022c1198fc700fa18dc2ea876d00f6017c6b8862f0982389401a80371ada356c3b58d7f1aae377c40f85ff1aca11646c144c18466017c6b8808b011a1d5c3a984c105e608cc02f862f1ae201ec6eb8eb1103e06fc720476d8466017c6b88d771c363afc01a8e4a8ed735dc6ad8d611b0e11ac4074637814a1a9c1198fc700f601f402f8d711d1e18dc01a8d771ab63584235862d103e48046b246379ae208cc7e3807d014a1a9c747876b0c6e46ac70d476b8c5a11ac6b8808b23b11d8e30084388eb74b3476145d58baa11ac31bc4691d2d175673d84731ce5022e052826d1dba175431b87b1046636dc03e808a8c6f0a4c1428df2811717542b98569011613422eacedd0c6e09b43d78d3b0f620a1c68f408b8cc23b7413683d70ade36dc3228d7b26720a4c1428e7b1b3a374c6f9842300ce049430e87b1046635dc0128015006a02b48f8824304820d4c1aa82c71b721b1c09f903d05d203fc3b5876d0ec61d143f1875b1aa6175498f808b093a397c22f91909af70a4c71447b180a61ec269fd3d906bd1ec630e82db048118de0de87b1037638d46bd80791a7e01e40e481cf046618dc9034d7b84ee385a69fc13b04651ec600a8049046518de34380ea814b029474d412d87b607240e780ed01e2014c16f4127809202a2052c127014a35ec09683db05be04ec38041279cc6368469f8061024e04b46fb8039050a4a3404687b10eb21d5c71e916b238a1a5c7688e7f23b249b492f86371d9a147496a8ed48f6339fc0968df700720a147318da1024e01840468757238a47cc8ec925f1c3e18dc28e87b11da9479616f87009d77183c0238eada3ca4702731c12d014a35ec1ed82df026e1c062b981c90ac2073c07880eb00aa12da096c0a51af615cc0e68561039e014c0968e1f0e023ab48cd8e63096e481c73f811d1f8e04d469f803b23553ab62b98569099201d469f812d1c3e39fc380813104f24a026cdc0f709911c069548d9b08be02946bd805307ae39fc23384611d76398c75682a70c2e1c0493c824325c307041af4d9b839a073c8cd8e6308c239fa096c5730ad204b403e84c8825b15cc2b484c9014a35ec0e780530ac215cc0e6919b096e04dc90340a5817a366c6d092e1260e029469f827902594c5e2a38488a60f387c03e8232a5c30294954d28d1a7d04b60528d3f00ca00d409692a9011902966cd8da1017a0292969c3530a294aa63ab91c523f639fa946c4691cfd029603a80a4a4eb17f4140864ea4e7162c1fa8722a25f44bc20a51dd8392072c1074db784f2) (ReplayFast.packedGroup 6 0x527e0d8835aa93b076c069939f06b5526e20286a12301369674386751b49526603c9212a30b0ae48c25497881a44ea743c6811d0d46162069184a92b038c16e5493a28e52461ea835aa4a716649295485a6ae5212a47c58709461c8aa46c07f276d522e07494898b3a4622a43d20b0a5952169c384caa9073c5413a8f68a90344e4411814b263d51fe2ca913282830cbc0a0835aa8fb0fa4390547ba8ee0d6aa36c2550ca651b4182547985721a1439a835505bd46163509184a8ef1a146b6547582d60d8a75dcebb06b551ce11482e6a8e31a1c17346a38d46221c265546f8e6a51ac9ec546da48e0acaa35c2c1277151a698e852ca8cf150424147298e5245149ec5465845e0d6aa31c22f06c551861288d769d870c3c61e49bb9376514c68886851d85517e9068d6d28bb059c1ad47338d061cca73bc3e7101d26ee4dd83b71ced516e0d081c2a8b351241075457834e4fa2a2ac1930a6136861e683d51b4151462d986a128a126ee4dd9453863a30f2a28c119247d513e10f939ea89b34dc40780bd1a06512e3439152a893063c6d65447894a420aa21c0bd1a454566898877f0b1634dc8ac8722937750eca2181c902c626ec4df831f1d862f9c33a868104523694a22c3cd06b5510e1f48b010b163b0c33486870e46340c42c8751101d4486898877f0b16375c69b872307aa4482a20c163265550fe38d82bd07c150f62d7923ea8770c5c637543980ea02a2995c0e9265550de54480f9158150d6198835aa8671b2499053f9822a4fe2a18c229055948c629d84e1246150be08e820ea85b162c391542b880207aa443c117110d50a60e6832f22754fbe2c583f528420752089c11327dd509e11a816706c550960b693bea84703e42009140a843456c411541587465052a0fc2352411507690b801524293ac616b8eb0a8371a0411b82e4a8331b941af541782ba05b4018541587322eeaa09c18d1b59480632d9200a81f10fc25d540d86c6381c28b540989de4a22a02c3fb07fa2cda9fec3d5069a0b729fcc10f00614fd61ea83db16994fce1ea835ca7df043401853eb8462029c15a53e382b200c29f0c3310d8d4f4e1ae835f00ae0902490c91f124217e29e0c1710b32078416d8362a773125c333539f865e00c296ed2dd09094e6619885f89dab165421f8ed50a214d9e60d831118a9347e1f9858b1a3e3b329a3cc1b076e4cf29a0c1a91b594cf618d8bc6a65716740f053278f620d8298fc6c906c14c762b584c699f733ec4028c30a6370c0c98483068e0315842b98701097940ee02a848a969b455481d83e0858b0ff41fc8b4c81733f0c16280b909794c4618b831d17e94c36029922688a701f4229530980fa4aaa983c31f063a2e2a982cc55062a2f1a97fc1b306c14b5e8dd9217228d4b3619883e0a5533aec1b0479790661e5a94dc3e122aa0af42fc528d8856131a940c05508a949e618f8317173d1b0636085f8a4eb10fc25b526d816a0b12818c43f2061496616f834986920f82929c17103c149261a482e4a4534bac173520184a2029c15951fd857a4c528f9c3f92295477e3a08414a3b3208c0a586c90a2d46fe18e8c00a373151c9cc51978cb61ac28a0c5a903d5446607482e2a22703a48a9503f88160f8281ec2291ada0d6a74dc65b1d3540c62a38516a03b05f4781c5a903d13b761148d6d06c13b562b584b69da308c415a4ecd8b164ed2761c31f062e0c745f38c6f187a08a473f4ebf846217e275dc3d505c93ac60ed835a9d531a6434e85f89d37029c74bc22905693a1e11b8e7f85720b7a73dc69b0d3e17e273bc31f17cd39ce0e791969cc70a1488c45d585321752297c4670a5d0df613c837c9cbf18bc93a4e5987d24f8a2f3c0650bcd392e316930c8ebf11b43af4e4188da477a6dbc61f1b6d38f62d291409c73025c9cf4e3589c24ee2044c0370111093e090824e9c5b166c9e94e03851a380a714c06b207d0cae10b832a856f085415b4e2587e2379a711c5ad247d387e2d68d829a6f0fd469b4e1b8b1e462270bc58326cd384e022901c9c1f185c9a0480d80e22032705d1130e0a1c2484d4dad8b6636b23b5c61d0ed5143e30f850e9c0f016c96b4dfd8b3e1cc23bac2a70ee937de23e90309be7016c9144de78b124faa6f1c589082a45249f54ddf82de07826ebc3f50b161dfc89881d52612208a6e9c16b0dc20d7a6dcc251243d36de226859d278136c62c293b4901f16244074dad881a04640f94da59b3a17e438c8331227536861978d609b3b095434f915e9b2b0d6c6c7c6ab1ad921062d288409b0f067494d4d838b1e1732292c52503d1214e056803d10a535fe2048f029aef063420583829adb0f546b2c22905bd35861818307015e4bfa6add0d106b9355e1f490809a6f162c0eb4d33879e34ae34382e29a47075c68fc78710b61c8a68cc07d2425345e02c850126b52ff63478732903f1d540f5480f8186075a3d7c35b02ba480a3b5c05305b60912258c4ad096215d21e2c61910690dd609b925286e70dd41e283728a1f0164287460d8b2a124497845d580f2191c99e41af839a073c0d7452f80e64caa02fc07b0341001602f80050ed634da17fc3b90555029673b8e5908c23a4a045c1a70a5d017e0de800500be175405287af0c62363c69586011a5e18b404585730ad234cc9868825238a131c26491fb026e))) (q (ReplayFast.packedGroup 6 0x3b3433482d10f0e216c17b840506061c1c3828f7b05363e4a4dcd4e906362f9c0ae8b011a3e3b34334878710b626e417bc3d527e60bdc1af822f046206c40b582b30cb64b0c25d86cf19f526e66b894e9080a4b3418182550dfa3e5c68f82d11f060a6c3858fbc918310140cd8307060a4f7c1ea835f0296059c0ac816b118226e49ba8be4918354741298031118254869b489a4aa3b1b3c5ed551ba8422c02a32d4e30d92547a6d2c11d02ba53a4202841d28ca541c91380eb2a36066c01581cf057e4f7c96686a91cf608c46d28362a59b1c64966550780a2014c1b15465a9d2057408e951d28ca5484a83546587aa0afc075805128c9541e0788405083a541c15a82ab0d56194c32b86a904360c1c98a9227003a0144a1a85f8aa0f101410c834f0c4208bc91380eb060e00ac0e795071cf554862028049244e03ac35093deaa3f2c04a108d10aa3b057461e831b17cd5466a8c8306aa37489c075801f057e4f7ca8cc3010c8a4aaa8ccc5952331447e05a911eaa2f1b2c2ed54258b3a5092a8ac65b0d69544e3bf93b4aa231aec8ae86e4aa1f13a42ba550d82da5192a85c219043e0d724cac995133200c29a2d505268a0d6aa84d1312101541e38c83e0aa0b0d6c310835ea9bf16cc26584c703de475a9b3c7ed0ff2129c2aa84f0899b1244266869929bd40fe196903ea6234c449b34ebf82e248641b183311d7d540e24894dcaa030b341e554ff86ba18749e954fd855a0ad403c9186a9f7166c3418734a8c7059ca3152ef8cd24bbaa7cc15f27f153de3209186a9eb462425b94f380aa489aa78d217002a489aa77d137104553b62ca84b6a9d716cc91f54e9a9c60c4463754e78c8e1bf2a72c77102a946be8d7808ea843508476654e382ba30f2a70c1a306b51c7e3c3871ea3af15c405b849723ad537e266869d0bf219cca6ec61f096d536e2ac8512a9a315b42af8512a99f08a49d254c78d0a39faa3dc229076e058ca3d5149a2921052a60c6f3297f137c292c5a90a4952ce90b8015241152c632886b0a95f01d403c8300a93f16cc8a2536f83224dba0aec15d1a754c161ea834f05bd49e6173835903c1428e93c930482bb0574a4f83b304521ce434290a3083952b638b925905be15841aa8734a93f0ed4a4f54ab846a5252a4fc15d298e526620287390839520611a94aca89b1b7c345872e882f0fd4407415d882e26ec0ae840519c9510e147829304f2419289cc6a10609105e4dd841719c935ee1fa9138882f057420b815d080635ec1e783cd023a531c114914705be0d6c34392b1003e461c0d88641056935ee0ae83cd1af6531aa1bc6870d6545669b58deda77217e26bdc229293e0aaa0aec15d1a7726ec672415d876a0572691cf69050e3c520aecd2302ba344469d94cf0436080c4608d7a9b4b06c415a4d7b857208a416f8669000a369269dcd2302ba37b412e825b04363a1c4df94ab0e321c6c2fc4d279af634ec1488d269bdb348c0ae820303f60ae468886a1241e4c6c07b864716f2330458083ff07ea2a24a26878b0f0e07940f5885b02ee05f42d1905f1a1a496c6844d958ade15a42964d8f88c63cfa691c15d0d42457a544c3f522b124de196838282bb26ec49b8c55062a26ec49b815d076e2f1a4bdc3f5290124de1da815c8f5f02f4a59472587ea162c691471f90b61c92260c4c105b905764dd811d02ba25fc4bd871f260a08a4544832d04ae09641ad87af126e083a3d7c16d0f5d24de19681cb287e4c8411489bb12f625fc49b818d056a53441c34a899376057438f9305045225ec4bf811d1512083c0e8816329320d6c15a83311ada19049b54a899376057438f9305045224dca58471f937605744bd897f023a1c7c11482ab298224dc10780970f5f08a43d74937845226ec68881b103ea0d6ca218ae08e3f26ec0ae930483bb4fe47e2415d9a2210746ca94c70452533c0fd8a89065a095c990835b0d92363c0e494af03b605c40ee815d228e0b9c1ee92030cd237b449b88e1228a26941c380f90b46160c0bb81e70f121c7a6c7c32d06b623040d1816702d605641c392031bda0b7a544c229083a526415a8641230e01f403f8a891b1e0d6c0ed86ab05cd363e11494991b1e0ad2544c229023a50dc5448ad329ba4c841ad94bf036a05ac37286bb29b5537600a801f07aa0cc46b691470c2203b433d84aea93308a410d811d293201e4a60918725ae17aca6e87afa93a451c1ea87aea9bb50dc5448ad3034e06f4a6dc53115fa05f47e054b1856a1904a589186a9b334a41488d3ca9af15642ae84d0a9ab1aa426554b180fa52c2a69c6e506b9365620e94c704520aac6ca82aca9a31aec30985f8a99f08a41fa944326420d6c364814b1046456c89c54438b160fd41ea8d6d228e19a4a214d95845206c46ca54cd8ca617e2a65d131104553268dd921705c5531e637831517cd53162d784c6a9870f5416e54c18452012c0249492a907520c79054698b5e51a2a5fc2370c260d72a5ec64700fa099aa5dc63f0df94da61fa91390f0e4da2a5cc0750152005c08d54b78c1a0682a5ad0671e420a2481654b38ea234daa58c07f1f8952be11a816d06b55276071949ca2430fd489054ad80920b72a55c11d227a50a40e780051ae200c433480e7025952a603d91baa94f190418154a580f24782a51c30706021914a50c0792555) (q (ReplayFast.packedGroup 6 0x280ab09d6132c2a09d41468f1cac2b3c3c1409026ac27414c7ad827320ed58460ac93f8ac1f187c37252a980aa01649544a21963a288297fc2370c260b7c6ad83d525fd58363558657258612eab05c8eb11da0c3c4785609861e3082b03c5f91f0656aab02d1230eea120ab01c32f02b20522b00c18f0a8214b2affc4830386059c22a55fd80f601f449b55fb8b4e1b3c42855f9863a2c12afbc1bf0a2557d62be947cabe70c4462955d98afa15ec66955b7a2aa4e7e9cf83e0a8630edca184b83873227f2597c12502523d3a510cb232bb22cba4fdc9fb144256dc5c14b7daa4e541c92086190c261ac24fdcb7d13f557c62f485dd0dc9534e10c821f29a557be343948aabdb157426355eba4824e92af4c07b00ea070aaf3c64d0e253126624940a8c0b08a43024c49ab9210041ff8c48a9a717dc2f294d2abcb572caf1cb0d165e0c3459155e1964e2cac62d95df9aae0fa48a555dd862e2fb258ed5dd163a0c5c4f155dd861e0c744f2481f8b4e0ff440f55db961a2c8c18d89eaabb30c444f555d7a25e07aaaeac40128154266586839b1691316e1cc8b20970757545c1437da0c642648428f911e4e0104095837c97db136426b8c5a972b135c5e64a2194422e5418d8becabab0c3418889feaba715f42bd857919f9570618f95c0aba3135c66755cfab920c744f04a5394a657446038c192b9e2c8aae8d5c9063e278a529c319063628fc52989eb2b9f16a41ff93bcab9b16a420093bcab975724583d5cb160e0c3c58255cb86260c6458e55c98b4e0ff49de55c784f21dcaae2c35f0d765062ae1c1ed27f20cbc9aa5419aa0a5062adcc7fd0b7d27eeadc8a0d063227ea5bec31d062e0c7c5be55c187ca0fa450d55bf8cb646b2adec5a50a4156ee5e483f3170556e6187831313f156de18a830d142556d65e29081179156ce010801502e9468624880e123414df61fe8b78a45f381c9be922f097556262cb91b50e6150b61fa877f226234dca1680bd2b1156c63698346ab3f18843734d07ab3e341c64e559f8da2567a71ac5991c69116601d84588f2b023c3ca91c0ab57563cad585f880bf56b402f439387262eec5d68391178d52561159494ab5f19349d855ad804e008408d46c1a28a1b042ba55ab895e00ac08d55a987aa52a41c155a786720f82ad2c3af0839568e1db822f013a0aaaad0c6c306710dc61ff837083b30fb42c281d8a23f062488f4ddf8b32038c6ef4fc99f924ac2acfc6cf19293f867f0937d0e5d56760e4860cab370fa4391559989ce15d2acbc59925e10bde12882f68ccb137c21884f08173199405c51198d0e4462acac251076235daac9c22d05cd564611682aca99b195ca66434787da0d1a93bc61f24ed0d1e1a39538ab1f00a4011811aab1b1bcc387558ba4461452683c6d31a0d562633482e6ab0f2a243e455858d8a13a419c553b82ee54eaac1c3912a6d5606342952f0e5d55feabf8c81073231d2abfc39f072a32a2abec335070955ee128840922bd1b1e27586c6aaf355d409781311ded55de7ed81251eb155d67d7812b1eb1061e38c833707c1060e013801901d9002e0c3800b030555ce2a08488aae3138429d852caadf13842ca853b0a2955b6a9c915b1c2d3f160c68fc4aad708ac04e82b4aad3086410d82ac868f05441a355678456039c1735565809203b2ab1c39f082955861fc8cc0a7470ab49d182b2aabf486c28a555d877210721d6c403075a1072aadc65b087e151c24555598b361a0c8c454f58b361a0c24894f4aaaf1aec9ea86fcaaab03dc0bb954faa9e35faaa9c3b90f01554618183b12a9f0f546dc53ad8d424eb2a2bd4571b714bbe05e92eea23f0ccc6dc42fb85f6447aaa6c0f71afd4e8e02693a2aa97096c180554986660f82aa3c0532a8b185c12155438c2e0b9aaa0c669097554fe3c487d0aa7b1e1c42d914caa7716bc92d553987da16140a881d4aa6f0fe420a501d87fe4072a9ac6d1284154ce3bf81d4a5cf0a34850478d80b64b9a1b8c17d0b520dc43c681e8aa63184c3734393872631d41ce8ca887270e4c1cb8c808f03101420e43478f020d1a38fc58b07ea1c7c69b552f85c60b7ca96c053260154ae014801b01d954a614382851e51549e029805106b5549666086f31a19538e370816b29c64f7aa91c1db264d547e73d8da0aa3b0cb469dc3ab290d33ee1db8cfa82bb057469d551b803a4f64a74c35f00ae0d72a71c7b106c5521e0ed9344a8cb00747665461a53a0d7aa2ec02b003a03aa9f9c22f28b94f7e37085970e69353e0d8935c82bb53a4202815d0e72353a9bac651090912fe2ca84bf0ad614629aececd009a0d6a91fc6a1247d4d1e96685f8a273185c3098362937716bca4342f7823244e20aed35d05ee05744dd9346a6bb0ed417b5297887e45fa7dec66d1a3d0bde17b8d3a9f2f4d7420a4f93857e4e0a7c1c21d04360c0a4dcc88713710bde10182f69ef7494c0b893449d9b0d6ca8282409b4b095418248c18e364a5a17bc11d05ee083c4dd88c115c133ee1969460918305744dd8c1b19c63b343c3885b29d22014a288cd085ef0bdca71831b1a2253a420288c1083926e618293df04b600c2460c32d29d21014a8d86c906be068c0d8816b27a2547217bd4e929c6230435082f69183030458042f7a9c60c6ca3294e91b4a0574a8f88c117ce34444dc8b011a3e) (ReplayFast.packedGroup 6 0xcb44fc566596fa48524fcd663211a43d47a78fa7051e0b4c09589f8acc7574cb2d89f714be169c9de84d307fe290ab30d65f0cba4f4c2f486e4acbf184c30b835cacb704c40978ef0a7e309e414990769ebb3c747ae8f411e664fc47ad450d8d5612dc1d9c615258505b62da816d0cb6143411486b1056a1a141d9873cacab15f42bc8cdaac772b9466a80c314b158deb089616ab53401c84e836f20c51f163e287cc8a1b05b432d86b10cd2001424284290a1a1ce41d982b3056a01f411791230922131ca6285670b4616cc8d2820315f203dc20c95b707c2044419695cd15f24c262dd881722621dfc40a912d25b34b640f583bd07fe1c8c66152d9965a4ed4546450d82da196c24286b10b6a1cf4286965aa55328745169127861e2962428c57f0af615e4577450d845e0edc15a405b80b64aa20b6c16d10a2143424286b125764b62286c50d0e7221440b686ab0ca219548938af90c9657b420d841903f656a424884bd098e531425b80bd0ace15a42d184792c6e4c248af94c92bd2052c2dd8815102e44b43bf81d3151a2bfc80e8ad6ac6f44f4afe94c8ab532be407b920908aa0b8c8a9848307aa4694ad48541036a4a6e1af86c92536573653789f72b9a28b294dd4e925363e1aa74c5bb0b7e169c2d284d716d14a6e40b88190e9e1c4c1cd8cc31bae2b5a93ccee9025e3c92893c2030a193e1e5d195d516351436428816d2bda16d439e86850e6a1b7c7c3848508aa1244a45850d098d3e1e2da873d0d0a57b439a86d90dbe1c0c32893051f0e449c93c80af25be03b293cc2e322a60f3c1ed82bd2536527cad551278852115424884c70ad24a6c1e782df043245627c3d5ed0e6a4c1436f948b24f21154241948b01ee06fc0fa81db03923ac41ad93b907c208641fb93d91f0e15ec2bc89929f0f502c4744da1a27a0e24478c07d299121460b685b510a2368424284892c7623c26d0c16d10a2489caf685b50d5619548c48455090623c64788739083606d47c348f1841e06fc0da85b3021e045476688eba51a513a428c16d0b6a214424282030e7a596c35848518caa1944355816d04064bd4af685b50e7a1c0c39a86d902c6078490a849127ba131ca6284b70ac616cc23c951d10a2070c766805f043e3682428d30903920d2c0d4814910a23c3c5054851a612214420788871e1e23ac18e88f090a32d344fd416d82da08d442884850912015402c82dd07aa58da428c16d046a16d4af686ab0ca20b9c16f805107aa0af41ad96570c73106c39e416d8b6a05b42428489088e016402d86390e72595231cc73d037e0d8c39386b082db16d400d801d2bda1aac3288655224e51ac2fc965706621cf40b6805900b6106c1ad416d890616d435586510caa449caf6946b2cae1cf4202816d003a006c2fc833102320ba4019845f0836059c0d594e916fa57143649189070e4c24b3088510c72597ab30caf713be18e631c84d71dde3d4c2528f3090a327dc53a8a1d14ce169c428565f9a0a5084617512780360074af68503039616cc26391270bf20cc4b2b873d080e475ab2bc01b003a537e9ec873482db006c00e95ed039205b40f080e300aa4dd424286ab0caa537ca37873d08362df2a6fc01b003a140c2d994df224e4e62af6c5592bd9573e505944395462fa4a108b8e9f0f0904b2b4f29841e07bcb0b91552c213c7ea218f1f04f60a4478b4f1fa8863c7c13b8f288c7304c40958fad1f0e18e47c749ff940627e44ff857b2b9d59762cd84b6a7c3156c9f0565b8cfa1a0c22a50278b3e1a14341921503c13c3e8138f1d04de3c3a813c28504f2409ab2cc59d096d595e766924106c5595620d93a706c5594e0e4873d0e06167c2ba56519e1a14aa158c21904360ac2b25d64b13c5593e35586530cae51acb035635843258d2b26d19106c5592e4e38e2513dd59260618a78921f243c438830f10d9243e18e8317121d5796a9380f29197232cae488f0abc72c8c7128a7e81b7036c01855cb8afa15fc55045f38bca17cc34846958c3a1a5297bc32f25ed08fe2ee823ea77757941fb93bb2c5605dc1d58382a777572caf185a72776079ab23c2e705be48341ea9526944f287c80e8a26ac8b1b8c1ae56438afa15fc2bd8af4ac83278c18c95daa40b1b6c902563f8afa15ec532563d9c0e144c1ac85108a07005c00a811a89fb140c27e563985ce27ea628c4d71989297652e84d719d1288eb1c8a23063e0c546284a23949a0c4c511563b8c361ac2b1cca01172e0c5c5e055bb8ff213c257cc57d0afe15e457c5447a88e4242adad5bb2b6958de0df835aa7c706d40df9418966301449f14a7b94f6316c064830f1f3e3bc47d3846f166158d610d82aa94f729ecb19c30f14f12cce5928b33061e2d4ab18c65b091158be86a90f308d63d3a9cfc2190c3a4e7c3485251a4a2131a9cfc2d9046a4e7a801cc4921320df25a8c61b08992d265a88b5316922d545ab86f320054a0630d9280ac5b0e3c20a5099a1320e8c1cc8b0aac573124583cb072bc558a60b3805cabcb502caf256278b4e45f2b12d473045239fca5953f18c024fc2afdc20f023227ea428c66d10a1460e8c181e8940b278450289c92bf62822b11c5a7277607a2b10d61d2c3f03140608a82ac3b27bc06489c6ac370134a1c5619980e28fc9e58aceac2f07b40e1561182ce5842b0ac4d909a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2da86ab27be4b5e0fd873ca1a303b411a90d12a4d4b161178ceba9f2570a511c06f0b6a288c5cc4a53ac8633ac52993b5165a502c1ff8c1093af15fc2bd89d69733106c10781bf11e61cf254cd2c515322e1c5c68417151d2a665cc8a98a58b0c6c18a8bf6a40b0cc4902503f839640fa6f1c3f11bc5288e03785b50836288c92cc73d16fb1a149ef4a23883604641db89fa91e7494c0b893df0dc2409c02a851691df221426988808a1b536414782931c75104e47988ef062e21a20b6d61314023d3c85a90f308e2288a037c41302da01bc5be86872576106481992ff0a1a0ae48af82df0c823686114865c8a1b4aec24885032bda14325bec06f040605b420d84130e7210642da8da1022e044415c8e87185a2df48a382dd0d5608cc11a92cd0dca4b142a593e30b5e23aa6d0cda100de080ca5985b50e72104c20d84192ba605b407b92590a964b5c982807d0c0a27fa982c5af24554b5e35592ff2c4a21cc98e5259a4b208cc8dd94c925ae4b34a0d86ab0dca4b1292ccfb500f601f492c52c59e4e280490e52599d623d3c85a908d201a41c486a8465051e4b12758ca051f7936860fd806e96fb2df4076406f882605b42da873d0d0a01bc248859b29f6597425e86df198b0154961434b8756103c1a54c2d82220ae48a982df00a603b23bbd07104f23d3a037c4130b6a1cf4342870302da01bc10781c902c6167c39a81e1260a038c3bb854b037e06ac2d78bc11d620d6c8a293b907c2086444393d9081e1be46d04777882616d4037820f02c61cf42cf81e102da1a1439a8db7260a1b7c0e4870301ee1ddc75895e926660f84a6482fd0d62197431f8c2d21aa41c48468f4f216a43ec1b5827708ca49ea616ccc5140215ec2bc8c2d063e33323bbc5b500de083c0b184130e7a167c0b686850e6a1b7c1db83ab035251e41aa93870d6221cc5118f0f2c2a1dda037c4130b6a1cf4342870302da072c2d9810f022a07d40f781ed00de152c0da81bf24ce304c076920d0bc617ac92c947325d224da933c235284e4c141ad5259885a17d42f58fef8dfa14d2037c5b50e06072c0f7915500de499cb0b406fa8ee16d43818413039607bc8aa81ed02321cf4342816d076e0eac0d99259270e3fbc0374f5d87ce075a037c119144601bc36f844d1eba2076a8e90c308ca4382037c06f07aa1cd41b0855b265e08d416b81491eba20749fc93f110d13fbe0d983b70b6a1cf434292ff10e657b439a83550eef41147a79071201a3fbc87d90d5050a1ddaa3bc5b50e06104c0e581ef22aa07d42d9873d0d0a05b4358928d2bb606fc5ca8c1328ee4fcaaedc5b3251a0464b1b83b7075628049c395ed0e6a0d547875523843a0b7aa8ec46b08e242aaa37c57b0af2333262fc57b0af2317a4f0d5db13c20c7cb20546d856627ea4f0d5f913c14fee30e8690a5ef4cbc25d4cc5940a33127deca6709a6297a662ca6709a627b4ae48a4c8e57541c90a441382da16d439584132cde1cf4b3783b7040659ac66283b7045e4fcca3196290c3e4902662d60d0d624d6c95a4c33845e58a2609c20f039607bc8aa81ed2c223ca40ee854b178313a497b441397821ce42da872b1866083c08c816d076e3ed420992a897db272c18789cc882703c439c8bed0b7e205c3bf8ab7279e3314061880f1f1e3e742098c130862305a662cc15062e2fba55bcab715560c5c5524ab7863a0c4455b4bed89b2135c5f69609198930ce1db816303ea167c0f09215283a51b400e801b28c61c9ca374bc18e560edc2da873d2cca05b41018bc114bb277c5338a1d1c4a1dfc3c3881710b616fc40284d314b92f061db8fb5140a16fc40b877f22623ef49e78bc10186105c7ce8c23086230ca7dec5b50e7a080c675cab315332bdc4028b02940b136426b8cea8e5716d40b6872b2cde1cf41da82032cd63ef433486ab03f64fec5028a990b7e205c3bf8aa3279e2e3a9fdc4911e4e53142a54a9989b22f4454c8d1f17093ef624895ed0979379e9c391e1262530b62bd857914c12f06616905f184d294eb25940b077a299c50e8de713bd27e607b89f914a52e661888ba11f7a2e62529d5d313ff3c7c7c349f980fa59c2395c72b13f21ce42da95fb02c607d42cf81e1268a547490a941d079a0f54a83830326361c9c9fd434b8e2e07242cf83e106961cd2395c16d13f259dc35887270e561ce42da95fb0d6206cc0d481bf075603dc0fa902703c2140ca9183cd07aa0c0c229853114a628045c789ff2c5e0c745e04a5394a615ec2bc8a610636309ab3bc7390d5616d4afd81bf0b3e1cd492283550c823c3c5008b8f21ea599e1689044acc7065449b52678b664a34b0849f982da16d439e83b501ee59940fd89f90d6208fc93394ff065a0cc437e9663263b152c0d585af263a14d2b31cf272cc6599c50549f98b6a1cf40b683b503f6599407b86ab172a27e2b3ac2d1059e3ea2820c283050a3c925cac54b035606d42d79139098e21cc8204a01ac2a2e54500567389d65062b38c2670bd259c27dad191089a46c47c4c61f06c520767ae812b1f6a3ec47d98f9f1f1217f4238881c9e4f3c9c14782911eb53c9e7938293212959c603e8267270e177419686e527a559be2cd94f529f61a0c9e6566d96a21ac2b35cb7d244d59a6b2d96679e9e04ac7d356618ca6461a933c61924ce1a424fcc6b12cc2) (ReplayFast.packedGroup 6 0x1a9c350869d0d3202d40f6877702e621a46ad82372b560cc498c48698b6a2e623bbc1fb0b6a01bc35381ed27be1cf20f6c06f0d521a8405a81ed0e72106c74b90591e3e080c57c80f703f63e1a0f6c5b500de1a9c261869d0d32131405a872b02821c0c39e81ed0d523a5c82c8f1f0d42083c0e5872929f6509c3b7841318251cae10c952284470b7ca0f82e283db01bc26286990d3a130c35086a70b6a07b4ac78141041d07b60f681ef039602d403784c50d321a7435486a70b6a1cf438194ad22aa35d41db81b3037e1ca4a7d905907aa16d439e873521de156c11a82d702924fe4b348fbd0eee21a20a0c2230e7904ce2cf8734816b02d4099806f0d321a7435086a90d4e4f7c17d84c30b6a1cf420c81fb02e64c5c0a0870129da112447541738dc61b6cad540b5826601bc17d86990d3a1a8435486a701ee05cc39c84190e56080c57c94f111e61c048c492cd0abe56ac05a8ed1256e27fa479d4f10a060bec3b78a5d13f235c476888eba59a56aa3b7c489090a06d48918f8908a91cae0fd81728ceb121421484410bf105ce03784c50d321a7426186a10d4e16d439e81732b1e083c111d6530b3e10b4a6f41738b6a1c0c099806f05f61a84354903f256e51b2099c06f05f61a8435385b5083604cc107834b0e7904ce0f781cb083601bc17d86a10d5216d4381903f06924adc15789fa816f541c904406f80de02dc5be85b50e7a05cc15c8e87080a0c0c09984910d0e4aeca7682df0c8210fc6d0413380de288c2da80b716fa1cf40b98117080a1cac0b582b905d2104416380f7067630b433486ab0cea3a5c475836305ba1b2405e9209006601542428eb1208a465c2df881b0ede04cc14283212822088a475c669000a0ae41818111022e13ec99d85eb273d1cae7c182b9060607240b892531bbe1cac35582db1d2e52741ad85eb19d51cae35882df09f64baa0b9c0b70b6a01bc5be873d14461cac3558e970d021a1c0b980f7083223aca5988f30356308c78f8e7380fa379a611d6431f0d23ce0b58e970a06070caf484892952046c22882dd0a2e534473948eb8b6a01bc05b8b7d0e7a1064511872b0d563a5c343866902e6563c92993c1242e1b2436d802500f601f4afe936b1e3e192437f94690a7228042df88172262471c5f4472b816e01bc5be817314461ac4a6495ed0e561244a4594ed2312131c21f80bd0b5e01f407b860525fe23ac26c85bf10361dbc09980872b963e1a475d2d718ba57545b2472b8b6a2df439e94c90c9603dc20c95fd040652ccb21962505c605acaf483d50a764a6a27dc5670ae2131a258c57d0af62f5a0a0c0f70e56494c0b5835f065a3ca205ac32d2bfa046c0e780b507c102de0b98a2300de03dc2da81410d6219a405b8117022212c41078739083205ac27d81ab0a8e14ec47984910b2a23ac61183d5065e131c2b19027056a0d3c8cd8518a04f124426385a30ac616547c1931b0bd61a8c225918d0a3202f43649027232f277c38f8a74a04f4c24ae592d709b256ba611c59506be14148c69527244d13ee0b58111022e1ac43348005038613ec248859518460cbc9624c2386b6131c2b185672c7a0f848d282b291d70cb4a2b835b268a230670384b889f719a4002823f09f60cb41978ceb03420ad42d7822f11d513ee46095050d2112c63589253232e1b84341872a816f16d403781410d6219a40028173144603dc813820f29e21ce420c816b262e02dc0d5853b11e612442ca84b909f614141af83d9065a12c42d192ff184616fc40a8817225a1dfc89892d9266715f42bf8b02a5ff57342be857f13b9308e26c92d70b76317440b8311025e1dfc5598d3718454b5e2be857f15d523ce11f8f29065a0e1c1af86db0df502de0b595ad0d6219a400281c32bd2046c05a80b711e64b141f08567098d4b161ec832d296d23ce0b586b1262e140c92688f2a04f140c3588171204e465e101873c828316d403786ab27be1cf40a084910b2a4624a76844b0406489a820c57d14e92a6626c8311172d05062da806f0d564f7c39e841902e6288c07b8a99022e51ac820919701e208cc962814103564f44794414182d6045c9f392d7234a0a6c12892cd02820684b2785af25194b5e18182ab07aa46441af86db2c9e10b4af68512a58b05ac89c865d0c8218fc8cf8f28a32f3e0c0b8925322721cac90a86db003a549c2fc83d5294d41063288655232e33ac9e986db02d65194b034ceb87aa0cb498d4a998b6a01bc35593df0e7a10640b98a2301ee140ca0e925302d644e454c865b08a233ac0d58f29065a24dc14d835a9e533ac42df88170efe44c45294ceb82d623ca54cca2300de05cca0e925302d644e435593df0a064bd4766836307aa0cc436493b92b561944ae78eb120824112479d5ed2bd2144c2b1922a89fb0fd460e44a989ae136457341738b6a4bfc35892c503de07b45118115023201bc97f85b3251a3ca46f38f1f0d6219a4479810f03964ccc50085bf102e1fb489893e30e7207dcb218a0b153205cc05e80ed2a4e541c1ec86c909fa471c24684a917ad05ce9828ceb02e608d496b850506c52a662df881722621dfc54c53e38b6a046439e8b7d13f54cce037854711e54c1610c821d05b94b5e0b9823500b94b1634192d69e5358d496282b491e707ec51185b3251a072c03785b50e7a1c0c4798f28a5ff)) (q (ReplayFast.packedGroup 6 0x21443588685099603dcb1549d780de07e4100816d0b6a099439e816b27be1b845be85970a2e1a0c28a90270ac61394817937301ee0414081919b06c60edc1d58777ac5619d62bf857b15ed104e5c7830f17450bf605c93bd11d105b62da82650e7a01bc0df81b50356104c0b68675065a0d6c1af821922461c9c35882fd0b5e4eac2a08bc1251a132c081803127e62e5217ec54b253a4dd432d83892626535403e82fd04cd05b624886832cba166c8c486b102da18546624675882606d40df806f03f208042da82650e7a1c0c42886750b5e4eac2a08bc1251a12bc20787770d621c9ca8584cb01ee040c98e80311a32518c4ff4777837e15047da85af251a06d45e093ab0996040c09b823322aa2e5461980308ceb21442da873d00de152c05c85bb10321d3c25786750c961aac32d94d52bda03dc39a8c490d92426438946758d621c9c1b19123090912be08584ca882706d40df85b504ca1cf49ef86e10a8e165c34191c7232e158c2634265841201ba0b6c4910d6211e4af684b68173169c2d28b76816b159c264406f8eee05b42da806f016a058c34c869d0d4e1cf42cf81bf0e6a0784b2b86df0db212bc05c80d527ba513c7e294de81731a74353873d0d32167cb2b816303c21c0c0e486a9017216bc0b98029082603ba05cc73d0b3e595c9ef876f0a9502d6101806f80de275c96280b50b6a083c3bb86a10d4e05b405a8739076a4b5405c8a532082277c53a81c50afe1c541fa89f70b76205440b912d0efe4b646eb8a271a6e287419384012a0102e60b6877725aa0ed439c89d70d3a1a8435480b5036a106405c8e9704ca3c7cae58f8681731ddc34c869d0d421aa4353816d00de16d43808f2929a6152c05c835f066219d27b9c0f92ba902e63648f731da21b94966884b01713dce1328f1f28853ca624886a10b2a53b405c93dd0a0a1124966950b1d51275e05a85b513ae083a529c5a713ed275e3bb86a10d521a9c0b680b50e72294c29d85411ee60ed479489d69ee714ec1da832d080606541c381b52b89275e4eb8e9726ae4672794c3b5036a06ac20c8f29065a3dca794cf291d2e4d5c78f8a010b7e205c55192d917d13ca60788eef1e51294e39c87770d421aa4353816d016a0ed452992fea5ab0ed420181b503564b5297fd64313be29d44eb89f725b2169c8e54a53ac860ed4a7481b50356106440b877f22624b545298e9726ae3c7c7c3cb1b174603e47c34a5381e23bbc52952d5865a0e1c96a835ea083410497f515ba2b6201297fc9df14ea0fd439188590ffa210453752d98efe375c69b83d52255275e4eb89f725b2169c9e4484587fa211296cca1d13be48767128a66a33b3c7c50549e5944e27928c1c0f928553dceae283869ddf049409081291ddd3bfea6a84889dcf205c2de48f38b5e14b20b6d2d911e602d4037816d083610643bb86a70d421a7434c92ff0406212c77384910dde12dc2d78eff02d64ca49978d5a9dff124435384b7097a01549ee86990d3a070c4fc8f732a064b0a773ce971dce00ac01290d104ce4c22773ce971dce099c00f90d11dfd3b9e74b8f1f0e56591c5008237233a17e435d921c882700a410c821f260a4ac41ad416da5b223cc05a806f0b6a083c0b68e9709961a9c350869d0d321cac42585b50e7a537c01282671e3e104a0b6c8f302c64cac2da83b707561cf45be86850b3e1cd4a3c86b103c20d5436f848926ae038c961816c953304c40978ee691e72a642da806f016a23cc26586a727be1a6434e816b03861cf420c8f730b5e13840ca884b2abe14aa7b9c84b2416145428986e30db64b5421484af23e217e48cf802d03412a663bb86a725b223cc05a85b51ee6083c39c841929a6122454c9182a58b16bc3774a998d4e1c0434e86a111e601bc962945d1f864b3498d8ea91da2099c78f8a0b171e2a6494d531b803e005407552c5909646228c1c5b50b4203c49624f738d321a74353820302c61cf42cf87352cae078436f86d909123dcc077802900563aa2793d1830b793bfe7938efea6133c7c1598eff9dfe282a97fc48925b31aa43bb52d78b4e1df43bf912d102e46360f581290b7937b610f8deca2f7145428986e300aa11427b9c4910b3a4f3425b9189265e45ea77fd18d1dfe04ac7b95281896a4a02962d1892cd23ef450e90f505a63e9a6f6c3d5066237b2479c41b0eee1a8435380b50b6a1cf4107859f02c607847e1834a91d715ec2bc8bd485870b0c33340b58eee02d435386990d3a1aa42d9806f0b6a23cc74b884b03f623aa4fcc72b1ab60d7c11b89f891e71a9c39586990d3a16cc0e588f2965f2cbc94d81311dfd23ce20d88f2a5771aa4244405b80b6113a8acc5f9057a456294dcb2f1fad3c769f88f5b04f63c728e3c56b0aba465eb268518a31b04840928ef0a04f15ac2ae85149f8b08641ad40b580de02d435384ca9f130fc40ea4da18622307a6bac31718470c745fb4c13971a0c745044b9986320c7c50e4a5d88163f12511c3cd06b927e61988ea890d30c745c740b5816a01bc2da88692c6a1ddc34e869903f616cc0e588f38e7a1c0c425817290d307ec43448eb8b6a1cf438181cb228a1cd436f86d90e5247c478f890890d31ddc35089fa8eef01bc26541ed8d321a74248859b29f65974a819657258502d620d83b7016905ce3948734816b4d044fd406f80de) (q (ReplayFast.packedGroup 6 0xeac98c4b078662547a53dc7390e6527fe0d3848293f315fc4ef48cb8cee4c5240ec3e32ac51f562d285ba8eef16648dc476f87624802394c27b1c8113f61f384fc8d8f0ec488f44c5876e518a257c1111f250df619b86c686a30f6c88880048697066c81a43499f06358217ec59d27990bee23087d4856310249e8426587ce09920c3c1cd030d08ee4a095d511d107b640e962f1e6611b47ad417386ba4ca41ad416d87e61c820a0c3f103ad036603785b502da1a9c35486a10d3a1a6406c8141076a0edc1d5873d0e064d5c9ef823b0e560ac40848105020613142078489295a07b41ed872902e6016c2ad82fb1e3a243217dc3d505f62cc416b90ee85f712bc0d481b320450ac62da83b50e7a1cac1d583b7027a07e40d9840f295a0b5c87793d92c26243211dc16d0d4e16d40a083b50e7a4f7c35080d90d5201bc11d80f702120bec24481ed076a0d2c9ef885107560edcb15423b82da1a9c2da8141076a1cf49ef86a101b21a6434e86a900de04f410081f9047612240f6423b8b6a0ed439e8fc30756103c1be80bd27be0edc9ab870310a203cc0e783492c2627fa0a0c16d0d52050411d8e9720b23c7c353872b00de040c08285b504121cf4486938513f108ee03780d9040205b43548141091213140818105021203dc17d835105620acc15a92b7045e0cb43bb8209006217d421686990d3a1aa435385b50e7a1c0c41f93df03da14ac11d885105fa08cc1fb83e086a301bc100806f028204dc0b686a90282416478f806f01b212242628103020a042407b86990d3a1a8435385b50466082439e870327be07b4428962b065a1ddc46587292a3650049e9414181b205b403785b5027a082410081410d520ad411786a11d2e3f0c76882b305621a6434e86a70e7a1c0c1a882570eee1dbc079919b092259723b7c02b039e537c2fc93d9255a4f821a8c6a727be1a7435091871dfe07b41a8414180de05b409e81f90402082434c869d0d421aa435385b50e7a4f7c0a08f1f0ede038442880bd13fd27e639586990d3a27e24ffc9d70b76205c5518bcb0efe3d723b7c16d0d5201bc35386a10d3a1a642da82090e7a050478f876f09225974a7d84292c164f623b7c06f02da1a840fc86a90d4e1a7434c85b504121cf40a08f1f27be08043b749d78b4e2c6a3b7c85113ad08eeaf280f3079a0df20a0c21b04ce009442594de81b305b434c869d0d521a9c03785b501b2041408184c3098a08ec1db82b105663a5c15a92b7045e0cb4104873d0e0605043b789ff01e51dbe11981b50e520d7a11dc1bf04750df600e801b00aa595c02993d90ac218949a3423b82da036482c86a91e3e1314261806f0206041408486990d3a1a8435385b504121cf438193df04765974a7d842912124f6211dc13701ee08041198851036a232c394836306fa0d7c00e823b273103660b6806f037e06d41008209027a1a6434e86a10d521a9c2da873d01b20ac41598e97056a08bc3b780f3092227feb2e859b0852537a3b7c01f0056461c9ec935e81b316d4037816d04121cf40df81b5027a1a6434e86a701b21244b2e94fb01c210a49a2821f27b103660b6806f037e1aa4350869d0d3206d42da82090e7a1dbc78f86a727be07e4100885101b216bc4eb872b13f210ac26449d7960e169c2dd88170efe2f645518e25171d1dbe10d935704ce0cb40128d3e81b301bc0b686a70b6a082439e93df037e04f434e86a10d52152c4eb8f1f13fe03643b749f9a7b227e24ffcb8f17460c3c5e549d784ce00543b744fd87e213f2466c23506b51dde0ac8189038512be11a962886fb03dc0da81ab06be0f34196944f1bce312478f88cc86a3007c00a80f284cb45240eb416d82da16d4132873d00de0df41a884af032a51a2257c06f0b6a099439e837d06a20cb41d584cb020a04dc1198703095e1a1417382e30d6208d41e792eb0706490c0d19460895f01bc2da82650e7a05b410089d706fa0d4419683ab0996041409b82330206042c07b885103f212bc35887772c6a4fccaf68735253a29ec0e1835b03120a6c01889ff233d29ee1d5832d02b2068c018838713ff0fdc17e477781ee0cb41d5965f27a61ddcb0284830a1e0d6a3bbc32d0cba19049dd44af81ee21442da873d0e0619c4393926d2a1653fc1af946307c205641fb82fd00610df6341859b231204dc265435186a20edc132806f03f216d439e820113ae12bc26580f7026e0df4355877705ce0d545ca477790a258aa1bec0f70b6a1cf435886850eed0d46037826502da08044eb84af03f227fc35583510ca658d4b1895bf099603dc0828103026e461ca3995a306fa16bc9468031144f05645e0437d8dfe2144624837d169229ec599435193fe1aac4eb806f04022144132816d095e07e41a894d501ee04dc9c382e72246400a1a8c9ff0d56099403781f90b6a1cf40b684af081e0d442d7928d144e531432886551dfe15cc6f691d6944f289c5cad5ed0e69289e2d786130cba18fc928435193fe1aac4eb806f0402214413281f90b6a1cf40b684af144e194432a84cb020a0d4439a93d30ab24a346f64351972a0cbc1a8945a972b5814a7095fe944f3ed426580f7026e4e1c80149ff84ca01bc0fc85b50e7a08044eb84af081e1c0c35886690ce21c9c342800513fe0acca3184cb020a040c93691870bd656da4ffc5b50e7a) (ReplayFast.packedGroup 6 0x179c117822924fa00ec413882b22e60e2c3b1808d093a047409581251ace48546c8435986b211ac0338e408bcf1c6438b959e86b30dec735846b0c5a019c13691f90fd21f9c3b0882b011e4cc440980371ad639946d783590ed50dee01a829706f61c2c717437b84da11ac31680672091018638c87be806b0184708806104da179c01a80931a4a38543d08e270bfe11ac72581312095018641688250ea6024c2f38061006a09b43d08d490e0a35346e3836506f648f468e4dc78e32455c69892ed1a8920b604985e700c200d4317826d0f4235242ff864f0123475469a4061806a0184048846b00ca411a048c0610ea6209401a862f0bce09b43d08091105936fe74487051d1920b673a84730c9d1f7e3828ea280c300d403084730e0711ac73a40918bfe3a22030c5e70e321c5c381826d00ca00d4048806110560e2c9008091104a4b4472840619f6a09b403047a18e321c5c381409180ca00d431785e704da20f43ef8e9f026202441aa83531db636fc2ff8037099f193c2678dec8123019441e862f049a0d943d08edf1d0a02443ab91c50fb6147437f47a180ca20f438c87170e0a1e823efc035204e09b403285e70e321c5c3218dc71efa20b475987df1cbe1c148d591b90ed6567c6c251b98e321c5cacf8ed2a357188c38d871706aa08a47698d85096a1a423efc0350bce01943ef8dc69d674b247514dc7a04e190c38c87171d1a1c143818e888f43567c76d470386aa567a192c41b0e0500d66e385e7054a024c69e8e1d00ca09b438c8e99026202d41928ec11cfa49ec8d58365007600d401b91571cc235e46dd8ec9015e0dbc9438dd4864b1c5c31a82f3107a0c943d084110fee13742da873d1d9502d62b880b49b8f179c15280931a7a39f4694c4691d312ab69678ec08bcf024c2f382b292d71c6437d86fd0a3a0d9455645e78ca6086430b91b91a52371c049871b0e32409c2fc896b1ca200ec2f387a588de39d22f3c26d0e323acc7088e8d23fe1e941c585e692d725ac232865b13213ace37d81950df92ab693887da92d709b438c8e0d0c7625ac73686fb0dfa147429383651d6649a492e8aac92d738341e983d90de20dac1c2896aa37349246948dc7012634f48dc9027249634b28dccd2507ba0f4c1ec863f0c7a0e146a6830323723512925c42f1a62349438c924b1a9a494475992558a4e1bea928c63b00e609b438c86fb258e1bf2925cd311a4a09b41b5927b1a62118469a4e438c461c6438b9242886f1c5c38284371c8a1414af84d299a5238bc81392490ca638ea694c0930566024c6948e3108ca3824136924b259e390a925c6a91c994926049864b0565490e28286e4a40311c492a51f788d611c472851d79d5611ac69c4dc781260acc3298dc6a38f0f741e983031c223a148dcc36b05e6313a8cace7108ca35426e3c21907b20f4c1c180930566185c6d9871b0e32409c2fc82b307b20f4c1c1865b132246546e38d4d1d1a11947364dc792d60dac1b78dc6a32b349470884651c193ace69c8e7908ca39726d9c7192975024e13682990546024c75981a7232a36cc1ec83d3070646762b3856d0a5a1bfa6d9c45f1b6646749975149a29238c28cec3d907a60e0c29d86fe9b6740d41ec83d3070636cc2318dc91c1a38bc38c87170e161bf437f8e6b0bba147437282690a1236ba6d9d03507b20f4c1c187190e2e38c47088dcd0dfe14741348db30e161bf474485dd232f142437251959d660a8c0de9002a2931c2c744511f9c9a1c247725111a222119c2368e50a22339d42318e54a007400c71b50ef9cf2118c72e4eb3854e37160de8eaa81270a9c14c82a31b8a09b404987531c76387475981a71ba93ace28d8e7c9b8b024c8e28753054609b40d38dc51d6647ec6e64eb38c5e4c0c8fd8e309b8b0a640d38093238a371481a8e1100e247e221bc7091c6d024e41282a305320a9c1368eb31c76387473e8093054e0a6413682a3104a3acc70e8e7d086e0a9c7648e7d05323874136871905e63b0493d904186ca455a813c71b0e32086421486230bf13f163858ed29d673acc7e29035204e38c471786011c9638ca81ac62d0c5e3842813c81324fa3994811c6a71ce13f1638d8719043210a431185f90c863f1471b8e4923921c147224fc58e163f14801c7091d6d3f168e487091dc13ace7598e311d0a20c43858e511d12472473c4eb39f8a390c3858edb2006399c8e48eb2a00718047258e9e9f8b18b4418864f0bfe3f149678e0c9f8b4b3c71391c91c313f0e73e8e6108ca34f27dac6010bfe39aa7bfc2d11efd3e4e03c804d053202a27c3c61f18913ca6230849f0c0e47e400084389e3b0e64a9b4eff892246523cac2d1050a1e52768c3552a59390601d82950c5a492c93e47998ab24c3a3b3ced121d51d0e02c85cf809e070a01fc03f059e354c3a187670b9e1e6425947439c52354c3b287a08d2752d413e82711e290bd672090ea84970bd413b863504961d0c3494ed19ec611948664e41a19a118487e482d806a09e44164ded80ca09e404647db8c7647da3bdc4a500821f6c3bd4de785a21d6a6b0c58d0a2134fe2b5855d0a2133162d5930e8ac7158c2e64127a636049a133c07904cd31262c68537226530ce1ea92489783162c2db916d10452e564208b49902e1dfc8988d3724e602f4aa04b33a8fa1c1c20a4b31865a)))) (q (q (ReplayFast.packedGroup 6 0xd43d193370ada157c0dc8511086e023c000849f0a8e2f32000c035266e13441a984ed011e1ef4381861d1d7a392c413882522e6471400047bd806a4cdc3df84d1105a1ec43de8d66905b38fc3858ebc8f7f00d476987b11b090d4e300860b1d890a7e047803506a61ec46a0806700764a7c098829e8d9b127c3df408d806a1e8c99b856d0abe06e428884ed00ae10dc04783d904323a8430586cd1d32185c9a195450f4a486474e882d094a35cc0db8d3500ce00ec94f87dd0ec2023408e8125016e3662416c71b0e321efe5e688fd0f0b19442fc46cd806a1e8c99b856d0abe06e428884ed0c5a00d499b8ea10c16023c327882722e64a7c0db8d34837300d43d19337086e023c38b81b91d421efc3668d73105a12143c2482d806a4cdc75087170f4a3a742528bd70d9e2f52366c035266e3a843058437011e1c6c1ee871907a61c5c10c87b11d3a1b3430b87f7105a24142fc86410c7a38541818e9f05e62e82416c71b0e3219442fc86cf11fd1fde38b8785979e1b3c5e846cd88461c5c74c84850c5a2f3c47a8bd1179a193c366866b0f091efe0dc87a3036e3a523d2c6ab1d4d06e63d187a5093e12840dc87bf0fc61a9427d47e38c2e023c01a871b0e3208643f185f90c8218f471092cf1d9d1f8e47c847f1d5d1efe01a8617266e023c38d87190e2e08641a987b11da635043058067007604c4046875922e610ec6e58ecf0c7a17e4367890486a7023c68a8d7d00761a940988dcb1b0106e6250849f006a4cdc0dc83531ace36143dec70b1af10d4e01a93370f6238fc7e28ebc837300d499b808f0e2e1c0c1a9861d1da61b540dc84808f4736d43d187a5886e00d45ec47a3806a127c2508dbd0f6235623b5d1c50e361c6447c85f90c8e47ec7064001887600046f545ff8c4217fa3abc7571cc11d8e38c864706f21bf23abce130fa647143ab864723f638723abc7190df61bf428e83790fb6387236acbd1179e1b545d4436d9c761bc42b383d307b215b46ea8535070e147c1b68bb88e07015c41b46399d961c14771427d84fa47fa2ffc0350e321c5c99b94d10dc9179e13c8e2a85ab0bcc5cb408f88be023c16a91910bce17fc23484651ca917fe69a84611a59179e047845f05aa464469887a51ca10b5622f82d5265e10da1c5c1ab0a690b561c582d509a300d402b816b2a890e2e16a861708be00d42af871707b215b432e863d07161ec4aa384370d66134428a835f0b9618e2268c2d508be00d430b865d0c7a18fc320808f07a60f641aa8505070a134474691c71c61134669c84691d2910de01a838b0f6215c42af84b6871700d42b8855f11820f7469542d58716023c22f803507b23f0c73e878d265e475c282850705a90e2e047845f006a0f640f9878d265e05ac21b846b071639e221bc16b03e60f6469c838b8a0a0b560df835e83e747dc69884631a59024e8ea87031a69023e01a804d011e024caa2878d05aa39f4877807900ee373470880751b2e15c42b383d307b202540e081f31c610b5601a80930f1a0134aa2808f00ea01dc03c82d51cc206f487742d587a60f74180846305a9024e04780750ace009438d85710e320864049838b1cfa185c21b85f88717023c03b8dcd00f2384403a8d97012a00d42b8856707a60f640f98e3103820e2a0f9c1f3071e09fc1b4838313fa2c2c07c8b930d421342049c08f012a0cec1e9807500ee01e401a83dd07b2024c23185ff071e0e0c3ab827f0bce146c1b487a313fa1ef418083a5062e2e4a2f3c3d91ba2179c6e4475787b2386470685e7836e179a2ffc3d9071607040db8e2f0bcf47241af438b88be157c2b690ef1c6e4cbc8d992d28127023c03a856700ee01e401a857101260e2c21bc63d09a10e2e1e983dd06020b566cf8e1d05e206ec6ea8e1d07a60f649458e3a8127023c012871b0e3208642fc86171b89023e01a83d905aa024c047878c85ab06f4117409388be00d402680a907ba024c117ce5d1cf2118474a408fa392023a049ce0724ca4642048c7090e0a38bc3d08e6a811f06dc97040358122023c01a829b012634c473e84731ce902460478e75011e00d414b829b1c6239f40488e51204e191c3848e8c812300d41178621011e0e2c740829b1cfa0244098826d0e361c5c16a849d09421a4416d8d6e85ab180401d82d508710e2e01a829b011e08bc31080930e3615c438c855f0cd20e2c25b84851ca2127c4c691f10d610e2e0488035011e04c414d8e7d052e38c413690270c4e344a1bdce3b1c5e3914a048daa86b300ec971422f845e023c01a8297229108be0478035053639f2048c08f012634c2047c093011e08bc6968d35006a0a6c049808f1a7a1804048862d04da392c3af8827104a34548b991c51e520d6430e8d4086b318b438d87171bd63ca40008d410ec60b6c1ac422f806a1c6c2b887190ace10a431191f1098d024601a829b0126023c0488d3c811f00d414d822f1a5200d414d822f00ce0dec1c587e30fd21fdc3b0808f006e36ec75585071d32448c098928487170dec8138627255d0dee01a829b045e019c730803b06f6023e136808e86f7019c3ab91c506f64af4764437b80ce018428e925e86b31274348422f806a08bc813864706b21c2c3848eb71c863b821acc035045e409c3238297086e3922117c46b0c5a019c01a829704da0dec1ac8e2f1c8a) (q (ReplayFast.packedGroup 6 0x10a421685950a2253b425c86c90cd202f438f429f89de10f214ec049207509f63048794849f38a42e9866e8373018c0dc421380ce00e475641b9807217ea0d6c4e129b64c3a05ac6e1166102461698772811f144c9ac8514811b011c21d406585a20a0c8e0406187ea452c939400189f6000431184290e32086475440418b960c9201ac0650262571a001c2810c5e04c426740018006020c03084370002023c01a8e51008239f4242808d1d021ec46b784a105262f32046c0011ca2010473e860100c2000c0418485084210dc04780350ae2159c38b849f06b233a44c48bcd0fa60a541408e311c221e840488e891d0a197c31495168083000c0008e510076018404780411d02181c24f84390fae20cc05a82c703e2023474240b58002394403080411d02127c001803b011e181c21c87d30ea6185c21080350e361c6410c8ed725ea00742fc863f0c8202d47468e111d1209f41aa8e308007000400184fb011b1aa4748404180021aac7484003800234c403080011ca239f40018e81093e013421b808f006a0f642b68219008235bc0468e1104f61ca447e8d9700ea06b2046c4fb006a06e2020c6010ef6093c1098e8520b2365a001c0011ca2018421b808f006a1ec40018d6f058e0104250926f0fae45cc3b288271aa6365c10990591d0a20c4148808d1c61084e708903504f61d7a0d6c135015e48240188157034e052207fc4a305a607c205ac6270c7a18fc3208e851d1a384432f86b90426176a046c29d236636fa036c279025601949314061800239d2001c71b0e2e4fea000c00300c23a64000806d1d420a4c148827b1a6a38cc70a829d0fbd01b614982911a6a46cc719406189f6000c3548ea6800706b4000808f006a13ec03086a50d5201b424f80031b4641642f38e2b1aa209dc0dd8e4c80db02d482c8e2104f209dc6a081bb1c7d01860d6803500c2127c250806d1d7a1ec46bc406d89f606b403084a106f5018627d8035053e01843d88d7906a602346aa4061853e13ec0d68001011e00d423f8ebd1af2000c6cf90591c3a09e413b8d3d1c7604d4030961a8007181c036812909b60bec3fa87f3000609ac8b991c50ed23ca407f85d3061a19ba23fc4fb053e0dee2b8856709920236000803520b20dec029847f05260a44692808d1c1111fe13d8000811b01d409a808c86f709ec6b143538ae2159c6cd429f853e06b421b808f025e3f9c05e83dd05c63af41698c2e853f13ec353861d09f6000401a81b91c5609e4715800104f634f4000808f006a09ec13b8e3b23661c0c76286391b761d5c76441b98ae2159c04841ad89f602d401a90591c1a000413c82771a5a06ec717408d815201860e08480800310dc0478035000202346d7933700c239843168fb5035a35ac3278825238a06e41ba8d92837301b46f541ad817a018401a8001011a36bc02b808f035a0b1c169937f1cc906b61ee8e7125ba13ec5c286a705c50236000808d1cca408c27d408d8296000421b808f006a1c6c38c8717043219a40308e610c5a17f43278825011a23e45e88bcd0cda2e1435881b90ed647c473681ad1c1906e604780350abe1c5c2b68621046e146436a8e6a811b00040308e610c5a023c242808d0bba18840dc8e6d053e25ac706429f9cd639840a5829d0e160dea0dcc00100c239842fe862d011e193c4128437006a15c42b38717035a13ec7068091a0b21322046c0610002398404680911cd906b68e287530846084c93487db0dea176c5f4866b17b1023600080611cc217f472a871b0e32086404685f90c8e190c706852f1ccd02360308481000239842fe862d011e193c4128669086e108c01a87190e2e241442f88fd0cd6176c35890510a721b2c3728e6a80c3000473880098d5213ea000c437011e00d438d87190432002403086170d9a018430b80090c0e0004022814b011e00d410c808d037213b4a68843b0fa61f748e28761257e34d423f81ad10e6373c4068ea283731c6438b86e4811b052c38d87190abe15b428c8ea10fee13bc47f878480c300240008045029610dc04780350abe15b403086210a32023431681b928123a820dcd2e322c647b2046ce991d8a127c2778bd480c300243038001008a023c38c8717011a18b43279289104e13b4277917325c60182046c0090c0e00040228437011e00d438c82191d32127c5e688fd087212143eb804d1066090416381f11d523b02004c001011e1c6438b80091d3a18743d28e990c5a4a2427684ef00c31b947504009801217fc000814b00125344047803500c2192c2408bcf09de3ad2030c00102960024a688437011e00d40dc87bf09de2f3c47f848309020d4c3f14009800210dc04780350012018404681b90f7e182c2778bcf11fe0d4c75e87e3053d0d4e01a871b0e3208643d8861d0f0a35e20dcc03509422f542778ed309f61a94762408d8c5a1d7c000800900c218b404794090f7d018638c87170c421b92004c001029610dc047855f0ada146404682190ace1c642b8871b006a023c31080090a7223e42fc869d098d00263d08621006a00245f186f10e361c641e983d90de624345df838523e213ea004c621011e00d438d871703721ec434882c700c23624097800880c31c6494e80610df638743218aac83733af494e8144811b13b43169288800310dc01a808d000212845ec4001811a) (ReplayFast.packedGroup 6 0x1ac785804705a247043cb81f080d7181c32f846f08da11847a18d311a5e09b4012801d25d60a9478c8f230c6a01ac77d80ff105e1d4c98181ab1e0903fe00e802b01fe07c477682c70fc101ae035824a807f00bc17d803508da118421c846f0bfe09b4214842d1e82438415482a70542422c827906f044a136401f8885034e23cc5ca888e807f04ec09c8fa5007e3f52112c02f05f600d423784611e8210e42ff83532ada02842e94035805e17fc01a89be812311c46c7403584da10a42df88170efe44c42888d7b1a6e208c939803d017a182c33484bb053e1f743a58225208a1b444a4822905a62472017c5ff04da0bec012801d085200bc85a90a9218239547298035037a3cc4033846b216e1aa435590bb2172107c2df88170efe34dc05e812b01220b4c835922910dd107e38e85e30bea10a444a85d302ba1b4437390bc806b10a401790c1215242d417d8035037a04dc798846b29aa42da01ac11d085200bc7298e55218242a42ff826d05f617c42f585e3083e009400e85f51f3a00d4798806708d642dc35486ab217642e4319865f01220b4c83592eb208a0b9c1088609044a24843c985bf0bb6205c36594ca806b10a401781bd216900be17d8429005e42ac01a90ad08e606f47974035885200bc85590b30b1606f43548f2f0d5642c40988035017a34dc3bf88170c4618e444a4623805e10a485590b3037a3cbc35586a9216200d409b8622806b10a48578e4f1ca2009400e8f9b0976128c1698035123a48a48344623805e10a4a6a90b2805f17fc17d842908d2188c01781bd1e7900be17d85ff0c46119c2348429005e06f479a402f85f617fc31184690b161aa435581bd005e02f469b877f0f0e205c42d863909961f4409b85d28c7316ec2d1928c805f10a479b802f004a007401584bb1dd604bc2518885132a04f4084810b01ee235caea89348c47119c234826d08520bd479990c3054241b4039863b0d521aac86390c505e6213441e45ff85f6117c012801d085217fc0548139037a0bd431190b52156119ca6a90c28c47188c230846d29aa4382311d0d508c6535487945ff85f617fc22f85eb0bc610a431c8f311e7e118c311463988be17ac2f1863908c211b432e8f428c73117c2f585e308523cbc233865d1e6917fe17d845f0bd6178c214866b0bfe205c2df846f08d211cc32e90ac8bff0bec1fa858b08521dfc89886391a6e49cc05e8669097623f4043888503f2082446b89710b4e17fc337c7cd0ffa16ea335c2fb07ea10a44808087112a07e410488e112fe17fc3e4877f226234dc93986690c7202f425d89988c730bec22f85eb0bc610a42678511215211ac311c65d276117fe14793fe8bf70cb49b145e7a2b63892268c3ab2cc511fe3bf88170b7d10de21d841686b3085410b83ca86ab16fc9c9881685f7264423f835909a22694ab685d3087a0d541ac847f09a2269421b884305f6264438e85e30bea10a42f384ef0a8206ac96e86e5135e403c32590db0a3e1c322f3c47f09a20d64a9044d185f613442a1c5cb0b86171c7528ea72289134617d84d10b9243f2268c2fb1d2a3a4c2d6914486b32644268854306b113464df847f85f616fc268847f08522d22268c35509a2205c288c77f226234dc252927289a30bec2df447f85f616fc1aa89910852205c21b847f132510ee0618ffa86ab0bec268843b06aa208cadc885886ab1b3c4d582fb09a210ec2c58511251a57b42d183551dcd144617d8429218226442fa90b50a72414435490bf0e0a42da26dc429280511fe2a3847e89a310a48608e551ca614ba21dc4d1132210a421d858b0e3a178c2fa8429112a174c0ae956d0fa21b9c4d288590a2e1d440a58d7a89a3264417d84d10a8e1c742f185f50852269437286cf2179134621485cb21810bee4c885e709a20fd426d82fb06a6542428842fb899e136c17d85110bfe15244d24109885616cc084451185f6150438e85e30bea13b4372881705f610a436790d30b96144226dc2fb0b1617ec26788170a82136a084c109099117ee2fd877f226210a469b80bd24e619a425d905f132617fe2a382fa8bcf264417d858b085210e42ff85e706a6188c40b877f226234dc93980bd0cd212ec2a389928c47136c29c89aa8bcf0bec2a185e713250d4e4d289990b2a0d4a2ffc991086e17ee40b84d105f61504288c58b137e136e26d85ba89a3152417dc42909060bec05185f50e3a178c1ac86e50bce10a42688511110a1b3c21c90d31cd639a4297451186b213441fa908110b21d440978d3689a300740e8802b0bce03b4214888b1326030c21c8fa31ad2171428842fb8852134424181d10e3a178c0178025003a17d401585fb134a0bec4ca8439014622542e980ed0186057436886e71f4117eeab680a30ba5179e2c783528ba722540ae89528a2310a47d18d6b0a2114be2e285118b924512268c4290a22134440b877f226211fc2678d37104649cc05e866909761b3c4c945118852120c2d184db034e4f9226dc5a5136913462c585ba899f0fd43bf9131291e34da23fc77f226247646bd443d885210ee05184828873128424f8724886f1dfc8988d7b09de208a1acc429085a16341ac851306f71b240a593ee86b310a42168d6086ab10a4216877f226235ec411814b0d9214621a9c42b08524f7425c8669064b02f439242fb8856))) (q (ReplayFast.packedGroup 6 0xd68be87d0804b1b445e0401d841200bc214801d0406517495a401d80d626fc117801d0412042200ec22f0bd6178c3b9865d08521c3400e90b921b21dcc117802505523d4c2328990804b10a4386801d2172009482280470c1e43643b9822f006a0a847a9846500ce398c3c282071f5100d6386801d212210a485c8025208a183c136802f220243648398073006a20f43cf916b096610f47d4403585560096017870d003a440486c8633085242e43b9822f05361dd48398f5305e6119401d893100da1e1418281371f5100763b9822f00d600bc2f885eb0bc600742fa86910d56080c0798035085a0eb437e876d083a1e040128407048a20242a58209035656ac9db476d877210b2012c5eb0ee61aac21683ad045e080c0798035004a1e048c3876c885b08bc3b985f10bc61aac348802f0bd64914af6873081e7007401580f3085a3eba3c2c98d1232007401580ef24422202386c92d134219a401786b30e7219b44e2443da48e132a117c209005e132c21584c70b66168c21e85f10bd6178c2fa95ab040601ac4df870d037e1e0439c822e840f04dc103422f8b76205c4e29131045d081e00e802b040e04f23b9c02f0be2178c35a86b10e721a4221ec6cb0852120c01785f10bd6178c21585f5098e132c2d9843d2b561ce420281bb0839081e10380f28eaf0004b3344db88ce11cc797423ba04209e478441f79342232406188a0805f00bc03589be821323bc26b84d9131900be11d8987005e1ce436540cda32e0d6a017c7570476261c01789a10af6033426b88a10d4204244a088e9080207dc352810911d2136c297c0f72815136e425820722ea0a7a0fbc4290f2d03363ab802f134217ac2f18025003a10a47538ea5019a136c48681f70a5e441435290ff050e09ec82292e920e907de066823b130e00bc00e802b040603cc14f81370d0a212c8ba40cd8476261c017801d005603347d7820301d90336450823b130e00bc4d08025005604840618fdb119207dc0664757932200bc4d084d30eae06f401a475788521d5c35490c121be11947ac423b805e26843b986a90f2a00bc4d087730d4e15ec3c985bf102e1dfc3c288a1062e08ea3c2c4db121a0c4c18c8941125a454c05e87848f2700bc4d084d70f2622823cbc0a309091e564c8803509a606f43ab4773805e26843b984d709a622844c887938d42136c4a0831312191dce35087728f0b03747ae88c88ee7437c21490c1005e26842bd8941062e0c4c450890d09b604244c888e90ee61194ae48f5905e20a8483a46cb84060a7a11dc6a1128108963008047050e4c2a017c42b08520bd40179659053d00be3c2802f05ea232436589c5114215f4350822504751e16343802f119207dc4968987061e51444a0402f85ea27142da802e8e131c243c2911d0e0e42823c2c7050e16429a384d0a5224a1c2488d477b817a04f23b9c4292182437c23190fe8ed74ebc86741f383e63f0a3b4c3f105a6075a14fc29f13891d962d388e88ec300041ee82de87170e2c295475f8afe15e445c475788521d5c9d884630ebb11ac7984757885242a404890d68e9716e43f8881a8e531a0c9d4470d8afe15ec45a4703a88a107237ac5850da6450a36ac6850e5d0bd62cd82f48d9b54e43ff84f48d9710ac214859d01be12e235cc165265519ae2f185f50dce1bac32fc5970c6b1ce495046238e722022305d13727fd17fe2ce80df03c1176e9a987128ba70e9c94745c986520e5437983708b8b16c4b0045439ada4c82297d0c1094a3eba28dc32d074e0d7a288c32d074e100c1c1442d916226340648918874b205c8988e1686ef135c2de42f5885610a49ce4243854e090a14fc03f119108be4d08805125901ae21585ad099201ac012802b041607f4066422591d203e44a041f18b5614b207fc40523a50196202915e806b03fc214822504da019411782a1053e41b417a822f0d521aac0f8803521890bee2c885ab0b990a7e0328461053e43d421482fb045d0a7e03280ff044a10a411782a108c241c41548377054e0a7c1368de70f261d4c28d81a720190dde8428461211900d632f863300690d4e7dc851f1eed019621490ab01fe0894032906f05420d4c870406581fe01940dd908a80cb10b411280ff071e410c1238429215609b4156806506ee0c74875875b0d52069c3c990e520161d4c31a930286ef069c0d8900b1fda0da41bb833f0f760e92032c4292156183c02390eb0d521aac87290e305e60b446a18064885b089407f82a721c218bc151908b04da17ac2fa81a70362402c7f682690a3a1c2437d90e8883f09dc838422588be178c2f58225083e1974870441f844a10a4855835388da435217dc6ab05e90a7e214904f208908962148225045d092e1678fb2845f08bc85a846321e508be23384612185089622f85eb0bc619720f8d0f708c2431a07fc42901fe3ccc7a084611e9d03fe21480ff08d211bc85540ff885242d423290d4814b169c1ff8f2680d716b4946403f85f600bc01f842b085a01ac2a185cb0b86171c2308e8f1d2215d2035c42901fe029403540ff885208ba035c4290a5e0bd201fc42b085210b401f82f50b92171411780a50ae900fe21485cb0b86171c7388e6f228900d603982f30eb900be2ff826d05f60744017803508de10e4230846d007e06f47a68f430d521aac7a38f450c0e) (q (ReplayFast.packedGroup 6 0x469c8df11c32180c01c80031d29084e3178268838300cc00481a707a60f641c1919d200506de38c855f0e2e15b437386e90c3e144a020c6e92446144a004c0090081033600e96352999024e00080931bc237fc1a18da6812737041a083451b55023667b8aed191255b4677406796c62a0459e956d16c1011e32082a1294101060198dc5000237d471d828307b20ad4033835d1d8a0d045d481f3000237d40208b7f05a20b3c0234067800237d469e82b51c760a0c73e809300ce23dc066808d1cc211646dd81b71d92068c1b641b7803a00046fa80390e361c6432385f90c3209f475e40cd800237d471d828307ba0f4c70e84291d9225ac32181b71d81024e0f9803b1d55023600087190e2e0f64994861f06b61b9a023cd790c623af201dc7190e2e187c9214033837600ec0208009019a0004023808d012641146fa8df91a4237a4098829300ce1e7401992a4812707040498c2483833a6475e8d3d1cfa04c4304828508d2084a046c6a709f5011e00080470c621a9c04690451bea34846f48d5f1bf60a4c408408d859e35e46b98d151ade04c470140478002011c0468131038237e475e8e031d0107060468131008a015400082d11bea37a41498067254902360008d2105a23502023c7571d390116000804505aa37e2022c2d1059e35f2020c00107ba0b7431887608077002401d8357019900ee02080cd00021c6c38b803b208a3954023860f050e1a9c74f8629008a07044188225104e12748b9916b0d220234113861909da33b475041c183823952022c001208a0a1c72a8047058e142c8b58827038220c201dc1bb019a0104022846d00760e043538d44870300046908287008e180438d87170c5220c41128827093a45cc8b5808d0eb6089c16386910c321b4c6a4403b819a0104022846d000215c42b3855f0ada00ec098829307021a9c6fd8dcb25210e0606681311c060a4c23686a70c6e3a12022c0011bca06ec69681311c063942020c009019a00041ee82df008a379473282d1184a398402090ee808b157c2b884b7001200041c080450c4a10b421a843d208a44441c2443d803a10d4000871b0e32127c236838513161ac46ff85f90c861c14700443580020f7416f8df51d320b4424f8c2108c239f2216c01d0abe15c425b800107ba0b7c38d87190c4e17e42168df51d320b4424f891a885b086c31791111c2a127c4c5404580120e042af8571096e00041ee82df085a0114315862f222210d424f8c2105a238043b18ddc886b3a8c3b18e14885b0334004835780823aaa022c55f0ae212dc00083dd05be011423681c1a1de11c40e08d34808b181c0008385208a127c61082d31abe0114149831b1a4204ec52d404580021c5c327930b104e01148b98da7086a0d5c27686e8870b181c02382d127ed0e0600087171d3a37e475e80470c1e0a1c2368381070a49f4413917322d6023411384ed06761ba21c2c62b0c5e05143b18e208703007475e80010e361c643128ed30702189c31785f9043638821c0c0011bf2183c023927d104e45cc8b5808d0da6089a16ac2d31abd002600480cc837318fc37d41b786060b52066ceb9037e06dc72681b91b663b943838ee3019a3ae20dcce4d00021c6438b83d91d961c2c88f8eb91dc61bf4a8885dd094906de748801d070a086c0db8e4d0002381438d83dd0e320f640dc8ecb0c8217e430986150c22597c77191951db20b7c1a082d117f506e61c28e4d000238140db8d51051200e438c856707a60f642b6846b0c060e046ec838703721d648b5883f087a089a1c0c3850702447a1c2c3651c9a000470281b71aa20a2401c83d307b238ac1c283831d2249a43cf916b0d2e3b8c75c843d0a4e089c94e86031d9506de7268eb9085a178c28480011c0a0a0c2af871707b215b40668ee306ba17ac93582a1036e2ebc28c91d08bd71c641e983d9070a0e0c31f9254819b000438c871707b203322f1c0011c0a1c6438b833b068254c47714509885a3ae400087190e2e0f6428480cd8c260334a9845099b663b9472687071dc512ce5d28399174d10b67268eb9087a10b2252d2250a120d6a21ec0011c0a1c5c19d8341067e3b8c7df8dc2885b3b2c75c8e910c5a000470286031c9a0a0c21691c91ce2011c23192f3044d10b67658e4d0e163b8a215c5dd0df510a61e983d90de20e148e1440787fa0f9c2bf92d703ad0bce00e82e305be02bc8c540db803a102415c832d227a50a40e783512a4e00c4afe954a81a3007406880da8537007430e883483ef00740d7823280d701ac0fb8fa7093e3e7a0fbc4a3094a42d2035d0f51f661284862403f82c64d8a017c3ab25f9007600e803f11d20ff403589bf0eca00bcae481eb0afa15fc89689c51192205410085bf05e62282017c02f01ee132a01fc29b007e07dc4e2429b83ea23220fbc1f703961c5c2cb949e83ef07d40fe89bf0ebe07e414d88170efe232400e83e703ee075a1d3c3e71e39007600e898685eb1fec3f742f389ae0bd44d0429f8de238f20fbc0bd03a210ac214829f1c5a07da14dc02f0c7100ae201829a803b1b2c00e802b04061a1453d87390daa19ac10483b521a20bca06ec0dd05b90bce972841c85370e9c98942958d9e05b2146d48304e60a3483f422f88360ad2103d513102d042614a828b1e2903ce8148283050e09bc832406d8afa) (ReplayFast.packedGroup 6 0x9943e380bd225a07ac07b813c8eeb165c28a84e1135a169c2bf866f8cde10523abc205041621d443d886310c20ca42e495b1111a3124444455f8eae0814105855e8eaf1d643ab841504021f2443a8891113244c49c7477387fa0fe446847578eb210543e491310eae2444453914d12491d5e20a87cd0ffa1f243bf8757136e230c4aa857f0faa378ca9c89b1133651fc4d34757882a1f24898875711524e3c45f4757882a1f243bf858b0ed201822afc01b043200a4436887b01d6218444c855f07f21d5c030476d8b5614dc2e647658afa16ea3b1c14b18911d7e39d82ff008a21fc0fc88d3071e0ec41db81a9037e06cc100895d128a22bc19485c92b6225dc4b984e10f321452083c21b043a1034083475987c60f9448843459fc640541a290008e7701144c1831d12510dbe1d882ff843e55a4b1a83d7034e029c38f82ff1b72243a17fc1a7037a192c10d873b10f621b41fc839907ca418c803836f05fd1cee0de831d122e244c1fc83990e76247c1028759114e1b2c48d8e1f0d56386a39dc4d921191c7e02289828e23086c10e8fcc8be7167c0f042ff85fe10522b9c71110921d0478e93ff11a10bfe9a98710808b011420282fe8693046c26542ff925224f4186890905fe0c4444e42ff81420bfa022c5f30e761d7c4948209069217942fb87170dce006c014820301d601143348d1f115215cc750812f1b0917ce39d875f125208241a48003040617942fb87170dce15c400d802901d6230c02280c10be636148db871e869317942fb87170dce08642af88751bfe000c771822108360d24433475f8e761c5c10f8219076a1d6e1ad816b29a51d5e16987568eb3006c014813b01d51d5e1688f808e77087410f83e10412158238fc71f12aa1b4c4d3471f8da21b3c4a54107820e0c022b9c6d111850bfe10d821905fd158600d80230052072407582328abf226436888748983006c10e82190052130439543d7814258d21bac1fd11c90d5e1fe88e4869b3f2c82143498cb655a2190c09d04560aaa0d7c6e125f1057e128919e80df3bbc54c8efd02563dc2004c2e908220b1c037835100121014a1482b907ae549c1a4841d02be0d7c1ad82290d5206bca57821901b6486c1908d27069a2efc3798be2869b15a42b7838a8643349c0028d4b1d8e3a2c723846b0c5a204c414832080df002420282b922aa44ec1a6855f06ea0d34202800905724b340af9429083a0b6c1b1861906ae04dc3538349290201ba1abc30706ae0c022afc2df046e014c2b34375869a02f420282b9259a00248aa9429083a1ce439d8e8705aa05749078349026e038c0739507044629c44ed86c90cd21c7a1a6c009227a101489d82b9228e0b7411a834d0a120444a8c434d85720b74202800922a61874966915505aa483c03e806482bf0ae4004840502be4ff41a883e082bf002420294290572107402883490d520ae40af82df080a00241a683e1035e15841ba8573096e06d4a57823700a212240b592c286eb101415c815f05be00241a683e106ea3f1a0afc0090cd2001489e840503b60ae40af85dd0d1a0dd4180855f25560824386455f82be18440d88e9686970d2c2af8291051e3c422afc34b206e0a4c784434b850654a20afc405001219a4002913b22aa01442b3400987b21c5c38c800106ba00243b086190dca0f64000835b080a0f7400482dd2a4e10740af8756801308241ec800106b60d7438d83dd0ae21c642af84050eb2076c00480f1060e0c040f9834b29b9044e1838f8302251d661ec800106b6052c1ae80030e321c5c10181b102d61b94b2f861927d614340228b8d17124da4547475780020f743b082dd0d4e0d22386c01f002a03b2382d12f03d11bb60b58c488d9b0cb41d5835e8d97162406182648aab129c2aa84f28d470b0446541578b3e055c0f0469789b216fa2c0c4310b0213e2339c61322ed19ae2d286008cc3169c8c1416f8b3e05bc9df46398b3e1a3c07491888c6f1a3c88946339fca13d214dc2b9053518be15c918105370c048a9829b05b918ae15c80d302224e0a314c77f226235ec89f87208b0b16140a886cc8c4f0b641f04099813e0264018401d815e014400e460f9c0e1a5425d460786c6381c25f46038696198436b86908c0315e42dd45f99af6214c69b45f18b1609942f880608beb110c07284b88be302f43348e1a8bd70f6438b800106b61bb22f1c5ab2475077e02a928108aa187c39a401d803a077a2b3c01d160d149e00e91588a170074a6f4509803a513a27dc01d2c21133600e9588894b0074a0b4459803a26e221ec01d099910d600e8ebe885b007475441dd803a0772214c01d110d0f1600e93f8870b00743514113803a044a1c0c01d16990db600e93f4869300741a441af803a06ba1abc01d10690d2e00e83c4868300749b542d5803a39ea0cbc01d032d05a600e8168850f00749ed427d803a19ca134c01d27b1090e00e9360844f00741a54225803a480a0f9c01d23e1024e00e91b4807700742fc4031803a00c2019c04d048500260289324800700cc00480030c9600041ec82250a1a0ad411381f300760d740498bb0844f00cc004864b0002089415a850d17a5024e0da8092844b06f400141c1809e113a01cd1e1070e098a001c003001200cc38c85670ada20fc8014003801207040018d3908d639e2001c0090382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b600d842c83bb006c0ee4429803610a21e2c01b07890d0600d834085ab006c16a42c78036478a0cbc01b032d05a600d8168850f006c143427d803609f2134c01b04d1090e00d82428127006c049403b803600ea018c01b006101162f5856b252d006e022801a855f09dc1418f0680370abc00d831913050abe48482c7055d011602282c7858e006a238d0cf0ed643fc2388f58851b037ca4442738d26419c81c82731e5909c6138907e84eb4284833827520710a061469483205a0a0482e472b8afa45f470b471f845a39fa388c253022e0c1237acd05101e2c0a317c13f00d21cfa313c069015a1d1a30bc333271517d62718efe8a1b184c308872c83370b5c95640dd8ec21c6c204918105720c0438c81f30c2218bc06e813b0a19037620487190c5e02f43b082b90cd2000406e819b0bda35fc5f48725154517b620482b90602096c38b85ed04860734aa445ed8e2e102415c8351234618ba0ffc39f0cdd041e08381ff0402282a1c2c409070917ae2ca92748bc71c642f545d58002189a2b9c59d0be906be29d81ae8a6f0ffc2b9452782a21bd2260c1cb292d02462368090896300042ea445980024baa1eec58d0ed90f5e29b85e2843f0f3c10f40338c2e00ca1cec67b23f90e5e2d79570870b3e0c22c437582ce499a02dcb5100b50db6216852685df0f3467542eb8bda0e12172c3b727e5087e1ee836c843b138429c88f284371c5cace42198b5e48fa0ffc57b17b215e45ef81070d7203a453d88691795041e2bf8aa281d315f40748a090af22f74258857f1542080c0b28bc926560c745c640e98afa15fc1008aa080c30ae488c402d8666062490f402381c251c200dc929020e24a439580e91252260c01183f7043a086416e80bd0cd21a14343801b005a24e449983e90b0e1c8c42d8741082a0e3c1cf82e5125d00b618b889911060fa42c3872310b61d0420a838f073e0b9443a401b843a086406e801b118a09bc392838f12720c4c1eb890280531c5c1f040238cd2087410c86850d0e087c06e88c5004624e439280bd05b9008e3428219043a037446283fb0626008c48183d7071e07e4388402387f623141f381c50cd2086c10c871524e601844278859071e1d441ba8d7b12ae0cf419f82e105d60bbc81686a72055006e10c821d01ba07fc00d8023005a00a44cd8933132a0fec1898e5911f60e3c1eb421f843e24cc18b8882843f001410e821f07c2000c3b18397127221c41f48587063e1c8c476885b0cb61d04b169568872f0c5c189889910ce0fa42c3865b0e4655a442d8357871e477a074c0e9130624a4083c20904061302074c92904320e5c0748107073a531c1ab8711071e0f5c484471187ce086410e80dd082a1f24a16875f1206238c0508784873b086410e80dd118903a60748219073a1a1c73f439d84320874a9582dc81d30e5c10c80e907d20f8ca63890312aa0edc17240e9843a086416e80e90e5619a4a6387990e2210241ce838f05ca1c7a1ced3ff0f9226744e0913107391e660fa88e4873b161cacd4397863e227410e821901ba0e5c1f388c4872f041c4728219043a037410c8397118a4ffca6387c9285a27021cbc21b04320e5c13b8283073a259c6ee8ddb227a255a137c58904c908ee11d826f050a3c5a3cbc0f9103d1e5606c815c8f2706ccafb477587da203a3b9c53d0a611d8e1fd893c8ebf07fc4db475b817a463a3acc6c90ec51d5e9c485cc8e3f0e7c1cc894286f7137c2c2415f8752057a1bac21f04320d741bd835a83ff23140ff871e85cb087c10c875a83ff27040ff821f04320e3c1cf875b12ad07fe10e821903fe24a41ba877f226234dc93980bd0cd20b921bac3e70f924ffc1ba41ff87ce0c7444e87570f924ffc0ff88e48eaf162c10c877f226235ec41187d102961b244ab83ab06c51c7e46283e7043e08644e089670e3e0fe41d382ff0f921b24368877f12ae35ec0a583608e3f0e644b3460b87d247cc39045e58e823c722edc57d0ac30fa41cf860b0fa1157e2be95f506df45b43ea42af8abe080415742ffa9de1052157c2ff0762176c38f85610abe0dbc17f85ed0f360abc2f2457382fa5302157c3e7005a008c0d08773071e086c10c81bf0376082c157864b0eae234446d86f30ae51d5e39d89ad0bee258a39dc3e70f0917de379817d202d179645288ad11760edc2e488a88bb70bfc1d881a9037e17b42fb86fd0a6115860fc855f85fe0edc39d856106de0bfc2af88750bca006c2fb8029076206fc0d981f510f61b9c37581b710c6167c2e481e1111a1834077455f8e76011443f836f0d920bfc1c7821b043221841d881bb10f60abc32585db074d0dbe39d855f06de07e40fe889086df0bfc1db875f0abe1cec17f838f06de07e40df81b303ea21b443089f910ea21ec1fc8329074e378cad887cd110622243fe80cb0faa1384446455f8ebe1cec17f838f043608641d883b7037e06cc0dd82af0ee6157c3ab87591bfa167c35587348eb31dcc3ac8045041e1e4c45488cf129e250c2d384150e0a1f340be87fd0eea18044a547938ee61e4c45688d112c615fc20a87c90f9a1dfc3fe95390faa1dd44af479386521e4c45288dd2b6215fc46c84150b2e14543e684e10ffa1f5446d4793865217243c988bf1176169c20a87cd0ffa180445b859722651e4ead8877513461e162d3857f082a) (ReplayFast.packedGroup 6 0x13cc2d3829b043615fc28983c92c4605dc2dd88151002109c21189b30a4656f437889a912d21d240158958853713cc2d3821b0afe0a6c3af89790b0a0f023afc29b09e6169c291821b0afe144c1e483c30faa2084290c741130a25a4ab18520853713cc2d389b30a4625a414d8521816a256214dc21b07da0ebc3af840309e6169c10d857f0a2616ec9e583c9102a205c495940b13661dfc07b80f90a42075c49f8335017a0a6c907475f8412227a3acc6c916611d2e27985a513650bb610d84f30afe108421286690d0a24ac0648e2505da1e0a290c5a9084e108c896880103d23dac29047498436109c255470987ce05f42d487048ddb0ca41ca95b0823f14ec2ca811e8bb31244a6245738b3a072424885af258a15cc2ba8103020a13a4018450f817a052c2f94501813a1b1c04b8030834b13844798193032a16bc29581a502d2120c98b81cf093236cc280401d89c24b142489297003a46da0abc5f302ae0584018443b8a1e36dc21d85f28baf068c2f940e581aa039401845b989c223ca28cc5a70afa0ff48c6450f80b24ca49ad813282e313842cc85b90dc24f7c0b892530c62146227bc60d09221c6400185eb04fa14e421f93c288774a04099421b800e086c4de43c787c61b4c21d84148437143c2bc89a90a1e15ec4cf83c7118e13dc10d89c28a1f231c101850f130916e62cf84e10dc205c429c85148a1f0f1c46385b90a1e0e3c1cc83a312d2242c19681f504020654473889f1b72572407c893e8b73231c2dc850f8782169c28745b9873e25621e3c3c7136516161cc839f12c202d44a6455787f219ba27bc4f709e513e629c84f88a27109c21281c70b4e498227bc4f70a1f07d447344f78b4e143a1e3c8c7078e13ce00389bc878f13dc4cf84f70402227c2d283c709ae15ec279816503be10842138425036a16e472d8e5723b513ce2bd8421084a13cc2f943c79386155c10185850b4a175c1e385128baf16942ab87150bae25bc26b8427084a07d42dc88d5102a071c3d945d78b4a109c21187650782205440b8801226256f438395f48b0b080c4e180071126265c003897d0e2a07d446f815d0b5216141cf89508aaf001c2be8587132d0f1e38a83c68a2707d4432450f838e109421387150afa1d2440b876489ef080c00389bd130a13dc1b9c373135113de3dd86b9063a24aa1b9c5a50842109c2bc860106e60f0440b87072b750f1e2138425038e49821e0c427084a16ec1e3881507860f043d9436f8afa0dbc3e843c5878a3bfa1e3c427084a19bc1e383c924c10f1627283c483bf167c0ef85f300b2143c22a861b026511ee23d847d21c113ce05e874b094d0dce21384232b7a45c4335424984920dca003c0070fa50bd625382f509e510de2108425086d11d60fd88e688771f1427b400fa2621dfc6bd87591045001e003898f0876175c4cf85ad000e163c23a85cb0e6e000c007811f13521efc4e1400f88ea1cdc2ab82051386231c00789b288eb16b46c185450b5a360c29f80070b5a360c2ab81e3037a06fc23a86a10bd911d6248858f0b5a11d496f8c8708e111d608e847525860154281806e88eb17842ee86150c3e1bec384400f8b16003a08fc49125e213840e781cd023e064c987411f82d200c42258512801f07141f487150842109c211842507fa16a400787c10f661d243f5877d0f1611d469b811f03d5175e3d78007131e155c26a81e48b0b071c21384250b0e4e5400845578416227a091c591024513e62108423093213e48558445032d12ae3698584800f001c21dc1fd11cd0c9621f875f0d923b5469f8669064a46da195c8f328d226ec27384e90d521204216844707890bb63f884aa856f1b2439186691da9079621084251cee162421d4007800e16442a481238e6e495a008c3e927fd001e00389c2801f071c21384250aae1e443c381eb0246075a006c36920dd001e3e987bf13521e8c37685a30f5e15243e987bf000e1b244d984e11892068c296400787fa0fa438a81c70bb20044007800d000e175c41193ef05fe213c42c885b07320e7c896875102aa34dc3b89179010a0cac0c287c303ca0b2417682b68ddb1f4c2a4842108461bb42c585870f4a10fc8554495892a05a2376c7150a92071c21384250aae1ea43a0878710b251f4acd87d10d9219a476a87d724621bb41058947115639dc43b47d7929a08140b588bd074e1b344b047d3841a26123dfc421084e1ef63678583239e355a291c427084605f429188070f224072292c6f307fe05f429247a38b52071c2138423084a1ef44e187150e921ea43e4880310b2148410687a313091ef64e1858b0f5d1eee4638201113d1ebe10288c68f4b081445947a387d20ff459944f98b624c3a27bc4f70a9e13e23d0c22d0cae0ad23cfc6c902d91e760ae8a548f37494c0b88f7b05ae0d6a3ccc15d14e11e169ef86e1264d1dde15c833305be454c02980308edb34246888b012ada327a3b5d16f0ee91d8e21f85470b2a05943bb92b309ca035404c84828ebf16549f78823029621643d792b28e8f288c49b46c18b4e2dca185c3cd061517b62d690248037006c2f6401d8036007204cc01b0131036e00d80da85e7006c17940d1803603422b3c01b0acd0db600d836c8a17006c285469380361b0227dc01b09f5133600d84cc894b006c252443d803610f221ac01b0869)) (q (ReplayFast.packedGroup 6 0x1a14a63881f02664c0427386bf0e220522413c3e32b051f860c987e08fbb034c3ee482583920ae4204875f103f1a14a6381330c421baa409c68522a51fbe2bc87ee90230f8c0ff480d866600a2403c0d30061200e2be857b1a091fde11494c68feb1a1409947f385720b723f8c5790af62d9a3f7c57b19fd1f8e18b8b388fc3062c01847b38f661bf23efca751c2e28f23d1d22b032651a23cbc7c50846101c34286d50f2e1e8c8a987811da2531a201c4032b491e8e53787a30f2f108c20386350b2e1f14342870117fa29bc1d6955d079e0b7c1148aff0fbe135c3cb47df996632343768cf88f2f1e5c2df47db83f6101a3e2c4230e72101a3cbc8170efe1dd464d472da9224cb41b147018406101a317cbe1063630da24acfa702423f5a203c423080e16449a88737092a1a0c394862f0e591ab612883b12af918be38085ad231211d4289d4f325bd1256211840726a2125407887370b2229bc2d685cd037a55e224ac205080f101c6864475892246f421e4045a81e17ac022931b092910361878c38880f29bc67087e10846144c6708a6f0c72101c089820e880f18e4341859b23120f2405e831708ea101c59a4113a29e531c310868322a6014c15c81cb0226103498080291b3a1afc16a839d007503e607c95c88a27338428987e114dd144e537851314de1f6c317879709ae1ab2317c4230d0a29bca6382b922a61a840299209060e2bfc31784090f891e5e2f88797062e318459a80c3080d144e680857b09ae07d405c8b770b7a207c07c882101ee31ac3a082b90d420c1c2048cbf1e3a0f8c18f8c9b0a262f8a3edd1850fb5130619683ab098229740c6840b1ce635da3eec0e300611efe21483068f2f2afc3cb8a868f6718fc24347a9830a19e691b80128be315fc2bd8af089f31a2c33c803a8847343c537842309f208343d444f9884608342118a6f0f7e1ecc670831f09f229bc57f8be30c5e1a84abd87c50be20e6465f47c59a0232fc1cc86ca8f7f1f7453747b3840a108a27cc1fd084511d656f8317157d108e5378475084613e461b820315fa0574a9a8c9889f329bc23a8423040607ec05c8c3927962bfa211cd0d0f6611d45378423001207ec05c84f909ae1efa211c7b308ea29bc21187a397c60c54635442383f62ddc6358aff0cc21e8c211878a8f67080c23ac7b3041e29bc23a87a98fc2338223acd0d14de338423a87b300c20c7c5f180b90c5e15f4350873d16ee144c3d485bd09ae34023d4c57d102a205c896913103d657d4acd80f70f8a19a41828ddf1cfe383c35745138572058c74383b7045252ac8a3856706b511d653785130fbe1ecc53787a9062e0c7c6348b35173a15f42d395ef18c2135c2de8817104244c43a095f500221b241c794cf08e91ea63d98a6f19be314c5ab86610f1644b4898881519be2d5c2d38a6f0afa1ea4ae885bc8f6729bc0fa87dd230a1ecc3f0c31d18711ece60c8adf0bce1eca3efcbf3062e30623eecce10fb70c5c63547d787da075a1bbc661225a20542d3857b06ed1f4e30f93a68f8b1b443678c928f87195c28093e88f831a3437247bf85723404343944b05be039c35087bba472383c03244f98afa13e427985bc89f315f4543962709f11ecea288cce8f53510435c87a88f5f15f42de916d10091ea663f8e1719ad1e962a383248f4715f45bb8c9b2a7e19823c8c4d9278d1e0e94c93ce8eef0fcc21047558b4e1d54330470384521c0a23bc42f08ed1d7e38c91a282930524018462f87fa2dda003c0070c5d189e00386268bf3001c2fc474b800e46ba009c00700251cfe003873e8e8b001c3a246ad862e31822e9ce1b26b6463a089c40d03961a1c15c8e8722a64b343b080e705aa50a408942b7856e1c82290c407024204bc40f4513863a57ca27cc7d1159113ce544881688eb1f44620442786821dda212c59f0c69108e114942c884342048b6860087931a142d981cb229e166c248965d237a187c216903287831dfc40b860086e71b54342944d0db210b41b686510d590bb640a876485371ce41da878080130ed4004421b8e72174a0f2c7cd09a656e20e2c0bd04c9001e14d8475130a001c3c18372800f0794003821b08ea26141f384f30afe0714213842524c216ec1e0882107920e6429041e583ca267c00387170536072c306874a83cb001c2cb87170536072c27982ed0e964bc40f284d309f2263a0f2c21b08ea261414d81e50ebd0bb60038475130a086c279857f05da4f7c4ac839f0781001e4e18007133e108444f81f90535001e23a80070e7a270c14d81cb0846144c748860c8f0751240fc893f062e227a3afc1f9113d0a6e14d88e68e9320843a083a688eb0a6c23a45138e96086c279857f038a109c212871524c110de29c83248843086c279857f09ae10da1e1c0a102790a6e14d84f3043615fc4e187150a250a6e14d84210a76108414d821b09e615fc28983c30b4e16ec40b877f03aa052c0eb88210e820f24a0584e10b2e145437089592ac61d7c4c24421843613cc2bf874908420f0c2894749843613cc2bf83c90a25108610d84f30afe169c2dd88170efe07540a581d728161d7c279821b0afe16ec4108741102e1fe42108427130a26a43a484f112b21b2436683a712d11d7e1048121113d16165fe8523889a2d4430f872e85370a6c291837389e626141b989b28a47) (q (ReplayFast.packedGroup 6 0x5c4107411581c616d408a820e89f716bc91d411582e2038c2da8115041d11fe1fc8b4e83bb15443004115a30a17141f3800b022a067423f83c903b906766c384fb033911fe2da873d0afe0c5c23f86870d6e1f047ae80bd024204bc173957928e612ec7ed847d2c351f063c3885b106d11fe1f381dd862e077426b847f101d077678e8c4a822b171400587c90f9a1dfc3fe91290296067408a83c90b7e002c0f78a04833b0cb4205819d271607741d588cc822b17143e4877f2252052c2bf8f5d017a002c08a8687231212ec0f7932f1d7630cc0c78361037e544442641158f9a1ff400585bf03de5772087c10f022a289c27d8031046a039ca13835b1d760cc434787c08b8b038c2da887f041d07bea248541031e21842e289bb28d214c4a5e84e703de13448ab487f81c65124440487b951a198456248758b36142a439c4d715ed14862bf852090cb15f42bf8ae290c715fc2bc8adc8f47112c07384ba8a333374642953915c912de6508d0b2a722c0a1e3d0891e4a11ac232908f235a420a005c0e30b6a002c1074171831e0e5a005c00b0a76002c2d7818f261d002e439800b0d0e12442d781cb02e2176434c869d031e15042e285310ab615b43498441096d05c6071800b079221c400583c90dd2461407185b50e7a05c407c83c710fd05c62da873d0dd214641cf81710da6218a28cc6e9192e146418b8c448a331b3c04683c789b2441a005c0e30b6a083c00591850a320f1c0c785410b8a0cac2ad92a0878f038c1e38a51149e28c44e98a4d09a611fca9c43c794da299c4ef8a3d145a297c1cf843102a20fec1e3451980161e8c950855b0b8a14623d1c5190a82063c195451981c6146441985bf102e1dfc66a8c850eea2b9228cd18501c628142df88210e82205c3bf88650a3254e443a8ac48017038c2da800b041d0d0e2a087a28017038c4388343110a150422f81e30a3a43ac0c785c5203214c4a3484e72082002a1a1c0e310f6461444286e92bba16fc40b9131111206fc0da88651aae441c8498ff306863282444d5dd21f9221e0c78530910b16d439e488389ae1d52440c317158921fe6638ad918f255b4664487b99ba3214572956d19cd21c64388a6c90ef135c5af487587f62072439c5b501c6083a438c9df147a55b453a4533839a543a005c00b00e214ca437d2b1038521b66658867862e3172432ccdd10c70c5c6334835906a035c0184861876e3a6a42fd07106d24232429c1b50be520be1fe881c82c300c43ee816103c11ece792827920c1175e0c9818b0fba175a387c541032f196c053848882e342940df911481f348b464186cf18f9038e07c8a5901c61ecc6ef95ef14ce1fd40b88a3d073e0f8c2bd819714a627dc1fe866e832f05c451e839f0d9213842cf8717039216c42ba8499032e36b429a8a2d0de20fec387935310391ece07c8a6d2bde299c2bd8a5901c607d452989f70c020ff4a059623104203dc0bb8741103a28f4a3d882f14160c4c516468d867217a495540e3abde038c34687b2877b0ef471a47b381f257bc0fa8a532c7e16ec40b91310f6521362ad92fa8f67296453a8d5714d91a3671a8ddf077b4d6491841db93e227ac6ab89f481c7150407181db1c6a16640b28ddf2462078491180d30fc214c20edc0f90dd216d439e91e72229038e2a095ef0d1a034c07181db144e1f8404c853103860eac3d99231077a28ba3d9c0e30f661bf42f0845509051ece2ee863f08aa121a346d25302c607842ad85590a5a14ac0ca81a703525444ae283630662448c3d9467b8d1a19ec01d4835906a00c2424c57d0af229aa421c4b91a2e12f241fd4192b8a139c29a44f58d9e13d241ec4e722ad1d769d880910eba42a241bcc671aae31c241ac225252520ce26c8c5090630ae4a4a47e3809617ca12fc0e304560b9a07cc0f92882097c2be857b0fde05c4682425f81f25104513816304be138429d85991bbe48c4929917b0db6034c04c80310fc251540e183ab0dfa0ef631f931684bf03e441881f528821f8c2d38cd509ae16f440a912d0cc2316440b913119ba20cc6739081077a07ac0f480f702ee097a419c16303921c5c2f9913d01a6038c65687e107fe07ac07b882e906320c407c8833062e0c7c5d1483382c60edc114803f299e0cb4a3d95f1248244e4a7e483181f207d43f185a70b7603e40fa87e307fa169c40a912d0b8207ac0bb80f7105e097e12f86a1100f40bc479425f8c56289c40382b902c606fc35094ab060a00c412f86a1276e0bbcae2482f8c5616bc513816303921c5c3fa85f30db21b7c89e80e305aa00c4184856b276e14b4a7381bd01011f8e5ae87e316ba289c403882d863e2c6a403c2b9228e2094a558806905306540174825876e08a404b93a081f303e42bb88290af215f43f78d0b19ba0c5c31b8c6681f320b407c4519862e311a0a4c84f10b244b43fe851881f307d441285a701f2321466e8601102a205c89691310cc2385c62c814919cd03e60fa882507fa169c417881101f2311a417c1f5104a169c1fe8811192e180440b91311aae05246504825904a16fc26b95ef16d920965ae8b4707c62dcc40b882122621d046ab881d1e3a2dec1fd8b4f104a2ce2414c4e10a7620a2416c4e10a761664414c1651bbe0784069881f8fc223ca0a4c62b298e204c02981db0fc217cc071862b0d42) (ReplayFast.packedGroup 6 0x66c04787950b5e106c0fd850304062f4c30e834b1e3e4d2c478461d8d561aa4aa290252419098e2da800b00a2066c04787950b5e106c0fd826304ee416403e922a8c2f17848ae419b833617160d381bd1375098e4eb80e904c50a6607481fb13ae098e2de88172262098c9c78ba10eaa2c62131cb910eaa2c220cdc00b00060144037829909b22f4ca6a841b0b5e349c78f834b04c6482c0ca819b0a690a66005841b073a171414894d505311716005873900a203a42da8795107e275c2de8817253644c429d85c4873b3f3c0928f2485333d440928fd8811f07eca5c40518f82002c20c8051011e01d40fd81a7037a47a490b8d71228e0b7414c887f045f067447941ad8df20e22047c051001610643e085b5011e138410181fb0a761e843ca822f035a0b6e0ca88f2845f196c98b41ad8b5e56b4281853b09c2000c08f94b308a235c4076c8f3034652a40768516811f014400587c1011e07ec2d786872992217c354902482eb070c29881751a3218120cfd2b70565035e27386fc811f023c2a09630811f002c2da820303f61ce43ca8a0510a216fc16d8815102e44b489886250c2e030c631405181ae029c001808f01ae014404e8097106a0734306408f81ae014400587c1033e029c29d81a709c21064101809d036206b42ac808e835b027492d86f70df20d0432c82992419067e06b80510f8214ec0a1c0a7013a025c0d381b10c3a038c22881ac81db06dc99f407780ee4c3a06bc051001610643e08143045e1a1c3d09567033e03b437b86f906fa00ec171839d01ae1aa429d81c327da05a229cc5af023d08be00587c100a2050c11784e100de035c29d881e828701440a18337832a0e5a0a1c05100161f040a185390cb60cda312c66116f64e3c5a341438f82002c001806f29aa050a117c015045608bcb3082aa8c2f2b0c3e88ab486fb0f5415e83870dee00ea19bc833045d03b61c483870666095c41a4051801601443e080ed037a01bc05e8541036a07ec10187390d0e2be481e808d85b6136404642db8b7e205440b912d0efe1eca16bc2290e5903b6028800b0f82080c0de854129aa002c39c806f266a000c2da956b1d2e03b437480b305b5050e101870d0566050c2f491868287080c20c956b045e3a5c90380ed05ae009cad34051801610643e0873900a21a1cab382030c2e035c3f08143066e025c41c43378b6a002c34395670c2e035c3f082030e721e840e18795021e1ba40ba86f706f9050e343956701ae1f840a18097036220d430e938b01c60cdc0874143aace035c3f081c3028656cc1148e971ab619cc298461780de0b9c25d80a7265d0146005873908321f042da886d0406185c0288049014e55949038003266a0aec05991f50dd20b6e184867b0d4e1aa4116862480a3014435582db045d185e436800b04061c3439c87c10b6a185c02480a7034e5594001861d0166038c33dc5af061219ec273842c8c2f002c101886d08321f0444386171101221e386861d03860c843028fc89103000c00587390f8216d40c5870d0b5e1e544409207044a067433d4881a9aa55aa43fc3890df21962436c06f034e26ea32cc0e307060cd41b6414381ce20d430e82ab00020b5c0a146178906122402a865908a906660cc8616907306c430b883480a3080c0ca81c300a24ac49068027045205d23d9c87b1a6e075c1f68ca085e7089417947618b5e4b1426484992ac9010602085148cf716840769207107109de3d9828f04ed0a2ea598503269d09d638c867b0ec109c613a827104fe0a2c816427184e2417242fc07d00ea0aca426c2b9269a454a41fc1fb001520ce15985af258a121c89184e1261e3c3491947c18836002a0a1c1cd02851876909853084c74e1c9ab8263272252322e2c5c50eaa2c4c5848e17163117165cd8ba11c2e2e4213bc2771e3515c613b8f2083df0b8c30e82dc833b15b4ac283e081eb15c4a6240e38cae564202dc54111e5002e07185b5041e05c407a8a5901c616d4a2c80e30b6a083c02d80f50016067426c81ef199506762e280e317fa03d441f405b8b6a038c10785c501c6002c0ce85af01ea07bc0c7805b10661b5495087c10db2156c37e863f10da23cc0de8470906720cc41fccdd15ca0d5467345c581c617142da94588b8b002c2da92590016036451380f50b6a1cf441f85c514b120fe34284912ab2453cb2e80e701ae02643e745c58b6a002c071873d0d0a036407a820f036206ec0d381bd033a07bc81e94851066016c806885f0b8a42d20d7c597035d17166538ca50862328a195c5330851067e0cf8199106908de11483a928bd043e2d7842d204903d600580e30b6a043c0df832b036a1714107884d01e904560de80d8821f0cac2da80e3001617141078115107e21345fe81ef0006043c4ef8a6d14ea45dca889369046e0eac81f814b292121362da80e30656083c1e4873c907f16d40718887041d043e88a8a6d0d9e29d207acbfd031e16c408780f5079a20fa195c5b501c6083c0b8832a8f834a841e3c55b0a690cae071832b036a06fc0de8541022a002c52f8fbd13be29b41e38355074629d4505868520790cae2da80e3041e002c0f7832b022a3ef487e432b8b6a038c107818f06561f0241bc63f0911016e226861f00b51f062da811501c6083c005819d01b206ec52f8a6714960e64269908c8b8b)))) (q (q (ReplayFast.packedGroup 6 0x2b1227cc24309f20b8c17382bd044a08e401d460395ae389460845f58ca21ad22e2cb2d1c4a2a322b8c5710186031455245719aba2732131c69904c513ee1ff8708894b0724acb449b88121ab201fc3b7007d11fe1ea879a88b31c642fa445387fa11fa213c00b0f2d106e15c8d7e82bf10240af43d3823a171217fc3e705fd0f1e1fe8704875b1864301438b8d0a1cd20d2c6d70dba069219bc3fb07fa2ce2179c00b14290b6e2be83e90cdd0b0e1f483e715e90ace2bf83e70cdd098e34e8262852f09a4398428b9c4a307a13cc57f0af62aea13ac4cd04c7024c3538132834b10b4265419d8d0a0cb46b2822907520f3c15e8d5b070e1be41344187995620146034013a2f2004a0a1c7af100a19b42a98856825b0fe46f1411f871e4482076c243228d038e6d08c5880cb126c161405b894a17ca02bc24500ae014c2f9404b80921f8a012c5af083644d2010cdf3090d00769dc82688017002c00e80250041010615c838a804b0ae434382df2896039c350949b085201943588117039a1162010c00b003a101415c8021004a0ebc0ca82030ebe06b41a08c2d29350096005801d00421a840ce920e804300140968350803b002c0c3853b0082100c00e83b502d610741e6835f09f61b6c51791570c7e1ad200ec0210016010420185af030e080c29d81fb09c2047c02d92330686064c00e81a50c8628bc28a884b23760a2a010c18709c214ec005804101da0ee4aae8143004205ac3814021830e0f4c1e8860d001600840fd8a530cbe080c01240418b5e002c0c382030a76038c02083b5144e036403b804b0152089401882630ec24e0a020c00b030e047c29d865f09c2016c0c981a504c6212c020411f8042002c0fd8a53030e197c2d782030006047c01240e38016061c29d84e107720cdc07680e3286205ac355903c84a7138416d40e3830e14ec270800b01da038c0a1c0a70cb60aca076c5af2ca223ca071c00b03f616bc0c38003023e080c1dc832101c611440a195ad29660d4420c853b03f61384076414380160ee42d781870006047c29d814329aa0aca012ca75147a277c7de80248447448440b4187801609d40c383b5083a080c1e7825317fa1a1436a944d04461b64216878c84a7002c101802103f6094a0c3c021001609d40c38403084a29b451e89df0dda292a0c3c021001607ec529818714da16ec40b91310fbd09d600580210e7207ec101825394a6277c117ca7514da084e1fa84208097013402541ef9c16442a025c04b292252020c3c20313f1043e087906704f23cb2087c28f0ae103fe1fa808f8b4e1082046cff504fe3fa2028c293050a4172019cd9d05720a5c12987f31cfe1f740c383408043002c0288033011e02340108781035206fc201853108a6189403240218f02101415c920f01fe191499c82750012100c0df95190a620084ad08d9507c1023e019800b0b8a01443c084050572002420181bf035208ba046c00b00660144aa940338066002c04681fb011e01d434394c8811b02340198051001620fc34384270d6e5324a1b869d080601ec0f7810f0cba139c02d41ef8b5e178430a9157078e4b7a0bac27f042502360058051075a00cc2d78491011e07ec1dc82030a0656b420e83d107a6466404685d9014e150495b82b302ea1a9403d82f2811b00cc005820300a22ff424883b9083a0f442d783d323320f3c0fd86871a66359405e8af90119023e962803383de16bc00581fb06862814346800b03f6014401981ef0b5e0d0c0478203296655d23c6d4d70c6900ce005820303f60144aae83cf03de1a34a5982dd228e1e3401986b48f1b002c10181fb00a21a34a5985af03de0d0c50295748e5b3d8c0958fba8d1b07bc21381a7037a201a06bc0d70a6119ee3f0805a8cb304247b4461d8cae00ea0f7c65900a2002c0fd85030c3a19ec047807523d2150490b94c903de1a942408455034e087233dc00b0cb207ec281867b0a82122424186a50caa1154a648193043919ee00580510cb218740fd867b0c7a197414c8203296519ee00580510cb2187420192b703f6140c2e284c30b5e1a7435b924d0d0a0d0438c84e70aea16d410186250b423c7c29d81ed17a5187620192b703f6140c1dc841d04060f3c90482e30d4a0acc0d381bd0c3919660058051080616bc21381a7037a14c441e852c8c4b06fc0d4861d8a6220f4479442780a208aeabb813102523c02028c00b00a20ae4004822b28961a1c07382df0f761a8402842b387720aca1c5c25b084e07dc1f0422b8016014420282b90b8a08ac1d7819504061d7c0d6861d068230b2115c00b00a21714101861d185a1a9c0cec405057203d41f0819d0aba53120cec20300120ae4202819d0b5e15d426180650456482400c95a1071508ae08b81110b5e002420282b905ba08ac214884d0fc2061c12a8fee8c3b002ca4d8050835b09740d6422b803208ac34645c5800a35c4096c6690259109e19a825d084d107e3698b7080831384020923288371c5c2cb92f08697571401542998c22550a0cdc41f211901460cd800b00a20a6403a82628533171402842638b5e07ec1a186a729910146005819b00a216d4131879505321aa42d781fb06850a6620d84850f1a0d2a131c00b0336014413184d717b21764354957284c716d43ca87390531066e005873904c613642da800b00a2) (q (ReplayFast.packedGroup 6 0x169c2dd88210e82228445688ab0d0a313c0ce88b09157169c2dd88170efe572407b83fd0d8a2b144588f5d0ef702843bd46c58b4e1b12450c3fd2c4608040b1840702fa313c51683ab063e174445082291745229e11b8b3918e2169c62c83fd114e22ac45780cd11632b140f18ba2915f229c0d788a90b4e16ec4108741115a205c3bf95c907fa588c034851d17ee2b1449d826f18cd22b61d38ac49157169c00586c4915315fc2bc8abc914f080400588a0914b289418e8bf0914335d4516426f87e2050405f81d5007a09ba0f1c3a3056503b60f18e3901d91cd60be80a48d8b28b45fb93cb158908de362823703f63162362c735046e07ec64243398d8a0ce244fcacb2796300a16bc80902d60edc16b488b902e19aa43ac2312c891cd60fc823703f61cd23dac6f314951cd652c80e30f6a109c2bf87d5102e1cd418a8bca8e6b07441db82292242339c39a86852c8d212e0718a5890874adc8124187830e32923efc6cf15391f2e22490248c0f44c43bf83f51a6e35ec39180bd029619a430347a989ae4f1a39ac5b303960f2439a460d8c1a112407a423783f208da22cc39918e5008e070868725ee008a224c69d09221164216827d089253b23c9c229004511d661c86f318210dd62cd847529f508de11b8375188d1c4e37094fa86eb0dd411b8a2c86eb08dc1ba8c23084e07d41e4827909831f5440b877f158a39dc6314375846e308c21383751082205c4108741063e0e9c6388ba3189e08a43ef437583ea2b1211bc317147a0c5c389868b0822002c38b81f507921a1411b84070b4a27e41fd84c107ce0c4c337838f06ea48341148b82898307d44ef4237846e13023c6c31d155d1cd62cd87332ab253ec06c84750092489a389c1f5062e29d41f489f907f61a2c21385a5062610843ea881705b644c41c783992bea44843d986c916622762356c81710811a2e20892a88d132c0c61f93cf14e916261f486ac81bf167406f4543803200540d0444b836606fcac5879286fb341c852403980720e0a099c68b0dba04ca130c3cf07aa0ec41c142439096132c1c586990d3a09a2112c685144e090c08293ab10961a6434e850a83c70f3c1d58195144e13441be8261044903363428d6501420edc0668542838b165c36b838a825b165c39a401b80360824672401b83f2112c049801b058a112c4508b791a0633042c4812d07320714409401b83f2112c00d809381c21a3c2cd91888037340c00d812d0125006e00d844a8127112c5b5809303c5192e21792de8bff556421693ab01a115ce177878c889730f4104866d089631ba0adc33302b64d52225c30f19c90ca618c830f173d0af65d683291775037e06f85fe8577112c25c426f829a1ea210bc39f042d037e2d780df039212442b98842848b1a2443a40578b3e4ddc02b41e38d0a07e45a18b3703c606761d58d65045240f471c82bb112904b60968093114206743428c9f07fa33041cc888d04de343405e8a27046b0b9c17182351b5208920cec19d193e2df4684419d833a31ba066ce97057a1b64066419d8c96065464f819d0489192e2768685193e0cb41d583750c961b7c36c845506da10b435886530ca22f9c67a854b07461bc621890848c974c84122c31317cd024e09688a10126227a0f1c313162d024e1fe81e307c61a141cf826f111602f43e487cb05c61dfc3a782bd2a7234242cb838b0d92024c34e86b10c961c4a096cc3d048a22846608399025a3302122c8a5114207e49be8c3d16f2091464f80b51a121bc418c8be68de30eac196840904a2057c6dc84d10de205dca5f8d0c848b30f4064833b073e0c645f380a10ede0ec412893e919ea0aac32b8df3048a014c7c58ee908ca3e32452cec318dd22861008b00913f07e45bc47ff876e1ffa412c10500611ffe412815926c913e612c83b104520cb4990835b0db2056427c452783b21ffc293489d812a00c2412c2b9104922662a09468912b05640b3803086e30c9c1b84825904a03b2449c229076e524a448c2bb26e11c9e1cc8de2803b0f341e7835f0e4e0072447c54113750efe1b883bf078d22361cc84fa91174ffc20a83fb166d222626f84aa842f0e8c5d640138026055210ac215042e0b8227ac4df09e9221e11a8030910310c47d145158b1a145243fd587002118a61fa862890db2d448d686b690af0e8caef42a58e720a922aec5590aba4dca426c5891eb914f629e84828e6b1cd49ef952e907f1a2c38f480d8572102440642d985b2524241ec13f0bf120e6368839f05fd20ce1fc82b2903f15f4acd479fa2621e7a403ca43018230223f9c2bf00611f8e35083848beb165c8ba87310cfa19c436b85f501251f7e19687de850b0a1482d47dfa2621dfc4bd42c1857e1c1213ac2511afe0c1438482c104e91f76596830f16711f0636495f48f770f541af47b3a2620fa4afa87230cde1b24334838f0a864b6454a47af942638944e9479b900a29223cbca43063a30223cac3f907fa2d2a103c2070b7d046608c8a408f1b09a41b046918cae1a423b0c4d70f5d1c2634f8da48e0b10248fa47038cb62f2a020c00100811ab61f28c3e85170a2c572468d82164eb2152c781080a0ae436a94c70d0a1a34a9782a50d6d1a3634294ac8037006c09b88128cdb042c5204645885a1aca2fac42d0be9050e2bd81428c4b0314b244619a242) (ReplayFast.packedGroup 6 0x1e4e32385308bbf034425d42458bba177c12245eb892217aa383c291051e3d943838f6680b7044408b805a865716bc248832a8ef70cb4382800106b9141e703850706c51a6ea9988168c1b11a487044358ab61eda180d11d21da147c80d405180a2348a0f9c7090c1a0c04183869b03e61b8c21a4285850a3d8a360c7f32a311866806851f21a918361ea8875043d142e34194fb0b361b7c36c82d50d461ac4329850a8bff0fc42bf81d48be30ea4aa7405b80b61424a4345c5a196147c804443984ba4a521abd131160605b455943279a6e050450d40d781ae14b215dc68329f61b7c36c82d50d460c14358864104d108962ca8491020a040c06882bb0061037e06f8327044a037c1e5823706ae080c1048a7b14de17c405c84392306220c3c58c292a262bc221ccb29150e1ea45b443578412108a112c0df044a08241ab42f3987e0bcc5594357846e0d5c1e543c185ca179c71283c114d50d5e0058357040610de2d3857b110615ec50e89df081b4f24712435784060824005822f102e1dfc2e2422f8af616fc26b8a530b75089606f82090796089406f800b045e080c161caf714ce169c8c1878b0efe4f3c617422f8d8a080c53d8af9045e0b0a179c213186908be2d38f73045d0b0e00585a705ca460c3c5877f05861a22172c9dd13b21ddc4e542c395f61ddc559422581be08dc112428d81362272112c20916da080c112800b0d8a2a341fa8b2d023e08d6a1093cb0d9e1b02112ca7b16f5047e4f88a530841037e06f8407079608dc08f8b770bfe1034066831317c5047e06f8ce081db2dec59685e71519037e11a828d079608dc06f811f044a0b0c213857b0802169c2dd831305ca03b45f4835715450b962d385bb10421d04189840105ca2c0c1d38cc285cb16ec4108741102e0fa478e87b281db0eac1968a27045202843d082e501d90b0e16191a6844b289c1798225084d0bce2bd888325520b0e18985a70af616ec18788170efe1004a0580f715662e3c3bd884c823f10dc100857b11064aa206fc235051a0f2c06f843905e60f2c3069643058610042d385bb0cde205c57b811f1a090bce51382f3044a18361878c2e85e70c5c18782f28873080418b8a6686ab29942108a60851b037c14681af2bb208d41e584390c1a0d540d78ce68c1b06bcaec84ed0802334c4b68adb099f0fd430c4439835e57641008cd511062962146c0df079608d4146843928de169c26783558e2a10042d381c72816588c2dd88170efe2b941fa835506b220f2267cccd04262b6a21cc28d28de335421c84cf19cd14be06c8372899f1004a0580f7048510e62d385bb102e1dfc14544378402109a20aca130eee2942146d46f04023dcc52c4235846e0f2c21b8235114e10e420a828c86af0fa440b882106ae448220ac3e907f62a3411184cf062610541c79121102e16fc26989d710c22d92267c7c90f9a133cadc443981be08dc5b6422385660e3c111423596f62294513828d044b1a141128234886f08dc5ae4355a0be21543fd86cf07ea15ec1aa84210872440a1efc77f226234dc977927281bf037c21b83cb07be101c29785ff8402343c20085a705b60c3c1c78aff044630e2297c4070e6653ec36f86d92ab20364216813509950f7e06f8ce0833f067c35a40df886e0f2c1ef843d01be289c36285ff15f2169c2dd830f102e2acc61f93931869037e21e8401039213dc06f852f0a670c5c42443df879610dc2d783df087a1004b2a852f8b5e14bc377443d892216bc38b87330d06166caac965d29f6036429980550db210f403a80af006110de11b83cb086e101c5ab8313061e2c543c98b28886f1b1421b43df87be1832390c57d0afe2a2a21bca27086e17fe213802305db15041764437886e0a361878b2c81bf037c146871901ea19fc21644378bfe2d6c4538a7f115210dc39048a987ea2d549d98420914f0804452c00b144117fe5ae8a2729f61b6436f85ff00162c72450c57f0af22a1243dc57d0af22dc2390c0030a7118662d39623281616ec30c8816899313842d780a30906111433d84998932040c26442ed81464b14241810502060bb227cc2290142181471c84f88d8b13dc1efc3df0a7103be02a80ef0166129230cc77f107909be1fe857f0b4e1804ae482b32c46205c03483990efe09ba1e5c2cd188d0c9e10484268447088c3b242ed888600c2166c2ed04121b1417683b50afa0b3421387d5102e080c30c42cd846e1b141768b39076a228410182cd154a0fd4506816b0b4e15f42dd8815102e44b43bf91311bae203c390832d17de1b24ab788a4859b2ce41da887b07e6169c0e3857d0e2a16ec9e588170efe44c46eb81d70e460c9c19682cd143e0ffc1e5487b84062ce42d3857d139a16ec1018815225a21ea450c5a711422fc421083f504062a92450c5a707e61084512820327962af2176c2371672316436283e90b4e0ff4176912d0b8207ac210857d038e1c542dd82db102e0e3c1cc877f22620d6441e95f50d922b140b1935f189d20f6034883d03a91b1611b88a1167231c410182090c461ce445485a70b76205489686c50806109c80e8c4e914b169c4f293cb17e640745f548a1846e229c59c88a118e1004e01e80129143316445088a504f21c4c45448a58af215ec2a78201080e14944558c5f28822292455c713016a312a450cc5907fa))) (q (ReplayFast.packedGroup 6 0x417c50b40e98602169c4f54083806e09cc0b580e904e6004401b811901060d3c2d38127065630fa21dc5390845049e2d3816b076a15f42dd88172262049c202c16d0d9206f4a0641278b4e15f42dd881702d60ed49ae832d07aa101409383ff281603dca514127a2621dfc5548d371046049c403434f82320d3c58c831b16550d3e08c8721006e09cc0b5801101060ed4142834f0b4a108c29d940d0d925084546434f8b760bce40b877f0f650a1608c8b2c824f1b24303408382d6020c43289e10b4e0bcc2dd8817103644c43f5828507e61d849e5816d0e462b6c54b86c90cd240c40938ad9097e193426c8476850b169c2dd881722621dfc276833b122a2aac267841710460ffc60a86c92c320eac303427380220a141018ce704e6169c2be85bb102e44c440a912d006e0a141a78011183e05b4364843b144e06ec1a7816326ba4e943dd83cd009a10a4a51443b8e020d7680e8cac869f058c19683ab26b90cae9e58b02850b09cc2d3828515f216ec40b877f0d110be620a935c85e72b8c9e58c1c850b09cc2d38af90b76205c8988011006e0a1417983b51a9e2be41ff940b01ee0d9420283d529450bce1da85a715f216ec40b9131052a4f2c0b686c905820cb428d82ef86ba000420a42c18d9e2b4214ac5a705e50a1614293cb02da1b3c56e4285982e417c5554273802204640c0828504e6080c9d9428584062d6a139c119040608be5aa87771645060601b8181084604644f083b5080a06f40d381b126ba0f541968331295e08fc18191570a61060608c887b0b4a16ec40b877f023221ec3d94107904605b453c40e9a4a606f40dd9487281a1b8c0248566802303a40c08163006e004408381bd037610442da83a30e7a427a008c0112b920e3c07b935d079a0f5419694a28303104408c91a681d3104407441578c4a587c59240118b4e16ec410874104e60044609408589ae050a028c22f16d900de02883b5075606fc01b808502ae06bc0c08cad07fe0a12144c43d28dd0a1666e8a590af2502c06c82888303046402883ab02ae0e3c2298b990b4e041c33783e5171d055e02883b501d304644f0408580a20ed408c8037035206fc1d5838f080e1bfc0ab89e1010a03a42fb8cac82af0364404410987fe05f4292854f2c4503a607483fd0b4a05f4b1183c70af20f9418f8a1681d30c7c18c8a10810b02145d98537178902162d2810707fa588c337817d021100de02883b50b6a046410780370e7a03a40d481bf075640640428e351c0e0a12042c6ff0846445c28f90ea806f0464028838f06760ed41d580e902ae14742da873d041e07440d981a9037e3ae47b18ff92032018c09f803702a61dc40428181280e16bc14a85772ba65094195923e852b0ffc2da873d04e6502c52c8289824a3d8a0abc42302ae15f42bc8d0a84e7169c1fe95c10cdd086e0be83c682af16944f085bb102a205c8969131203a055c6538cab052a301a0abc3fd05b61fca074c051076a16d408c820f036606a40df83ab071e086c4eb8a0b01d2074419d8f631ff240642dd8063027e00dc40a882102a644b43a0877102ae02140c0940707fe0494a05421b80a20ed4442415782ae2ecc80e8b0c82af27849ff901d02130f945c040b3a55619042444051816616d408c9499041e058c2da81190166526410780510be6521c19880d91bfa4ea41a78287021209ca028c0b30b6a046402881632932083a028c0b30b6a046402881c302ee055c10d81af01b21e04399820f03be23ac2f98dfd2752521c36f86d9050e0f341ea82d5060619043b38487176a2c3c50080a484370b040abc717065a4dbc120821b268a055c107410f9c0e1f4c1b140b3821e02ca11fc7932555042632081090cb23cb2084c10925ce40e2084c28902124172059c0510b6a0464107816303860be48ee823f24a63dec2cc8e3507b201543f080b325e108fe08c80510b6a083c17c873d0d4216bc21d83d505de0f3435083030c82409411f86ae887716bc0b193492b8a506435e852a85f301442da8119041e058c0e182f90583150c76683cd065e0b0217cc10f065a10242da811923ba083c0b19349290e3deca8285e30dca0784ae287052afa0be48d294d6882b0cb49b7824111290b062a181a11d9a57a403f92a28527597c32e4241839e0b02028c051021f03643c040518b6a0464107810f10a6521c19883d5079a538c1208541087603649d4867d050e1ec416a83030c8201442388bd2848316d42a580d90e664ea40ef9375050d043e2da8119041e06ac0da8505021e3dec23f853b0a8e10541e68331048244e432e82d5294d090637f85b50e7a11c45e9805105260d3c383410f8b6a046410781ab036a141443a91390482005408785410cba17a4af8869f0c8250643dd83cd0605043e2da873d08461bfc087850684833b3412095ea90eb16d439e92108a0f108c05c80e90b76205c8988a0b2b6a0c745c48b810a6e2c12282c409065a00bc9b7921f04ba1b342e895050d7600041c0c1f70701105628285068603105452b4187a81657241ff818685273cb414990a0821f043c955864106020a441498f2c85170a2c66a484d8af219ac26f8ffe8f5f1ebc52748078186201a3f9ca49181e0c6c5de47b7983e0a5466e429f82ee0a7a3d9ca8d13ee4ed459647a9959e17fc60341d38afe4f240e947a1a942) (q (ReplayFast.packedGroup 6 0x1a40bc85f880a30edc11380010ba1012e00e86e102d600441db92351ba651d43dd83cd06620cbc11882d50f7d00f618e89f6805b1d845a9401d805a080408c801d009600f4016816300220edc1398115023200b400e803d009600440b183b704e60fe4af0805110f616ec18e8a5280a3104440b9131063a076a025c01d005a046410080110096142c3f8404b805a1c5c1008011044e014438085a50232007401e85bb10421d045a7804b1659089e1db832d0d8e09049b7950d006101460168201002200f400e8119021e142c028811596420c744f44051965a012c3e687fd00a1012e1f28f1c807b0074016811904062d7200ec02d0402007201bccad07fe012a00ec02d003a1c0400880370afa15e43f794250a16042465d86c70fc500de01e801d005a1c040088037022a0ff41db81632c460c740bb8505149504561fe804b82fa588a01bc02d0022080c00e87010b4e16ec40a912d100240741db8cad006e337200ec03d009600742bc831d14d90076008803d00960ff42d3802d0b765724b1180f7003a205c898831d0022043c1f286a1287a0ba43cd8796803b05dc1db81630039012e025802d03c2080c2d385bb102e44c4056c7b719cd012e0168011040609bc1448203195a0ffc1db81632c46502c0bb80f7003b1c2414b86a10e22036400e804b044d00f601e80ad0b4e03fa01ec02d00220454380803d052a15e42bd850b184d0a561fe95c92c4603dc0bb817d0be2304208ac1150af215ec21e8c26822b09bc0088c110a1630bc0168011015a572407b8709052e045414a42978b3e4ea43388296852b00b40b181df015a0ff4b11817700220edc0e180a7186a30941cc86f083c3080cb2a411f944e058ca12859d03c2035407287e1023d09ce19695c502bd047e04b81c281ff30d461f8589084102b6016803d8406307a016c119005a2cb401680ff1566169c2bf85bb10421d0440b877f102a44b414d803d183e170489488450e9205dc0a5838f052a304201ec5a70afe16ec40b877f102a44b414d851d183e57242e091291eba1d24034813f007a02b40c28779124e1d12016c11f005a0464546402d8232047c45080ff03020464016824504de02e42dd88170efe38945b6426f87561c5c20a86cd0db20cb4a8285d126de10240ca81ad070109162298b4f0e4e2db2016c1190e2e1a0c12294fb0db20b543518269087a02e42dd826f102e0cb41d5936f082a09042e8825d0efe00b40a0919b017a12ea137c29b08a60acc285909883030a6c5ae411f823e2bec08f818107fa0f942d380ff0af21804ae4866f2c46205c18c80f702ee1dfc15d838f15462bdc1cc954f0c05060607f829b15c9047e08f818101fe15fc2d385bb2b92205c07b877f1c4a0aec67f4181823e03fc1fe83f10afe169c2dd95c90cde588c40b831901ee0e3c0bb877f1f1238940a58399030209bc28e8273052b0cb420486cd005e10e41c14273857632da0c0c9070be2259208fc0ff023e0a6c66e411f81fe15fc14d85a70b76205c3bf81411f120a2c08f80bd02961a0c122859b29f603dc25d850b097a1b2436c940b085e381c24982d507fe21342b98cad19c21be4414411f85760a2a087c40904e503fe08c810f165a043c559810f186a03fc61f810f82320a54546829515f2046414f85e7021e06045b687650b4612449b9410f853e0fc414a810f0232047a14fc29502322dea14ac10f15f20a5414f82f904120fcc2d382c108422b72160c5a70b76205c89883f30e4605b438a8815225a071c1fe95c905b6170418c82cb01ee05dc3ef82e10be20d9c16042f98b4e043c14a82e4853f169c2dd88210e82205489689dd04122b8c1f295c90b820c6407b8177154217c478e8ad4852b2be42d385bb102e44c43bf83f1052a1da4391429595f20a5414f85a70b760fc440a912d2b92170418c80f702ee0ba466185f117d10ba62f28820853f08246734295821e29d20c0c81722620fcc391877f0ed1043e08e810f0302169c9e58af90b76205c58183570d9e2bea139c25109a108d644a835a83030a54087414d8b4e16ec40b81c70e2a0fd42108359099d043e08c8a8d0232043c02dcaf9164e016c42c87510f65043e11a8b7a80b729e482f8b2a806f0cb40af829f1b71004601b80110e2e043c0a681630be606ec9a283cd07aa528c025805a829b004408c829b234d049e420866b155d043e19683ab05f1020e29c80831d6102fe2be857f1561020e2d7809f013210a425786ef01e1004600880370232020c05f81630406295c4f58a1301d215f42d385bb037a06ec40b879f281902fe0418011006e046419d89f9021e13b40b581270b4e16ec40b877f029a0ed49ae832d0302225c50d89dd14920c9c2ff83ff017e031cb11940b02f2001ca724181867605ac1da935d065a27e42d385bb102e44c4276840513f2272c508886b07fe133a0a6c9f90b4e16ec40b91310efe13b419d89d314ae21f43d78823099e1b241ff8607075628fa093c16b13f227d44e389e313d6179c1da89ef26ba0f640838817108210ea083d1310c0e1b24083410f810627e4008803702320ba407483b50302169c17285bb102e1dfc193810f112e286c53585ff018e05340a5935d065a29241ff96230c4e502a087c5a705ca27e43bf8327017a44c41fa8d7b24e6052c334810f024e0f0425d8354824f) (ReplayFast.packedGroup 6 0x13b4034830f15ca13f40808f8902822604009406988020cec55984fd020207540eb89230025012e3c4942280570cec101802d00220b340158209017e0c444fc402b84120cec00880df059a1004b118177003a080c01684ed0a3a012c598802b0fb21442025c4012c4605f47b98a49013621e4267402d805a0cec00e80830402012c05a8011059a037c28e857f01760c3c0848aa8805b0cec00e80830402012c05a8011059a100427680df0b4a1474a0585bb2c4603ec40a881702fa44b43bf802d061e2b3c3d48141018e01a2016c01d0106080405a802d1551020e00e804b0676004406f82cd01060c3c08480b5062228fa041c01d00960cec05a801101be147416680cb021202d418b8a108097188c00ec33b0022037c2d28237003a036402580ad0172020c1008b1c81730cec008823701be169400e80d90096080c056ca8514f21ddc545404b81b2012c056820115f102b602580b90676004416680d9003a037c2d285bb102e44c41008107061e02b2083cab1155e355c555404b8172036419d8011059a012c299965480970cec00882cd009602e6104833b01b2104405c81e115f1036600e833b002208dc16680d9020e043c100963314fd043e08380d90676004411b8a20820f0cec008823701b200748b240d98676004400e810704020364166810f061e2b92087c01d020e0804559410781b20cec00882cd020e15e4087830f06222942087c1070af2036419d8011059a285c18b8c16820f0cec00882cd01b2012e7b991270676004402582cc81b3082406c40edac4605f456b40d98406036453d885081b30cec05cc011059a00741018f7313bd026e20096231ee605f44e84083845e2d6a00ec33b002208dc00e82cd01060c3c04d8b5c81070cec02dc011046e2cb200ec05b067600441668083003a15fc06f8841102e44c418782090159026e104801c8107016c19d8011059a00742bf81d101be210440b877f02820c3c05e82092ab20a2a02dc33b00220b34200801d0afe074406f81272816205c07b877f0412307c7ae8313017a04f40508412805b0cec00880df059a10042bf962302fa304200ec1d10676004406f85a5046e00b400e805b07e24f2c4f8842113e9016e19d8011046e016a00ec02d0afe0cec00880df0b4a0b34200801d065a0eac041809b1082588c40b81770efe3e24187814b06960c0204dc7832845020e2bf81d1024e3dcc40b8a172726286a00ec4010afe00744209623102e05f48988a4920be2912016c57f03a20cec00880df046e00b419d8011059a020c00e92a881070cec00882cd03a229ec21b82c280973dcc50e402d85e6210200ec57f1ee50046041811900220804546801d002203b404d80d90756043c025857f040200b40418119023e179c0ab80b9020e472a0abc3191621047e18c8b1881db00b4041811901da2d3c2bf83a70f9a1ff405c85ba81db0074270853b009600b42bf8011010604645a783a70f922dec2ae862880970464041802d003a02d40d7804b0e260912025cb2918b62c842d28832802300440168083023200f2008c02d0822047c20385a501da012c0088083003a05ac08c8b2b14f215f41f4805118b6155c590411f82ae004400e802d0096138429d83b7082205ac2da859924a648c408f917b0dc61b6c16a873d2a29055e08c802d0b6a351a076c02d082204648d4402d8106007408c802d041208045918a7f0afe06045ad85e716a603b45ab87d507be205a076c59516b615fc29d84e1276618a48e5402d810645a4016804b084615fc0e880830232021617987d4805b007407686c5023200740418179035e021410189eb16b64ecc01640859516271c5418157010905e653c8203164503b600e86c503a200740d78083023203b45b6410f81060a1204dc10f0135020e3368082822b213c42c912d0ea204520aac77f020102ee567810915bd01a60f581e900d204fc0aa87710e7e256c0be89748137289c29d816b065a0eac204936f032a20a40d6940d03861bdc371813b013604e410f803b00620c1c33180ba822b07a4080d12d0e2a071c0f58215107903661db832d04a21b1c9b795a30062040415f8d7e8197301c0848c188107012c00e816b0022020c02880cb0e0203643ea857d0af616fc0848cb514921d8c26c8cae81b303641fe808301961c0400e816b002201441db804b0b4e205440b912d226240740f580f70dfe48140f983cd26921b24afa8c0f063a292206cc08301961c0400e816b00220144101804b01b203d42a7857d0a4a32aa07ac7d50e01036604180cb0e0200740b5801100a2080c40a912d06b9032e00e808324a605ac0088051076e14ec2708e352462047c02a92150e1228bc919408380964ccc02580830846032c3ea4083823216d4107804b2666032c2d385bd00220edc3c08a27003a1a8406c80f50105032e08a804b102a205c896877f2262032c211901d009605e4025801d0d1205b43648b3115ae4f3c52540cb902e1dfc08a804b019605e62be868881970074270853b102e44c43bf804b02d61a24402816d0d92032c53393cf15ed045602580bf0b4e16ec00883b70096169c40a912d022a108c0bc832d08120944363936f0706568c0188177057e55340f34179a03a304208ac04b00220cec00e810f187e13b460888170efe205489685a707fe07a40f589271566))))) (q (q (q (ReplayFast.packedGroup 6 0xc744f740ff8b4a07fa07ac31d146903961fe85a707ca07fa06ac31d004a004405c840701aa05b4533857b0fa9035601589f6804b03fc60f80690392039427b8011005603fc9d9802501aa59542dd40e5802201a405c80ff14b2009406a869701ca1d8c664857d01e9039600880b901fe009406a84072caa1f5206ac817226232149c78ce6804b00ac03480b901fe29649d980250c0233743b18697199500960158069017203fc52c81412766205489691830392316406a84f7002201a405c80ff005629640a093b3102a44b48c18c5901aa53ec341859d0392124401282fd0882596206ac729080e0424656816902ca026c2f980e501aa0c6c0c88bcb076214041584169880e53ec36486830b3a3374325884c828300ac5ae80ff80d205a407f816f02821d8c34b8c2482df05a405c8a1c81ff05a40158b2d0b4e03fc0b48141005602e459683fd0b4e01a40e4816f0f8e44b40f580f706ea16bc203866b186905be2d3882f002218045ff4025892200920a0c169005620843a08b2d02d20ff40a04169807a02e40088169063a169c0b6876482d30c7403481c902e213dc01e83fd017200440b4912d007a169c1fe81eb01ee02e420385c102ee4074034817102ca29d452585f301360394954816f05d6096c0c0826329f64a541c64181a75219dc2664171807a02e4008816d14da169c300416d90421d040b641698f8e05a20b6c3fd02d3207451e4119874a19aa01ec0b9005600f205cc20100d300ac8d381190afe02e403480f7021605a405c802b16b905ae0418cdc82d3502c0adc40118b1055e0818105044a05a421f854709ca45fa08ccae5017300ac2da820f00d202e42d380f707fa07ac89687c7021604640a0c81d023d04661fe830f103a0f2a07ec02b165902e608c810b00d1026e0c4815a80d300ac2da820f00d2026c572857f00564ecc9e4828a813700ac03493b3013602e43628c1f0afe16ec40b877f028202f4aac808599ce021467040b995ca01a6520802b066e055c2d38069017203f20abca41023300ac3ee410f963e2cfc2f38b44817302e4008830f180903f62d3802b066e0f2c05cc39f056502b629d84c88137026c05685a710c602e400885bb102e1dfc89880fd18fa2b7460b83ed0fae043c05e83c3178a48bc11087690e4641543418cda81fb026c05685a710c616ec40b877f15ca54e4008809b190902b60158011023229fa04dc0b9013602b407e811f07ce15fc093c3fd0b4e07fa08fc011180903f605680fd07ce15fc1fe85a7038e004415996230b760e3c0bb8815102e1dfc0ea81d702960cf419f82c903860b84050823d1bdd03f6056801107ce15fc1fe85a70566588c2dd8319071e05dc40b877f03aa052c0e180a1176102b657d85a70c0202b4065c3fd0195026e01580fd0135046659d808316a9043e71285ff199a054463d40cb90421d0440e40b98056004405c8863276616ec40b877f0a3102e606580fd0b4e02e406580fd0202041e2bc8afa82030ff42d3881081fb00ac06c808316e503660158a8c819700ac04d85a7015a15fc06540b98afe16ec40b877f0171032e2dd88170efe032a05cc0b90fad032e7ae80b9817a06f409e40ad80222b3204dc011168d00ae0fd802b013607e40b88406813707d404d406d8b4a01b4673409b83f202b404d80b9018f287426b8c2e8173026c05680b909ae0c748b340b983f202b405c801114ce28f40fd8a591c4a0c3c3bf8a2d0f92504c4138a4a817307e4056809b10e6277a04dc0b9013602b42d281f9017715fc0088a1d185e30143b585bc81732acc04dc5a5017207ec0fc809b13bd02e69e3857f015a07e42de88170efe487205acc3f0f4a3092056c02b039616cc3e5409b863a2b92042c3df0d5901162a38044805707d40154083aa721dfc40b81dd0955016e1d28ab0803b1b4c00e402b805607ec02d809b19b9016ea24805b0056021404181fb182e4f5c9e5409b986a0c3c63340858056020c18e8c34810700ac0fc8a6c80b700ac02d81fb15b9016e01581f90f1a2762015c1f90056016c04181fb1095020ea24801101061dfc40b866b0fb5016e0fc805b1aea1a2a02dc02b03f2104402d80110cd6205c3bf8083aa7228f46d88c04805707e4015808303f62adc4e94083805607e42088ab717d901a6559830f158900ae0fc81fb0056016ea248406805b0ec49cd402b83f607e4008866b10421d04a098ab3159a2b94413831d13a100761ca958c8027136426989ee80230cec00882370026016c016833b002208dc01580130e42007406f82cd0faa205c3bf830f00d22d6c53f95e307be2d4a034c2090676004406f82370056004c39080848057004c19d8011046e016c015857b0afe0074009833b002208dc3898a8280570cec0098011046e00ac02dc20104062882015c02d0676004c0088237059a00ac1878b5c805b0cec009805a80570cec00882370026037c2d285bb102e1dfc10487b2802700ac016833b00220b34009857d00d20804041830f0622295a041ca1b062e3072034c013005600b419d8011059a219418780be802700ac016833b00220b34200801d01be16947b985bb2c46205c0be913100260804034830f14ae28fc3ac816c80d328445098a1b0f822cc2009c33b0022037c2d285bb102e1dfc16684012c4605ec40a940b01fa03ec015802d003a) (ReplayFast.packedGroup 6 0x94034808f0196080c2d389df0ec22bda065c05b006e023c1f985470afa0adc42c87fd00d21c743ea80fc811f00941018b0300cf00dc012805b0e7217d2031caf706ee2b1201bc0130b4e01a403180372796297a01bc01300c601a400880370b4e1e442bf8a3d0e9a453201bc0130b4e018c3c88069006e019c53a40378026169c031879100d229d400985a700c61e442bf8069004a016c01580110e7229ec2cb87310d9200dc06585bb1406039440c406380c615f400985a7004a080c00885bb102e44c43e88acc80c701a401282030056018c4ea8aeb14f603c4573857b01d1018e012820300c62c0c033c0250772016c008873914f6165c39891750dae0a1c32993a3075a1ad2031c02500d2080c033806313b9019e034802504060044033808f06362a4a047c06709b2016c2cb80250e721cc4364820314f603c400985bf0286205440c912d0e9e19840478a9080cf009439c80111fc2080c4e789c900ce0502031c31b15410086b3a9044802701a4009802100c60094101802b0e42036408787d110b21d449e789f6821f00840158b7a81b3009410180d880c7009402d82030056004453e8b450f4a043a010c05b0026151c01280110e72165c39891750dae0a1c32880630772029c01082b480c701a4012805b040600ac53d962101e21ce40b4859700224de47c282211635004e0158b65002200ac012820300d22d1c009872100c62dea009c02500d2080c015873914f603c4b1080131f5d018e3e88859004a080c01587210ea21ff403185ba81fb1b1421140e58e9e023a031c54d0f65016e0318c3500c60094072811f0406169c00880fd0c02020c02d411f804a080c0128a7b00d203942bc806301e2053c041811f0286272a0a7c0250022283c0a18f730795031e26b93c481772acc06380ba823f169c2bc85bb102e1dfca9c89cb1ee62a9207ec5a71806084c55340ef87da0592072c025040600ac0318011163e020c53c408f8742579a031c0250406018c012802b00222dcc04780e515f64f3c3c3885b192e453468540e594f6169c57d93c709ae33fa047c06914da018e012820300c6039407783eb01fa385c42c8751279e023c06c40fd80c603940778083160503be015801101de0fcc0478a7d0d9e5082077c011168a169c44f40e581fa018e012820300d2018c072811f07d6009453d80f10e7215e40b28f7302862aec2b880ee82871ce4a4c81bf03761cb2072c06300d2047c1f5816c80cf06fc072406380d2019c08f802514f603c439c845f0af200ac0a1961f1b1636343698fbb0a82020c54188a3150e06d40df81ab037a169426f884d1eea3e647bc8ef724c210cc0a783a100c6123c3a5414380d2019c08f802514f603c439c802b138e58747dd85270a8229ba08fc02514f603c439c8579005600440b485a7023e4f2c7b98ac702860f2a0b4c0f10022279cb0f8b3f01df135c7d740e593923f840724067804a080c015801101de05a40b7938100ce169c9e5842115d505be0b480ef0af2136410380d90b4e05bc3958b0282df00443bb889e82d303bc07ec0690056004407e83f102d2169c0b28421147505a604189e681fb00ac4e385a705c903be2bc8069004a00ac00880ef01fa29ec07880e92796081c2d3887681d329ec39c8a8115ce03a40a1c0c5293206fc7dd40fd8af227544f68a3307e2050a077c0250af201a4015873914f603c40b480ef09b2081c0b784d90af2169c2db8817040e00445668af70da6031407e416fac3e220454140ef804a29ec0158011023e0fac077816d82ca277a0b4ca7b0e72148a0b2c5790287054401e414184420e8481c40ef938e58744f7815101dd047e06589ce81d32ae4254875481cb088482d40cb93ce00dc51a40b981720b4c7bf40b984964152036d085213613bc7f540698412009202bc07d016500f62d3869b0b7500de2d3857b0819009601e8c1f00d200dc0b2801101ca15ec06580c509ae16fc40b87ed004a14ec9188e35036e10bc253848d09490096072857b019603a444184d7018a050c01b80b9007a00940348011080e042402b806d1905015e02b8cad18b203540b285f30762094413a9247055503a6015803d16b9032e05c803d14b100de01e802528de02e4015801101ca00dc06580e90dd203e406284d7028616fc5ad8cdb102e220c898936718ae0c6c2188bc91992029c3b785411ebe04940c340cb81ca00440158069007a02e4012946f006e077c9d980cb0a82296418d87030901032e2dd88170196337426b80c5190a1b4c9b38431199503f6218936681971fe45188a51149a1b4c26984310b02143c9b34037807a0094a37802b0172039400880cb16ba2964441803718b21dbc06ac31b1795032ea3780cb0b76205c3fc84071996337406a8c8481cb00f40128cd481ab1b4c33240cb8b4a169c5ab4037806e338201ec0e501aa169c2bd803d019616ea07ac57b07fa03fa01ec03d023d039601e8025185d035607e803d807a03542bd80b90022039418e8a3c81df15ec269843101de205c2db85530aa20bd2077c7ed0ff2155206ac0d5004a01a4015801101de05042d380b901ea48c471a922302d20c742ed8a3482d30f94647839f2a760f1a0a0c201028103be06a802500d21c5c05c80f502ca38d407785f281eb02e40b480250fde004407280f482d3009401580b90283)) (q (ReplayFast.packedGroup 6 0x10440418093084d03ee53689df019b05a4a9c406380b6018a063c1fb000d018e0418013084e1694003823700c607ec0418ae52c7633542bf80c70fad02d62d2808315ca3374b1d815103a5018e0fd8a5880b707d4003c083000e2ce405a8063000e2a340038013084e15f438e836f0faa016c0878b46816b004c2138063000e27dc5468b7b016a2db453d8180816b1a142bf85a509ae0c5c06185bd16ba205c32f87390e5e1dfc5b986c903b24d9c5a3843106e62d92031c06303a2001c18b916880c727dc003c0630026109c00383cb06de31c2003c0b50026109c03180070cc244b440a869706ee004c066857d0fa903366828cf70d0e17aa05ac013084e018c05a83cb06de28aa05ac0b500c629d400984270802277c1b7814c816b001c05a80cd0026080c00380630d7203ec1bb831719a903ee53a8a5902de157c08486c91662292a031c00700c603ec07f865f002503fe5168ac50a42316207dc01300c6001c213865f16fa10040498661225a205418b884115c9024e4ef8a59012628f2031c00700c602d2066c1550e0102d600981650406109c05a83cb18c631642bd80ad87c603fa031c0630cc244b43e38377000e004c0b2820316fa32444178cd480c7001c00981650406109c5be8a6714b228f42bd83e30159001e003806301f6033456240fb81f6001c0318af91ee503ee003806310e228b44ef8a75067610040a64063800e018c0b581550846574c7b983cb18e204646334063800e0554211884914da28b453a81190cd6100451e88172c46058c898817d1496080c36687c114b1001e2da800714f6018c10740ef8afe041a031c15b000f001c07d81530796018c0778c6682a721447b940fb800e03ec0bb83ca81f7214420080130d0a109c53689df01de588c51e817d14960674505831314b203a639c8402800f167c009842507161b242d387ef0b7620843a080071ee605c2003c5a70fde05542dd88210e821c0405a962302f6502c0e88a6d14ce296444d8a2d109a05b407480fb0866001c3b8815283030c5c5ae4179839e046a0bbca2501de27320b8c3cb01d2080c62c416f86de28f2067c3ab0482033c19685d126de221a0b6c66b09be18ca0b5d5ef002505a63bf888a82cb1ae4009415b8c72004a0aac00b002500d62be8034829f109c009410f821e205a0a6c57d0299051e05e944a82871f849c680308283042c10c411f802a461a07ec6f3195903662f58aec8147028c17640cd8796319cab68c70810719b404140ad87f603fa051c01901bd024e1f6857f01fd020e104809301b202d408f8083014615fc0a68ce681470334049811f010602d405180d90e760e8c2bf8013029a32844308be88107047c04980b501b20334051808301fa337467380ad06de338208fc093016a033400980a30d0a047c2978c850796036404980cd0afe0504a05962301ee05dc4478c9a828303642bf80130faa502cb118817104203dc0bb877f0e82050a08fc093016a03640668013014603f40b586850b2e07141c586dd06da10b4a5840fd873e1cea049c2090126036400980fd03f2016a07ec093019a036404181f901fa02b45b940fd96ba0fb42bf8337107203fc5ba40938412004c06680a3012607e42978b46812703340fc8b5d0026024c0fc80d901060fb434280a30afe0e7c19b826501fe02f417380fd015a2dda07ed12328ce2dba076c1550f9100d62d28034819b19b410480ed01b215fc06681f919962d9467b83370bb60532066c0ed01b2004c0fc8ccb16ca0cdc2d380fd191203340f18bd281fb169c1f38083073e33bcaeb859701ee06941c540ed8cda082408f80ed002607e406c857f00b6169c05a940b029a16ec07b8ce7102e0f9c159877f03ae0e8c05e83c317d1016e5a380fd0b4a016a08fc0ed0026008c0fc80d90afe047c2d385bb102e20848988741229a03a467340ed82820f2c009868503f203642bf80ed0b4e02d4b11940b0b7605dc07b881710421dfc3a08143048632120a1c3e727fe0c4c7ae83a7071e02f417183c3027a0f541e78bbf012a00e2076c0ed002505060098685004607e406c857f0026047c2d380b50b76502c40b882101ee1dfc3a087d701d202f466a82e7027a46440de806a823f2d745b681e501d1043e1da912081fb2d745bd8b47066e088a076cb5d168e0c4c0668b1a81d30cdc40e40d984020824572801301b215ec2be80e880471a1c8d0802281d32bdc0498b0281b319b400981f9151a04041fe83cb159a016c08480ed01b20eac196831316062a8ca19855e81cb0eac06d40e3807a209206fc4e90cf5036656b831309f22a8a067c3ab0829032e2049396817f160c27a40bb9aea038a015c5b3005501460b18050816b0ff40ad408f820a4b12034c1cd1019019e1e58c4280b70cec06f4045828e0ce201ec0cf112100de2d783428057072c1e2402589ae4f1420b4013802601a40128037040600ac59685a7017500de01b8045007a016c00980b4808b01a402d845f0006011401b843a808b00f4012805b0026210440b8a7b07be30fa01ec013004a080c208802b002205e455385a7006e02fc558874d271d00de53d80248027004c2d3808f2796019c01b8069011e29d42f38a66806f01a4009808f07e215fc02d8037004a080c0088a7b008a19fc065814b0079032e2a39031252e138c373408f8026) (q (ReplayFast.packedGroup 6 0x4c440204083862e0e7c0334061873a04a40988ef88083001c020405b800e28e41cf8a548083295450c830f145100a61018028806700cc5ee86d1175500ce36786d3175d00a6102800700521cf402d82b900121c04315806100821a84abf80831a0e1ba485283bb10621c440a183cd00660c0a041c4e11bbe19ec1de402980b618dc00487010bae0ae431587f50d0a531c350952f04be188438880290dd61afc0a14063862e034a02dc00b01a600ae003943a805308741de4009840607d40038029040a05740038029040a016c063802b001229544f9806307fa0cb402883ab1ef6281c42b8a688057001c02d8029040a002415c81f5005602b40634063800e029452a405b805208140b1833b00121c7438b81f50be6018c02d8083065a014469d4083800e00a4102871d03ea021438b805b14320f94049405b80520814042833b0012072489e805b010500a6102802881f71b0c34f86fa81b316b42ba4029805203640fa8203000e31d45a1817d0b521bcc640957f077d03660038029040632040038029147203648df402984060024014806101eb034c005831d01df001c61e402980521b4400380d300520fbc0fa937d073e3e5c2c38d0281b3010400440d3800e3392066c2512aa100a60fa8007001600a4a298ce48053001c00481c9057234445bc87f50d0a531c40985c92a5e08b40698029198102fe6ab91cd017d031e0038798816b001c64f40ad80d20574052c00707d2024e4f98a470b520e6410d4085800e0572041c00702c627cc5388a4714d20b5c2f983990de60dc43c24069800e1e72031c00714aa0574640405b80b6001c0ae89f30a6e291a02dc00718ea14dc5a1401d8b061582009c0072a49002610280090023001c6374009840a002418b800b800e29ca004c007040a080c6724007800e002c00891850016020c00880070012016a005c08300d2001c00982a5001600740318ca080d3002c0038013003a28f46428521230a2d1a005c01d00162b3200ec0830039018e003842709e6210200ec007003a004c03180690afe0fb442088170efe2a243eb80bd000e454c0058a750d0e1bd2034c06300160dbc581401d803a001c009857f00c6210440b877f0fae02f4409401d803a002c4ef8063010a20544108069225a1d0456b8827203a2b940fd8a8c810b018c2d28013001616ec34b86750d1e0362034c0690026002c4ef800b000e0c7c551883f2af6071416a40698026002c32f8ae4803b00740348063019a0dbc685406980162bec581811900c5016e00591a6803b053c00580ef0b4a16ec40b877f003a016c003801305721a3c034912b0fad01a6009800b01de16942dd88210e82001c089882f151900760348063001603bc2d280850b76205440b8819225a1dfc3a7901d0a3200740fd8b7280d3016c03180070a3a004c15c914f0d1e4f54a97871f252a126c375405b80160554428805b084616942dd88170efe002c25b8119020d016e0058851000e004c03185a501f616ec410874100b602d441380851026531c029831f2412106c034408580162b5c0668cbc80d3002c55180cd17bd016e00982a5000d00d6248927e805707240b183ab0ba2000438240258d921dea005c025000e004c0fa806300162db40b294410c6e2dcc5a3811916f5002e01280630b4a001c00981f50572002c2bd84d70b7a205c898820316ba00ac5bd881f0cd200d45a38d65105900d601a806280570094003801303ea018c2bd85a50016135c2de820316ba20843a081c90b3e531c1c588130c42034c18f802916362d3c3fb8827168d0096003801300c2002c015857b0026018c00388030fde04cc0128109196d009601280128057001c00982b900c60474015805b008201a4042817d014a135c758831f192221845ec4085998631dc1f481490e4619a418f8d65177d01a6080802a80830724020405b8056018c02d8109000e0724009881301a6531c2cf838b0c4200a463b87f7063e2efa02dc3fd015900a615c84090ebe0b54014402b80260724003802b008318ac35080288057018c1018cd5195a135c39a4029857210243af915f04ba01041a082de804b18ac2cf82b903921024034875f0052058416a825b022e0c2a005c083004a002c1018007002607d415c8063039228f453a8a590056058c2af83d900024c7a005c20300b6002a012c083004a1c5c0e480070026018c15c81f50057001c51e89f70e0a04245254025810600ac19d800702aa004c350859f0d0a0e2c0e28133057200941b6952f0dfe194c12a864880b705543808a5903ea05941f18a6701ea27da015c0830406002a012c68507160ae4abd952e801729b452c81f50af20f8c09389f6800f018c06385a5012603fc042805b000e16cc00581cb18e22b14009857d004a00ac63140ff8126001c02d80130792002c13c84c118b1024e041800b14590216031805b0016001c11b8c67019a2b12031c083029d00ae34384490bd61e8ca7580030055002e00381fb000e08dc02d800b07f60c5c04180130126109a005c007046e03fc0418013084e046400580630e3a016c572808519b9024e19d8092820f020c38e8155084616942be8cff10e2009457d40ff80b6018c00382370676004c041842701fe10441fd8317012503fe00381fb0026001c1e48ce680c7016c00382370676004c031831707f6) (ReplayFast.packedGroup 6 0x5c2092c0ef063605ea083c203020d01860ae822d023a29ec0c0822d02ba01040308a7b285d018653d811d07920292020c15d045a010403081f5023a0f242d994f50ddd0186116811d02ba010453d816280830714116811d00c20edc1dc8040818b05a418881fe80c308b40ae81c5046a080c03080c5023a03c404294990e723e64092831103b60e540f240c5823a0312030c22d02ba071411a80850e7210741e794990406047432f86350d0a1b54171855b0ab2555c3869217010a050c030412584460e54033406180c204940de808b00264272092c1251e5901867e9801300c2022e0de808a846b04740b141c5845a04740fd802b080e00240e2812703f6096c08e803f0d960582118c0a72ab508b60ae81e78036002a0eac1e1063a079207ac21d063a076a052c0f50149031606180c503a9058e042804080d307a403481a5045a08c42ca816303cd08ce015820e846302140bc416387ea0214407953d03c10566b17815902c63d02113c5e10855085e2c8801a830f1c7401940d98b1e124406c4181810a041a062c0c5044e03240c040c5818a03040c341f9a35a59b20fbc6530c3907ce2e5946883d71cf4131936c83bb1c7413193ee839b019c18b81e08187030c0628ab2805707f401581c483971bb410941c583f6034a015c1f90016512401541b783f2002a0cec085001506360f081a5043a1bb410a41898e7a031a0bed56510dd05e60f081a5042a55b40f4416fa362173c227416d849608b411e831302dd059e1d485fa82c7119c7ad415988e6183209bd06f20fa147c8024091826e1d7404884da82af1bcc5df413da10e42442508f94826f1d7409b846f08c23d0a09bcf3508d242b208bc3ab1d05043602a8ffc821703f46704105865a0bbc9af40e58b1e144c70d40e3839605e2070c58f25bd037611981f707b6001433491e4815b15a42b781cf0fc214b2041c3d900020d6a02dc3150636004415280ee80a354d40e94041815a083a01fc0d3007e09541cc8085048100fe069803f015a016c10b838f041e0374041403f81a60cb404283a302de038401f80510081038604280d3074605bc196838f03024774107840b1aee33ec12c823d061e07741149321287e1744364826902964fbc0b640dd881209440c695952a9e098419a810d26f61f0c16a406980d2041a051c1e703a6179c0d2408984fa177a01ec6150c361ada011c20901a6006c0ae81f90266008c10080a3024e00f4044801101ba086c196831302f60284114860504ae08d206ec3a722421f22044c0a30046042c3ff887f04860374072405d8112115ca034023841219b41008023022e0eac1c781f9076e017407080e30626088a071c0e3062605a2071c0e3062608c2071c4fb062605aa070c16503d608740f9817d0de609243dc878f203901760e68171038a06dc44681ae804706a40df80230b5e26ec296946909d2139c07182390859008e0d481bf036606ec10482010046017407f82e7026e26ea02ec4890036017439e86b680bb006c334805d017a18c40f681630e4a067202ec5af007a530c68d938b006201749878b508047008c051c2010412045a011c285007a038409e802302ae0824082810b02b20d440fc801b08861104284803102ce0a24a0c803d01c204f40828023088600c400d815902ae14240fc835102160824220816705120a2c0c4835f0146034c44986bb0486004c39e90a6851759ccb014289875606a4b01855b2312103c2ea416786c20d6c0d486e509d6580a09ec13d034e0a34905960282b300f40b38159051a038c09e428581c21a1c25d427988fa013c9614007800e501210bc007042d09d600382bc84e7001c194401b800e006a137c0070c5d098e0038d0684bf001c3b6425d800e0e4a12dc0072ac10956003957e8497001c8514245800e0b12121c007282909060038a46847b001c5144237800e2fd2118c007166d08be0038c6c845b001c52a4227800e298a112c00709b9088e0038c4c8443001c569421f800e31d210ec0071951086e0038cc08433001c65c4215800e3362109c00718c9081e0038d0883ff001c61b41f3800e337a0f7c0071a1907ae0038b5883d3001c67141e7800e33420f2c0071801078e0038c9483c3001c64041df800e32720eec0071431076e0038c0c83b3001c61d41d5800e30aa0e9c007183507460038c30839b001c5f041c9800e2eb20e3c007171507160038b16836f001c5dd41af800e2f1a0d6c00717c906960038ae0833b001c5744187800e2bca0c0c00713b505ee0038be682ef001c5ed4171800e2a7a0b7c007140d05b60038a7082d7001c5604169800e31a20b2c00718a9058e0038cf282c3001c681415d800e34420adc00719e9055606b869d28d1054e3409592826b02bc09a956482a31ad435984970d21053e8d880590ba5053638c871b007505260a48a8f018a2a6a0a4c0c101862e1a0a1c00719820e5464f4133800e2de2093c0071601045e08b80d28233001c1628838822f082c0fc8007003602d4580800726fa20e46884113abbe03b61fe858b07ce21141e380ed0f8d043e3e38844821304245a086cf16890426368841e820304040f74107840a02b2080c6c91016382c88640ff8d4a51a207ac007260d031e00386e906f902b601480f4814b001c60d933d14a9024e003821719020e845e34041800e)))) (q (q (ReplayFast.packedGroup 6 0x20400e85c3037e00bc29f85450dfe02dc02880bb020a4cbc1d982ab00aa210c03740bb817604c479d81db1e9502ee85f90dd03de3d5a05bc081001e06f400e86530cae06d40df85cb005e081429f854500524d4405b86870682113405282292869029608e84070dd208ac07b80a4816f02042e592ca814b02dc07c810908a645043c5877f02b212da017c081001e06f400e800f0102029405d8029037a003c040802f014a04742a293510dd2172c1158503076602dc07c831702b231c205bc133016e04c40f790da816f3d240ed8f54814b0ec429f80a4805f0ec429f802f017602960d5802c805f06d40b3401d8a8a06fc0e582b4801f003c04082050a8a00bc0de85cb037e06d42e38363265e04741159579016e1ec496f400f8102081429f8545005e06f40148091003a003c0df8f551e5604bc14882831de63d94aa38f12803b2ec4048811d080e0294434935117be0dec53b801d154102965e2837b152d0246052809101ea03ec3698bc481f74d4443440f5974e0c749a88b7e8123029418f831b01221b4c9a88bf881230c6c18f9351182d00be0178081823a00a40b1402f837a00a42a282050b9606fc0d581b5005e020404893d52be24d442e5811d024a03c4abc4091a48a4842040c11d13f6103c9a886e92be2491435b814306820b641e992cc805f14fc2a281bd005e03d4196808126a2090404840f5a7aa1ba49228585012100be08e89fb081200bc9ea86e9248a4a5435b8387066a0a1a017c409005e1f6449b40a580660c7c07c404b8b5a1bbc8f791ea805b012c01680fb1b71018e88681ed219500a60fe8029002207ec031402983fa00a2028c10b063a11d2014c11d033a041c0fd80a505ee00a48c280f503aa014418e83f910722aca028c051034902960fd91850149090e06681f0848350642f48292847b401c845851f213908e6106800a846f1b246248032846b013c02d4225a1ce43e40ed90c884471714855422188be193a10fc45f0449021e22f845a801f021c007421d89aa003a10dc46f001d085e236800e840f11ac00741ff88d2003a0fac467001d07be232800e83db118c00741db88c2003a0e2c473001d063e0e290e082c302ec954410588f2063a052c11d0149037e1d58104804f009c06f4125824a05820ebc61504f1041e1008106822b162c08a4037805600da0e9c14d0d2506be0e8956d156505960d78165061a074a0e3c273046e0c4c0e341cba65e02420e4c7c522ea108a0e2d0110a3e44320c8c2d10c120bc419187ad0f5609ac3a9824e831f15148d6418189d60b52096c12d24f105ce2e5957882e305c45c3831d178505c618d831f182905b60f6848b001d05a6251944682c3006c0ce415f842e16440ce415b8402002a0acc6cf0da2325a0a3c67f04fa0534acc41339e7204c485e412d826204ac7c741258e6e1cca087c48902b2003a071c13d1f16127c7c74091890a024400740cf8862003e092800f199502162c583f50d9e420426f885510b21fec3a884f103ae10bc3ad400f825a297c433800f02b60c740a3400f984a04cc0ad8b65001e038c9a88aed19120ff441c8cf6801f056c042813316ca056c0878003144e033c658800f26a233da007c3fd021e056c1d383990f92577c00741478416297a007c00f19dd050e34386b6826707f40ad412d8416056a087c15b03fa33c40928ccb16ca038c576810f111a32c2087c1251996056c1058a5f062e31740928ccb19e22d940718aed02b6082c52f831f17a60ec4087839f19120cb412886c702be36e49b795a3034e037401893e9057e4a743bd410f99960ff418b8c5d025a44b4087412d9e0655548a04125841a056a071c20502b503362ad8562818316ac3ab40a381862bbc0608c26813707240b8837b02ed02161028aec808b01141f04081a65e05ca02dc4511f0e113a025c4090199000600082090016012c02d815c8097080c0938125016a012c104800b229a21643a887751a6e051c0b0404b841200040058315002100060bd8125040608240058085016a049c00081610eea1e1c42d8739229a0572000c20303f6082405180850406049409380b507da04b400881fb0266082400584190772050c0b4809b02da05742c580810096064412b8e3910be0e0c1c480010c7e0cd429c86fa80975324071866909ee1c8c02587c48103020441a416d8e7202120b4c0850406049439c825e82871a1cab340818322025c12b8080825b0ee415c812d1afe1b1c1288321085104b6101820901790496104819c810b01a4101811d080602f2034c209001500fe051800b007e08840fd8085043e087412d8839005100fe0058085005200fc36880b4807f02f400580290e3a1cf4042803f014601a409681250dfe004c85381bf222d04962d8818f024904b638e808504bd049692d84e10c2e112c91290a480d31c742bb860b00d102f60fd80a3824e04cc10d800b010a02d42e486ed03de081c014914d10b21d44362841702c1019e39b82fa80c3178432e4041814607a2014c15d045a04740208085024a1a1401480610e72197c152872f2b021b241e7841d071e02f40338315039209d41a3817680cf088c0e58066817b05c418a816a80c308b408e815d00820184042812500521a1412e816d1026531c15c80bd0e1a060c029812d2a5e4824360838b07ee15dc0c68265063e) (q (ReplayFast.packedGroup 6 0x15e37490cd222a3eec7fc91e709de028a028c08102d9010600d853f032a07c201cc195003614fc66240358416006a015c0b900d630ba00dc195003606ec02b802b012a028401a81b1027604e40cc828d095e4e0c1e78038806b00ac2d7833309320a32015c00b0056058a00dc051041203a429d802b032a14741b280bb036a06fc107811d0046006c07380c700820cb4ae2803480831ba40c482630126407c7b6826d00b900d6001832d007a4c4ca0c805f07a2139c01a804081d3094c074819501d6070c0a58051018f02ec093801b0412031c02f821526d207a2063c12703ba031c0bc839f03bd03ae1d583af00a2006c0f540e980a20824073c01b0e79019635486ab00ca07da05dc2010175038e04891e6813f01ac5334053813e014a06cc3ab065a036429f8195022e17441058f930712019cae240d98a7e16ac0ca930e81ab0b9c50e40c5800206da05ec127017a04640c640bd84aa07840f182452bbd02ee102819d020d02de87a90c503b6438a029c053218102b685a8f4f03de435204fc09f03b607fc79e409f9e9a086c8594089827a05a40714081810246b403f40818b1a1664119407fa19a43f410d8f62807b00f42ad81950ab214fc296403d833a08240af873d032a289c03f85590ab614d429686f90dee14ec2d0827d0c8a023c01e808880ff164c100819c80fb071c0b24011861e004203dc68d063205ea02fc19d00be0c3c18c80110d1a05ea02fc0ef00460204005405784120142029cf5903de437a028c0010015011e27f960e807f00dc06a8c1f006f0c7418f8b8e805f00a4094802d8c3243ea014cfdf1f82147c7ea400f805a0474014800f000200fc01780470a0616b437f8617015a00dc0aa84c30c861a640e9884713fd011e017803f0002003c01686ff0b56014c0238111004e20dc29e8057145e035c0d4818b0fc2068c0288277025a466c2228363208a0244259833f1fe1009e04f80270131015e37f85ab106e14f406b80550fc1014e37f807500f620dc06b4047a09a08fa017c03f001e00bc0d38046807f014c05b805f022200040168053040a003c014811d034e06a401f805104ee02ec203815700fe015c03e40bb8b5a1f84919853d2582131c273844705a9017e0298001001e00a4016811d0176017c01b9233019a069c95d40bb80a602de0d3802e80ff3bd47ab812b1f59014e08e8001005a1dcc203800f00a604a403f90fa80a70474000802d0ee6101c03f800f1fbe43ec029812f1f7101fe0ab831f01f9014e0298057815e0004102800f005200b408e805701d6387c343807f2472046c052c075021d015e000800f1c3e081408e80e7053a1aac0724053800200b408e80a5080e081400781352412015c0298f0f02ae02dc09890fa816f003c7b040a58ee60002028c0510001026e21480d9030217b2028c02d001e014470f848900ff1aa42f640518252003c000820500a201fc04d81351fa1026e028800f025e3e4203fc001040a003c014802d023a00bc096807d83061c3490480af00aa05f429e81a080a3014418f839b195901465e58399177d011e4dd86fe807f069c03f80b2805b01f400e8001001e00a4016803f00a208740234061853201841b64047808e047403194b90d42026c2f6817080a300b401f8047037601f40008205001e00a408e8051092a3e9c0cd94b9231e1a8404d814880c7535496d4051823a013c6fb943910b900fe03e800f2cd100b6007810f00fa003c08e8063007e50e402781bb005a01f4000801d040a003c014811d034e018c01f94b90d42014435a4063825204847d34051823a1ac402894b90995014608e809b0d2a03cc95a81f302921bfc0288fb8805b01f400e800f023a043c0dd94a100f2191c054804f034e08fc203818f047a00b4148812f02ae018c86e409b85720c14b0d82dc80fb01f408e8001040a00a405294b301e248240298e7f0002003c08e802900fa081405285ad013603c4a59920900a601540b680b70b9a1a94af640b7801e05b43558e7e814b047403e809b0002003c70f85ed0d52043a04dc049287101f60008205023a00bc02480a910ba1c3201fcfd71faa07d47ee402f801e2cba016cf9f03da3e9200ec20d0003020408e8001040602f2000c11d033a0204000820301d2049c017815d284203ba007c11d001e15242a08009024e003c2a4811d033a02d400785490a8e04742a08009003a101c014803f005a0c7c444817716e61dbc2e48218807f04740ce81cd005a0c5c0b58889042500b60d288890429007608e800f0a8200242a38549000200b4062819d00220c4400e402d807e04740078541001215240ce80010a8e00b400ec1d1003a2aca01fc00f0a92150408e8001084609bc1dc9498805b0c6c08e800f0a8200242a4819d0a8e00fc3b780e9035a061c04d401d91120792007c02d0a76007408e819d001e000403e83af040603a413180b7014a508409340b783b20c44117949902b902960d781e480fb00740078203007f047401f402d837e003c00e81ab000203bc08e80090622004405e831b005a05ea017c0b50da2057200ec20d001d00260048700801f0204102853f0a8a003c0de811d005e172c0df801d0ca602dc03e82ab014a05cc98680530095029632980bb040a00a49a88605014901f68c3807d045502ee99783b3023e0aaa05bc1bd001e) (ReplayFast.packedGroup 6 0x18ec2dc81d7008a401c808827f008e021c00287e7202620ac2fe8220808f017c80385b9007e006c99787cf068a0d8c2594045803e069c02f85b903ae18ec03981b10a3a011422e8369048e1f943f492370f4e0614126813f0119011600f81a700be16e40eb863b00e606ec28e9095008a021c00287e7212e20ac2fe827b044101160eb909503ea4232013d5a906d20dac80b401f80be069ca34805f034e01ec00f80270d3a03aa00fc05f034e014400e801f01b21aa4240402b85ce00aa01dc13f0043493c043401f802e007c054401d803a029c00d8097013a06ec0d8803d007e01ec03e800500060084961932f058e1f3c30b8363011613a421a8031016201140eb9239081d008600280e1003b017c053802100ce06c404e805b01de007400d81a7037602ec01e803f007600cc01a403b8dd200ec07c8795008e01b467e8aef1072322a023c39f08b100ee052909b1fee405415382a120ae41ec19f836918e50086002805f0362029c04e805b01de06ec05d805114ce0084033806b01e240f437491e72192127c887402180be06c407790b50142007405d80a7019e276424e805f004203c450b80c91f4d008605080a70036291405d800500be00ec17380212ac900ee1518229146e42341c8823914a10086058800505bd007624e80a1000a02ec01d82a7003a011c173401d814e02ec00280a1093a070410e803b054e0aa403f80cf003603c40108089181600741cc8c1680ff12740238f9d05ce030a023c0e72ac900ee053805f093a070401a403380be01ec01980950076177489c81a901ad00ee02f806700a202540198a2700fa001405d807b0076011c31f8db30ce61bf406b865d09ce06a40d38193098a3b740518031015a01fc078965b013d011e02f807b0a564b0406286a9298900ee02f8067144e001403d865101ae05340d481a70326120c051852b258215bc06284e7008e1aa401d87bb0ccd028e03d85290ce60d8c891807f23350256019805f00f6068c298863f01ad00ce02f81950066036203ec05f00fa03cc04a80a30b7218fc0ca8a2e80fb138403e40f383460e5a03fc013039e454203ec05f11e6069c087400580be01fc0d380ff00be0014240807c81df1384069407d80fa01fc0d3805f00f603ae00d80d6814b43e48858217219101f602f80052786006c03f81a700f60552002c07f034e017c075803f00a219a403d804f0c3601f401c86ab000a16e4940845526b61a1c25680a70a62183c0a386470df203cc0078a0a80ff017c03f80ef021e01ec35580a5012621b2077c05f00f655cc35586a52bda00e203fc05f02da1aaca33807e81d7017c0d480ff00be06ec24481bb00be043c02f81bb00f61aac35280a5012607e403f40e981d23eac0958f5481d304c40978ef281cf03c405882de81cb422c84681db210900d601a90b5215607d48614035806a43540f690f2806b076c10b90e0800300d400040e181c20002071c23500010366121800081a74a0c000404b8096000204dc09b0001018e031800081a3048c000409181220002066c237000102160428000818f145400040c5819a000202dc05b0001019e03380008183039400040bda4ae000205ac5ed000102be42e8000814b0f7400040a387ae000204acc490001024e6c18000811f387c00040819c36000203ec847000101ee2d5800080d31514000405f8a7e000202ec5ad0001015e2c6800080a3082c000404d8a920002020c737000100fe1068000807b07f400040398b9a0002011c5910001004e2c780008023172c000400b8002172c087400784760a3c1574001800201a406980010016008c00384110002002c008807b01dd001e01e8411018a001c0088039024e20e402f80b4802300040058023007e004c2d7800103ce1cf401e800b0046010402680d3002203ba026c0010016079c350815126e5010638780030002002c05080c5028208040478539017a289c1db80d10786040c0cf803129ee568a009c00103ce1cf4005802300261bfc8848041007f000401f800a80830004005826d01423dbc02081ff21e1010610f93230bdd00fe336807c807b000411640398002056a01ac4e903e100ce00d81950d52226200dc01b00a206c4019873701b20144020809d0066012402680390036083401a853f032a00f417386a703e500f637480e3007e415c50e82cf1f6d00ce0208051009e006c024804d036202740dd8039041a02ec01a853f0b5e06542e680c10b2200f437c80330cba184402e9639231e1024350915f00ad01769658266806700cc908826680671ba488a82710065014602080390036083401a853f0b5e065402e8e1f0b9a03042c8803d01020144911932f0e860ec41bc9115050200ca02ec01b032a02540514041803614fc0ca8041019a0174a3489bb0d52029202ec05d0126006c29f804109d200c406684e700ca028c0d880d88147006c29f810e8127006c29f805d075601042748031019a00e401a85af032a02a40e1809302da025635481f281270eac0a79329265e05bc05787471c4648fc8b0405d808213a4018801b0a7e0334273856b041a00d402e86a906120e1403286ab015e5514b1c405d807201042748031003601742e980af10b9017601c8041003614fc01a844f02da02a400d853f02da139c10680bb006a0654a3489bb0d4210b409a815302c1))) (q (ReplayFast.packedGroup 6 0x341c78001000e002c18f80bb00110036000800700160c7c05d800d000a003c1d5800980122a8a007c001000e0c7c01f800507fa002c05d809117d20bfc551400d807e00040038005001d002e0028001000e0c7c01e8b1b000600fc000800701760c7c007803709da0c5c02685a907fa2fa4551883900160e3c076400b87fa13b41f38ba317d220e415c8325022a2ec41e980251045002601e803f0002001c18b831f006e003c58d83fd17462fa45ef8839017e2ec40a5808301b50006000803f00a2101a003c0510016001c5338587001a000c0008009007e29644ef803d13ee15842f38a3d10c22872003c007001a000c32d804d014e05b4217803f04620102006c00714ea00440068a670b0e0004004803d13be282c4fb8561074616a41fe8112802300fc52c400d807e29640058003007a000400489df13ee282c1fe87a50746577c536400b94ea001e001804d01a10016001804d032d000e0018011000a06ec0224003802200140dd810f000200fc00186ab001a06ec087801b00a2101c8c891ad0172001c173800b043a30ba002c03f0022000c002800d8026462405a86a7011d00160068011000a043c0278001005d0016001800d000a464400880810d56023a002c005002a000400880510012000c00b80b905ce001c03780c3018230ba00bc0110041001e02880b901a9001600a800d000a00040088051080e000c1538df703ae069c0d88007005a0d3409782cf28e2287200ac00d000a0044001801700720a9c9358014802f3e9c7d281ff1de10056006800500020044028840700060aac15681d7034e06c400383531f4900360028011000600d400d82a7007600440018035001a007c021802a801b00d400f80510061001600a80170002004402884070012000c01a801b003e069c002803b00a6003400c8389044604dc2508027176d00363208060800b004400a801b0362039401a800d0c82197430980232272145c0028224801b004400a801b034e000c01a801f01ca005c0008051080e00641c482230066076c10e800d0746329200cc011002a00d40008028802b007400880510002011c7fe92a7003200543a1863f0c8218f401e81a10196140c0314047821e013c017c4510c3e089c080401d80a2011c008801d021d005e017800100a2101c00b8049003b00749534049802200040288407005e005c0878047809e011a00bc03d0022000400b810f009e069c22882270059005e008805100023ff49538017002a1d0c31f86410c7a150c0658348805f00040088051080e00d400d81a7005a00a631f82270cb900161d180f8800700440028049000201440048003009601d402a8134800700040018035000a01243e792c30bc2177437d81bb0201000e002804900a200a41d98003000a01240288001001204d40254029800a01240008051001200a438695651bee02a40d880d3018a138c0324029800a000401780290362001a017c051096a000a014c005034e00fc028800100ae0724002802f093a012495c81bb071200a411e402f80ea0152014c407005200bc3da8033028a282c153817f032204da02ac0dd00ba1f2a005c1b3035200b4003c06b03710016002810f000e1aa405a4007811e001600d810d021d000603d805f000e016402d8093000201f400280550766002a002c05b000a020202dc059000e01f48d6805f0382043a02cc05f000e000400d400780be001c00081a911e651a424486a90189001e026807b00b6001c04986a90bb1001e000804d000e120a019c3a3073628fa003c05b0caa01f432d800100a201340338455224600cc00a805500b21d0c37481950166001c06680e91415016e000957280a705248c9404194da296453a84df0f79004602681bd002201a402d8053235a010202dc011007a06f4028804d00d202bc05a805300b60ecc020406b89c61aec063405b8d42140a020c06b00b601040ff8f6880d743fc86f82071eb101060fa805a8047008c020850c80b743b40e28f4c807300e47d34045a1fa3d8c0ff90ea80871aac87e403b9f4e3e7c0ed8fa480733e940fa8fb0806304bc01a8a67094602dc010c6ab0d4a57b405e40038006006c01e8049002602bc96f8075242e184406e809a803f004c25d84b90d56159401c401b815a006c79981db1e81007631e80b4803702b40ff821b21550036006900a8003017c0d3801d003e16e429888f3000215b42b784e7008a006c010806b013241bc23d87a1294a0dfc15f870b24ee439a010c01f00a2007402781b100b6147402f81b1034e007c2dc81d7008a006c0188fe9000a41e480290770bfa01c43168021010e1f9c415839b044100c600d81a700be014400e801f11e6139c2b7856d0a6216e40eb8001009e06c428e84b100f21e84a52837f015200c41b282bf015649dc01d90111fea414c038813f008500ee01d870b1fed00ee31680210e164052010c0710075006e022801f034e017c00e85b903ae06ec0d8851d0036418c7f59007211642543d0813f00e218b41b28020808720ec10880430cf1006e02281a700be00740dd801b0f42418a035c01f00a2007402781b100b7038c023d439015d0116028801d003e069c0dd81b100be0114845804f00f6147402380a900ee075c3e790e10e16439a023c47b201605d47f64045803e013c00e81a7037606c402f851d00e6) (q (ReplayFast.packedGroup 2 0x145ae8009000a00fc00080070016000c05d811d2c7634dc3be8787225a216ca11901d18b232b4411914d0d92037c642400b807e02ec0028ae48013001401f80bb000600245724003800600fc02680d119cd0026001803f00021e940428cdc800b000c02680d1007a0004003831f0012001458d4009800a) (ReplayFast.packedGroup 0 0x3d007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38389 : (runProg 6 (evenMask 217) (s38389,get4 s38389 0) p38389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h44 h60 h63 h64 h76 h80 h94 h99 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s38389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7313 u44 44),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4789,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z139 u99 99),Z4012,Z7625,(R Z139 u99 99)⟩,⟨Z999,Z5063,Z999,Z999⟩,⟨(R (R Z1865 u99 99) u104 104),Z5603,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u120 Z2773 120),(R Z6584 u99 99),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z329,Z4296,(R Z7808 u104 104),Z329⟩,⟨(R Z1195 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2171,(R (R Z5806 u63 63) u127 127),Z2171,Z2171⟩,⟨(R Z3049 u124 124),(R Z6747 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4545,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1406,Z5315,Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z6956,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,Z7490,(R u65 Z25 65)⟩,⟨Z894,Z4815,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4048 u63 63) u127 127),(R Z7722 u64 64),(R u76 Z184 76)⟩,⟨Z1025,Z5086,Z1025,Z1025⟩,⟨Z1937,(R (R Z5652 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6620 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4352,Z7846,(R u24 Z356 24)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5210,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2210 u44 44),Z5976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3181 u64 64),(R Z6817 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z564,(R (R Z4620 u63 63) u127 127),Z564,Z564⟩,⟨(R u60 Z1428 60),Z5338,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2381,Z6150,Z2381,Z2381⟩,⟨Z3501,Z6998,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7531 u99 99) u104 104),(R u1 Z42 1)⟩,⟨Z932,Z4839,Z932,Z932⟩,⟨Z1750,Z5515,Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z4172,(R (R Z7747 u64 64) u104 104),Z261⟩,⟨(R u93 Z1083 93),Z5110,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4420 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨(R u76 Z2277 76),Z6012,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3318,(R (R Z6849 u44 44) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4730 u63 63) u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1471 29),Z5363,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6224,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3591,(R Z7061 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3978,(R Z7580 u104 104),(R u1 Z89 1)⟩,⟨Z982,Z4869,Z982,Z982⟩,⟨Z1819,Z5553,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z4236,(R (R Z7776 u44 44) u99 99),Z289⟩,⟨(R Z1144 u88 88),Z5143,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z496 76),Z4491,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1358 u94 94),Z5270,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z6867 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z722 u94 94),Z4768,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5403,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3644,Z7165,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7355 u44 44),(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4797,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1590 93),Z5445,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z162 u12 12),Z4022,(R (R Z7697 u99 99) u104 104),(R Z162 u12 12)⟩,⟨Z1003,Z5068,Z1003,Z1003⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5616 u63 63) u127 127),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2777,(R Z6592 u99 99),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4310 u63 63) u127 127),(R (R Z7817 u64 64) u104 104),(R u103 Z335 103)⟩,⟨(R Z1199 u88 88),Z5195,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,(R (R Z5846 u63 63) u127 127),Z2178,Z2178⟩,⟨(R u60 Z3061 60),Z6795,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4553,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1410,Z5320,Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z6096,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,(R Z6964 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,Z7495,(R u65 Z29 65)⟩,⟨Z920,Z4821,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z4138,(R (R Z7733 u99 99) u104 104),Z190⟩,⟨Z1035,Z5090,Z1035,Z1035⟩,⟨Z1948,Z5658,Z1948,Z1948⟩,⟨(R u120 Z2871 120),(R Z6630 u44 44),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4366 u63 63) u127 127),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1255 29),Z5216,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,Z5988,Z2231,Z2231⟩,⟨Z3196,Z6833,Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4671 u63 63) u127 127),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1441,Z5342,Z1441,Z1441⟩,⟨(R u45 Z2395 45),Z6182,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3522,(R Z7011 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7541 u104 104),(R u65 Z62 65)⟩,⟨Z941,Z4847,Z941,Z941⟩,⟨Z1755,Z5521,Z1755,Z1755⟩,⟨(R Z2626 u99 99),Z6528,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z267,(R (R Z4188 u63 63) u127 127),(R Z7751 u44 44),Z267⟩,⟨(R u24 Z1098 24),Z5121,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5715,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z455,Z4436,Z455,Z455⟩,⟨Z1335,Z5247,Z1335,Z1335⟩,⟨(R u76 Z2286 76),Z6020,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3323,(R Z6853 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4752,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),Z5371,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2477 80),Z6256,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3615,(R Z7087 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3988,(R Z7588 u99 99),(R u1 Z99 1)⟩,⟨Z986,Z4884,Z986,Z986⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨Z2734,Z6558,Z2734,Z2734⟩⟩,⟨⟨Z293,(R (R Z4252 u63 63) u127 127),(R (R Z7780 u44 44) u99 99),Z293⟩,⟨Z1148,Z5152,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z5759,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),Z6720,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4511 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1368,Z5279,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z6873 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),Z4772,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5417 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R Z6368 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,(R Z7220 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7377 u44 44),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5453 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z6416 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z166 u12 12),Z4030,(R Z7707 u104 104),(R Z166 u12 12)⟩,⟨(R u24 Z1007 24),Z5074,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5624 u63 63) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R (R Z6600 u64 64) u99 99),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z342 103),Z4318,(R Z7825 u44 44),(R u103 Z342 103)⟩,⟨(R u24 Z1204 24),Z5199,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2183,(R (R Z5868 u63 63) u127 127),Z2183,Z2183⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6800,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4588 u63 63) u127 127),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1414,Z5327,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6128,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R Z6985 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R Z7513 u99 99),(R u65 Z34 65)⟩,⟨Z924,Z4827,Z924,Z924⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6500 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4152,(R Z7737 u99 99),(R u65 Z226 65)⟩,⟨Z1039,Z5100,Z1039,Z1039⟩,⟨Z1967,(R (R Z5671 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6638 u44 44),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4384,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1287 93),Z5225,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u99 99),(R Z5996 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3207 u94 94),(R Z6840 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4686,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1447 76),(R (R Z5351 u63 63) u127 127),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2421 109),(R Z6198 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3550,(R Z7016 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7545 u64 64) u104 104),(R u65 Z66 65)⟩,⟨Z967,Z4852,Z967,Z967⟩,⟨Z1761,Z5532,Z1761,Z1761⟩,⟨(R u120 Z2660 120),(R Z6536 u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z277,Z4206,Z7761,Z277⟩,⟨(R u24 Z1108 24),Z5131,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5720,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u60 Z2959 60),Z6678,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z478,Z4451,Z478,Z478⟩,⟨Z1343,Z5258,Z1343,Z1343⟩,⟨(R u45 Z2302 45),(R Z6028 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6857 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),(R Z6268 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3620,(R Z7121 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,(R (R Z7605 u44 44) u104 104),(R u1 Z103 1)⟩,⟨Z991,Z4896,Z991,Z991⟩,⟨Z1834,(R (R Z5586 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u120 Z2762 120),(R Z6568 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z297,Z4270,(R (R Z7796 u64 64) u99 99),Z297⟩,⟨(R u24 Z1154 24),Z5159,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2157 u44 44),(R (R Z5778 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2999,(R Z6724 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z504,Z4520,Z504,Z504⟩,⟨Z1383,Z5296,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z6070 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R Z6893 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z759 80),Z4777,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),Z5424,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z6376 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R Z7269 u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R Z7382 u44 44) u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),Z5458,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2553 113),(R Z6424 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4042,(R Z7714 u44 44),(R u76 Z176 76)⟩,⟨Z1018,Z5078,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5638,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6608 u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4332,Z7835,(R u103 Z346 103)⟩,⟨(R u24 Z1212 24),Z5206,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6809 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z554,Z4604,Z554,Z554⟩,⟨(R u60 Z1420 60),Z5331,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2362 109),(R Z6140 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R Z6991 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7521 u64 64),(R u1 Z38 1)⟩,⟨Z928,Z4833,Z928,Z928⟩,⟨Z1735,(R (R Z5498 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6510,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4164,(R Z7743 u104 104),(R u65 Z239 65)⟩,⟨(R u93 Z1070 93),Z5105,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u104 104),Z5688,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z384 80),Z4414,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1304,(R (R Z5234 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2270,(R Z6004 u44 44),Z2270,Z2270⟩,⟨(R u120 Z3305 120),Z6845,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z607 76),Z4704,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1456 76),Z5357,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6210,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3578,(R Z7020 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7550 u44 44),(R u65 Z70 65)⟩,⟨Z971,(R (R Z4858 u63 63) u127 127),Z971,Z971⟩,⟨(R Z1788 u39 39),(R (R Z5541 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2670,(R Z6542 u44 44),Z2670,Z2670⟩⟩,⟨⟨Z285,Z4226,(R (R Z7771 u99 99) u104 104),Z285⟩,⟨Z1128,Z5138,Z1128,Z1128⟩,⟨Z2048,Z5733,Z2048,Z2048⟩,⟨Z2979,(R Z6688 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4467 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z6862 u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z696,Z4761,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5389 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),(R Z6292 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3637,(R Z7146 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R Z7613 u44 44),(R u65 Z117 65)⟩,⟨(R u24 Z995 24),Z5058,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1858,Z5598,Z1858,Z1858⟩,⟨Z2769,(R (R Z6576 u44 44) u99 99),Z2769,Z2769⟩⟩,⟨⟨Z308,Z4276,(R (R Z7800 u44 44) u104 104),Z308⟩,⟨Z1187,Z5176,Z1187,Z1187⟩,⟨(R Z2162 u44 44),Z5796,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3045,Z6737,Z3045,Z3045⟩⟩,⟨⟨Z524,Z4531,Z524,Z524⟩,⟨Z1395,(R (R Z5306 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z6080,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3424,(R Z6931 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4784,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6384,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3708,(R (R Z7277 u44 44) u64 64),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7323 u99 99),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4790,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1580 93),Z5441,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z6398 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z141,Z4014,(R Z7689 u104 104),Z141⟩,⟨(R u24 Z1000 24),Z5064,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5606,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 Z2774 120),(R Z6586 u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4306,(R Z7810 u104 104),(R u103 Z330 103)⟩,⟨(R Z1196 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R (R Z5810 u63 63) u127 127),Z2174,Z2174⟩,⟨(R (R Z3050 u124 124) u127 127),Z6766,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4550 u63 63) u127 127),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1407,Z5316,Z1407,Z1407⟩,⟨(R u45 Z2335 45),Z6090,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z6957,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7492 u99 99),(R u65 Z26 65)⟩,⟨Z904,Z4816,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4121,Z7725,(R u76 Z185 76)⟩,⟨Z1029,(R (R Z5087 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1940,Z5653,Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R Z6624 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z4361,(R Z7848 u64 64),Z357⟩,⟨(R (R u24 Z1224 24) u56 56),Z5211,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R Z2211 u44 44),Z5978,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3182 u64 64),(R Z6830 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4654,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u60 Z1431 60),(R (R Z5339 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2382,(R Z6168 u64 64),Z2382,Z2382⟩,⟨Z3503,(R Z7000 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R (R Z7532 u44 44) u99 99),(R u1 Z43 1)⟩,⟨Z933,Z4840,Z933,Z933⟩,⟨Z1751,Z5516,Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,Z4182,(R Z7748 u44 44),Z262⟩,⟨(R u93 Z1088 93),Z5113,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2019 103),(R (R Z5707 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2279,Z6014,Z2279,Z2279⟩,⟨Z3319,(R Z6850 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4731 u63 63) u127 127),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1472 29),Z5364,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2468 80),(R Z6232 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3596,Z7082,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R Z7581 u44 44),(R u1 Z90 1)⟩,⟨Z983,Z4871,Z983,Z983⟩,⟨Z1821,(R (R Z5558 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z6550,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z4246,(R (R Z7777 u44 44) u99 99),Z290⟩,⟨(R (R Z1145 u88 88) u94 94),Z5146,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z2115 109),Z5745,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z6708 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z497 76),Z4494,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1359 u94 94),Z5275,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R (R Z6868 u44 44) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3645,(R Z7181 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R (R Z7363 u44 44) u99 99),(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R Z4798 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1591 93),Z5447,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z163 u12 12),Z4024,(R (R Z7698 u44 44) u99 99),(R Z163 u12 12)⟩,⟨Z1004,Z5071,Z1004,Z1004⟩,⟨(R Z1870 u104 104),Z5618,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2778,(R Z6594 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4311 u63 63) u127 127),(R Z7820 u44 44),(R u103 Z336 103)⟩,⟨Z1200,Z5196,Z1200,Z1200⟩,⟨Z2179,(R (R Z5852 u63 63) u127 127),Z2179,Z2179⟩,⟨(R u60 Z3067 60),(R Z6797 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4554,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1411,Z5322,Z1411,Z1411⟩,⟨(R u45 Z2339 45),(R Z6097 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7497,(R u65 Z30 65)⟩,⟨Z921,Z4824,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6448 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z4139,(R (R Z7734 u44 44) u99 99),Z194⟩,⟨(R Z1036 u88 88),Z5091,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1949,Z5661,Z1949,Z1949⟩,⟨(R u120 Z2877 120),(R Z6632 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4367 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1278,Z5220,Z1278,Z1278⟩,⟨(R Z2236 u99 99),Z5990,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3198,Z6836,Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z4672 u63 63) u127 127),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u76 Z1442 76),Z5345,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2409 109),Z6192,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,(R Z7013 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7542 u104 104),(R u65 Z63 65)⟩,⟨Z959,(R (R Z4848 u63 63) u127 127),Z959,Z959⟩,⟨Z1756,Z5523,Z1756,Z1756⟩,⟨Z2628,(R Z6530 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z269,Z4190,(R Z7752 u44 44),Z269⟩,⟨(R u24 Z1099 24),Z5125,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5716 u63 63) u127 127),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u60 Z2947 60),(R Z6672 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨Z1337,Z5249,Z1337,Z1337⟩,⟨(R Z2289 u124 124),Z6022,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3328,(R Z6854 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4753,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5372 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2480 80),(R Z6258 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3616,(R Z7088 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3989,(R Z7589 u104 104),(R u1 Z100 1)⟩,⟨Z988,Z4887,Z988,Z988⟩,⟨Z1828,(R (R Z5576 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2742,Z6560,Z2742,Z2742⟩⟩,⟨⟨Z294,Z4254,(R (R (R Z7781 u44 44) u64 64) u99 99),Z294⟩,⟨(R u24 Z1149 24),Z5155,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2128 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),Z6721,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4512 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1369,Z5280,Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,Z6876,Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z6370 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,(R Z7241 u44 44),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7378 u44 44),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1617 24),Z5454,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2550 113),(R Z6418 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4031,(R (R Z7711 u64 64) u104 104),(R Z167 u12 12)⟩,⟨(R u24 Z1008 24),Z5075,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6602 u44 44) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z343,Z4322,(R Z7830 u44 44),Z343⟩,⟨(R u24 Z1206 24),Z5201,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2184,Z5954,Z2184,Z2184⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6803,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4596,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1415,Z5328,Z1415,Z1415⟩,⟨(R u109 Z2359 109),Z6132,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,Z6986,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R Z7514 u104 104),Z35⟩,⟨Z925,Z4828,Z925,Z925⟩,⟨Z1730,Z5492,Z1730,Z1730⟩,⟨(R u49 Z2587 49),(R Z6504 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4155,(R (R Z7740 u64 64) u99 99),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R (R Z5101 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1968,Z5674,Z1968,Z1968⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6640 u44 44),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4386,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),Z5226,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2240 u99 99),(R Z5998 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3208 u94 94),(R Z6841 u44 44),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4691 u63 63) u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1450,Z5352,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6200 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3553,(R Z7017 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7546 u44 44),(R u65 Z67 65)⟩,⟨Z968,Z4853,Z968,Z968⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u120 Z2661 120),(R Z6538 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z281,Z4210,(R Z7767 u64 64),Z281⟩,⟨(R u24 Z1111 24),Z5133,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,Z5723,Z2041,Z2041⟩,⟨(R u60 Z2962 60),Z6680,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4452,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1347,Z5259,Z1347,Z1347⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z6858 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z693 u16 16),Z4757,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z6270,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3632,Z7126,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R Z7607 u104 104),(R u1 Z104 1)⟩,⟨Z992,(R (R Z4897 u63 63) u127 127),Z992,Z992⟩,⟨Z1837,Z5589,Z1837,Z1837⟩,⟨(R u120 Z2763 120),(R (R Z6570 u99 99) u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z298,Z4272,(R (R Z7797 u44 44) u104 104),Z298⟩,⟨(R u24 Z1155 24),Z5160,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2158 u44 44),Z5781,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3009 60),Z6728,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z505,Z4526,Z505,Z505⟩,⟨Z1384,(R (R Z5297 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R Z6072 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,(R Z6894 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z776,Z4779,Z776,Z776⟩,⟨(R u29 Z1509 29),Z5425,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3689,(R (R Z7271 u64 64) u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7387 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1651 80),Z5459,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4045 u63 63) u127 127),(R Z7715 u44 44),(R u76 Z178 76)⟩,⟨Z1019,Z5079,Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R (R Z5642 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2817 120),(R Z6610 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z347,Z4334,(R Z7841 u64 64),Z347⟩,⟨(R u24 Z1213 24),(R (R Z5207 u63 63) u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2188,Z5966,Z2188,Z2188⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6810 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,Z4614,Z556,Z556⟩,⟨(R u60 Z1422 60),Z5333,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2363 109),(R Z6142 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,(R Z6992 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z7522 u99 99),(R u1 Z39 1)⟩,⟨Z929,Z4836,Z929,Z929⟩,⟨Z1736,Z5501,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6512,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z4166,(R Z7744 u104 104),Z244⟩,⟨(R u93 Z1076 93),Z5106,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u104 104),Z5691,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4417 u63 63) u127 127),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨(R u76 Z2272 76),Z6006,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u120 Z3310 120),Z6846,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1461 u124 124),Z5358,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6212,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3582,(R (R Z7021 u44 44) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R (R Z7551 u44 44) u64 64),(R u65 Z71 65)⟩,⟨Z979,Z4859,Z979,Z979⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u120 Z2673 120),(R Z6543 u44 44),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z286,Z4230,(R (R Z7773 u99 99) u104 104),Z286⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨(R (R Z2053 u39 39) u56 56),Z5736,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z489 76),Z4469,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1354 u94 94),Z5266,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z6863 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z708 80),Z4763,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),Z5398,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3639,(R (R Z7151 u64 64) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R Z7615 u44 44),(R u65 Z125 65)⟩,⟨(R u24 Z996 24),Z5059,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1859,Z5599,Z1859,Z1859⟩,⟨Z2770,(R Z6578 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z314,Z4278,(R (R Z7801 u44 44) u104 104),Z314⟩,⟨Z1190,(R (R Z5177 u63 63) u127 127),Z1190,Z1190⟩,⟨Z2164,Z5797,Z2164,Z2164⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6739 u99 99),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z525,Z4534,Z525,Z525⟩,⟨Z1396,(R (R Z5312 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z6082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z6948,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4785,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7325 u44 44),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4792,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R Z6400 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z147,Z4016,(R Z7690 u44 44),Z147⟩,⟨(R u24 Z1001 24),Z5066,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5607 u63 63) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2775 120),(R Z6588 u99 99),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4308,(R (R Z7811 u64 64) u104 104),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),Z5193,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,(R (R Z5816 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u60 Z3054 60),(R Z6770 u99 99),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4551 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1408,Z5317,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6092,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,(R Z6958 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R Z7493 u104 104),(R u65 Z27 65)⟩,⟨Z906,Z4819,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5472 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6438,Z2574,Z2574⟩⟩,⟨⟨Z186,Z4122,(R Z7731 u64 64),Z186⟩,⟨Z1030,Z5088,Z1030,Z1030⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R (R Z6626 u64 64) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4362,(R Z7852 u64 64),(R u24 Z359 24)⟩,⟨(R (R u24 Z1226 24) u56 56),Z5213,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z2212 u44 44),Z5980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,(R Z6831 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z593 76),Z4656,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1434 u12 12),Z5340,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2383 45),Z6178,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R (R Z7002 u44 44) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R (R Z7539 u44 44) u104 104),(R u1 Z44 1)⟩,⟨Z934,Z4842,Z934,Z934⟩,⟨Z1753,Z5519,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,(R (R Z4186 u63 63) u127 127),(R Z7749 u44 44),Z263⟩,⟨Z1091,(R (R Z5114 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u103 Z2023 103),Z5708,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨(R u76 Z2281 76),Z6016,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,(R Z6851 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4732 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5366,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2471 80),Z6244,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3613,Z7085,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,Z7582,(R u1 Z91 1)⟩,⟨Z984,Z4874,Z984,Z984⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,(R (R Z4250 u63 63) u127 127),(R (R Z7778 u44 44) u99 99),Z291⟩,⟨(R Z1146 u94 94),(R (R Z5147 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2116 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z6712 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4509 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1360,(R (R Z5276 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),Z4770,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z5410,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3647,(R Z7207 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R (R Z7370 u44 44) u104 104),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4799,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1593 93),Z5449,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z4026,(R (R Z7705 u44 44) u104 104),Z164⟩,⟨Z1005,(R (R Z5072 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1871,Z5619,Z1871,Z1871⟩,⟨Z2779,(R Z6596 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z340,(R (R Z4312 u63 63) u127 127),(R Z7821 u44 44),Z340⟩,⟨(R u24 Z1202 24),Z5197,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2180,(R (R Z5856 u63 63) u127 127),Z2180,Z2180⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6798 u104 104),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4556,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z6099 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3463,(R Z6983 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7500 u64 64),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4825 u63 63) u127 127),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6494,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4142,(R Z7735 u99 99),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z5093,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1956,(R (R Z5662 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6634 u44 44),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z366,(R (R Z4368 u63 63) u127 127),Z366,Z366⟩,⟨(R u93 Z1281 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u99 99),Z5992,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3205,(R Z6838 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z600 76),Z4674,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1444,Z5347,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6194,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3546,(R Z7014 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7543 u104 104),(R u65 Z64 65)⟩,⟨Z960,Z4849,Z960,Z960⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨(R u60 Z2648 60),(R Z6532 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z270,Z4192,(R (R Z7753 u44 44) u64 64),Z270⟩,⟨Z1105,(R (R Z5126 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R u103 Z2027 103) u104 104),Z5718,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2952,Z6674,Z2952,Z2952⟩⟩,⟨⟨Z466,Z4447,Z466,Z466⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z6024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R Z6855 u64 64) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4754,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5373,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),(R Z6260 u99 99),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3618,Z7089,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R Z7590 u44 44),(R u1 Z101 1)⟩,⟨Z989,(R (R Z4888 u63 63) u127 127),Z989,Z989⟩,⟨Z1830,Z5579,Z1830,Z1830⟩,⟨Z2754,Z6564,Z2754,Z2754⟩⟩,⟨⟨Z295,Z4258,(R (R Z7786 u64 64) u99 99),Z295⟩,⟨(R u24 Z1151 24),(R (R Z5156 u63 63) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨Z2997,(R Z6722 u99 99),Z2997,Z2997⟩⟩,⟨⟨Z502,Z4517,Z502,Z502⟩,⟨Z1370,(R (R Z5284 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R Z6066 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R Z6882 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z755 80),Z4774,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),Z5420,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R Z6372 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,(R (R Z7258 u44 44) u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7380 u44 44),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4804,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5455,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6420 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4032,(R Z7712 u44 44),(R u76 Z172 76)⟩,⟨Z1009,Z5076,Z1009,Z1009⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z6604 u44 44) u104 104),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4325,(R (R Z7831 u44 44) u64 64),(R u103 Z344 103)⟩,⟨(R u24 Z1207 24),Z5202,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2185,Z5956,Z2185,Z2185⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6805 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z548 76),Z4602,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u60 Z1417 60),Z5329,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2360 109),(R Z6134 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,Z6987,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z7515 u44 44),(R u1 Z36 1)⟩,⟨Z926,Z4829,Z926,Z926⟩,⟨Z1733,(R (R Z5493 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2588 49),(R Z6506 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4156,(R (R Z7741 u44 44) u104 104),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),Z5102,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6644 u44 44),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z380,Z4388,Z380,Z380⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2241 u99 99),(R Z6000 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3209 u94 94),Z6842,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z4692 u63 63) u127 127),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u76 Z1451 76),Z5353,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2435,(R Z6204 u104 104),Z2435,Z2435⟩,⟨Z3566,(R Z7018 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7547 u44 44),(R u65 Z68 65)⟩,⟨Z969,Z4854,Z969,Z969⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u120 Z2666 120),(R Z6540 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z282,Z4211,(R (R (R Z7769 u44 44) u99 99) u104 104),Z282⟩,⟨Z1114,Z5136,Z1114,Z1114⟩,⟨Z2043,(R (R Z5724 u63 63) u127 127),Z2043,Z2043⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩,⟨⟨(R Z483 u12 12),Z4462,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1348,Z5261,Z1348,Z1348⟩,⟨(R u45 Z2306 45),Z6032,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,(R Z6860 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z694 u16 16),Z4758,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5383,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z6272,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3633,(R (R Z7138 u44 44) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R (R Z7611 u64 64) u104 104),(R u65 Z115 65)⟩,⟨Z993,(R (R Z4903 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1840 u44 44),Z5593,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2764 120),(R (R Z6572 u99 99) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z299,Z4273,(R (R Z7798 u44 44) u104 104),Z299⟩,⟨(R u24 Z1158 24),Z5163,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2159 u44 44),(R (R Z5782 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3015,Z6729,Z3015,Z3015⟩⟩,⟨⟨Z510,Z4529,Z510,Z510⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨(R u109 Z2328 109),(R Z6074 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R Z6916 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4782,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1510 29),Z5426,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z6380,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3690,(R Z7272 u44 44),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7390,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4812 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5462,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4046 u63 63) u127 127),(R Z7716 u44 44),(R u76 Z181 76)⟩,⟨Z1023,Z5081,Z1023,Z1023⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6612 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z353,Z4336,(R Z7842 u64 64),Z353⟩,⟨(R u24 Z1215 24),Z5208,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z3158,(R Z6811 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z557,(R (R Z4618 u63 63) u127 127),Z557,Z557⟩,⟨Z1424,Z5334,Z1424,Z1424⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,(R Z6993 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7523 u104 104),(R u1 Z40 1)⟩,⟨Z930,(R (R Z4837 u63 63) u127 127),Z930,Z930⟩,⟨Z1737,(R (R Z5502 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6514,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z4167,(R Z7745 u104 104),Z247⟩,⟨(R u93 Z1077 93),Z5108,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),(R (R Z5692 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4418 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2273,Z6008,Z2273,Z2273⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u29 Z1468 29),Z5361,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6216,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3585,Z7025,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z87,Z3881,(R Z7556 u64 64),Z87⟩,⟨Z980,Z4866,Z980,Z980⟩,⟨(R Z1791 u39 39),(R (R Z5550 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u124 124),(R Z6544 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z287,Z4234,(R (R Z7774 u99 99) u104 104),Z287⟩,⟨(R (R Z1142 u88 88) u94 94),Z5141,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5737 u63 63) u127 127),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨(R Z1355 u94 94),(R (R Z5267 u63 63) u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2315 109),Z6046,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,(R Z6865 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z710 80),Z4766,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1497 93),Z5401,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R Z7152 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R Z7616 u44 44),(R u65 Z126 65)⟩,⟨Z997,Z5060,Z997,Z997⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R u120 Z2771 120),(R Z6580 u99 99),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z317,Z4280,(R (R (R Z7802 u44 44) u64 64) u104 104),Z317⟩,⟨Z1191,Z5178,Z1191,Z1191⟩,⟨Z2165,Z5800,Z2165,Z2165⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6740 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨Z1401,Z5313,Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z6084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,(R Z6951 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4787,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3713,(R Z7311 u99 99),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R Z7346 u44 44),(R u1 Z7 1)⟩,⟨(R u80 Z817 80),Z4794,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1582 93),Z5443,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6406,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z160,Z4021,Z7692,Z160⟩,⟨(R u24 Z1002 24),Z5067,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1868 u99 99),Z5608,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u120 Z2776 120),(R Z6590 u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z334,(R (R Z4309 u63 63) u127 127),(R (R Z7816 u64 64) u104 104),Z334⟩,⟨(R Z1198 u88 88),Z5194,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨(R u60 Z3056 60),Z6793,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4552 u63 63) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1409,Z5318,Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z6963 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7494 u44 44),(R u65 Z28 65)⟩,⟨Z907,Z4820,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z187 76),Z4130,(R Z7732 u64 64),(R u76 Z187 76)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨Z1946,Z5656,Z1946,Z1946⟩,⟨(R u120 Z2868 120),(R (R Z6628 u64 64) u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z360,(R (R Z4365 u63 63) u127 127),Z360,Z360⟩,⟨Z1254,Z5215,Z1254,Z1254⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨Z3195,(R Z6832 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4666,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1440,Z5341,Z1440,Z1440⟩,⟨(R u45 Z2386 45),Z6180,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z7009 u44 44) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7540 u104 104),(R u1 Z45 1)⟩,⟨Z936,Z4844,Z936,Z936⟩,⟨Z1754,(R (R Z5520 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6526,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z264,(R (R Z4187 u63 63) u127 127),(R Z7750 u44 44),Z264⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5710,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2942,Z6666,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),Z4435,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,(R (R Z5246 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u76 Z2283 76),Z6018,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3321,(R Z6852 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4751,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2474 80),Z6252,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3614,(R Z7086 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨Z985,(R (R Z4875 u63 63) u127 127),Z985,Z985⟩,⟨Z1824,(R (R Z5571 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2731,Z6556,Z2731,Z2731⟩⟩,⟨⟨Z292,(R (R Z4251 u63 63) u127 127),(R (R Z7779 u44 44) u99 99),Z292⟩,⟨(R (R Z1147 u88 88) u94 94),Z5148,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z2121 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),Z6713,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4510 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1363,Z5278,Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,Z6872,Z3378,Z3378⟩⟩,⟨⟨(R Z746 u16 16),Z4771,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R Z6366 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,(R Z7208 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7374 u104 104),(R u1 Z14 1)⟩,⟨(R u80 Z827 80),Z4800,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1604 u127 127),Z5452,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),(R Z6414 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u12 12),Z4028,(R Z7706 u104 104),(R Z165 u12 12)⟩,⟨(R u24 Z1006 24),Z5073,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1880 45),Z5623,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2780,(R (R Z6598 u64 64) u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z4314,(R Z7824 u44 44),(R u103 Z341 103)⟩,⟨(R u24 Z1203 24),Z5198,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2182,(R (R Z5862 u63 63) u127 127),Z2182,Z2182⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6799 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4587 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1413,(R (R Z5326 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6126,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z6984 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,Z7512,(R u65 Z32 65)⟩,⟨Z923,Z4826,Z923,Z923⟩,⟨Z1712,(R (R Z5480 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6496,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R Z7736 u99 99),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z5095,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6636 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4370,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R Z5994 u99 99),Z2238,Z2238⟩,⟨(R Z3206 u94 94),(R Z6839 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u76 Z601 76),Z4676,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1445 76),Z5350,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6196,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3547,(R (R Z7015 u64 64) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7544 u104 104),(R u65 Z65 65)⟩,⟨Z962,Z4850,Z962,Z962⟩,⟨Z1760,(R (R Z5531 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2651 u56 56),(R Z6534 u99 99),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z276,Z4202,(R Z7758 u64 64),Z276⟩,⟨(R u24 Z1107 24),Z5127,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5719,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u60 Z2958 60),Z6676,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z469,Z4450,Z469,Z469⟩,⟨Z1342,(R (R Z5257 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u45 Z2298 45),(R Z6026 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z6856 u44 44) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4755,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5375,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R Z6264 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,(R Z7120 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R (R Z7598 u44 44) u99 99),(R u1 Z102 1)⟩,⟨(R u24 Z990 24),(R (R Z4893 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1831,(R (R Z5580 u63 63) u127 127),Z1831,Z1831⟩,⟨(R Z2757 u56 56),(R Z6566 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z296,Z4260,(R Z7789 u99 99),Z296⟩,⟨(R u24 Z1152 24),Z5158,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2156,(R (R Z5773 u63 63) u127 127),Z2156,Z2156⟩,⟨(R Z2998 u124 124),(R Z6723 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z503,Z4519,Z503,Z503⟩,⟨Z1380,Z5292,Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R Z6068 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R Z6883 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u80 Z758 80),Z4775,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z6375 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3674,(R (R Z7265 u44 44) u104 104),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7381 u44 44),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),Z5457,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),(R Z6422 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4041,(R Z7713 u44 44),(R u76 Z175 76)⟩,⟨Z1017,Z5077,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5637 u63 63) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z6606 u104 104),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u103 Z345 103),Z4330,(R (R Z7832 u44 44) u64 64),(R u103 Z345 103)⟩,⟨(R u24 Z1209 24),Z5203,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2186,Z5958,Z2186,Z2186⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6807,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z551,Z4603,Z551,Z551⟩,⟨Z1418,Z5330,Z1418,Z1418⟩,⟨(R u109 Z2361 109),(R Z6136 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,Z6990,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,Z7516,(R u1 Z37 1)⟩,⟨Z927,Z4831,Z927,Z927⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u49 Z2589 49),(R Z6508 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4162,(R Z7742 u104 104),(R u65 Z233 65)⟩,⟨Z1065,Z5104,Z1065,Z1065⟩,⟨(R Z1971 u104 104),(R (R Z5679 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6648 u44 44),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4404,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1299 93),Z5230,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2269,(R Z6002 u44 44),Z2269,Z2269⟩,⟨(R u120 Z3304 120),Z6843,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4702,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1453 76),Z5354,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6206 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3575,(R Z7019 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7549 u44 44),(R u65 Z69 65)⟩,⟨Z970,Z4857,Z970,Z970⟩,⟨(R Z1787 u39 39),Z5540,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2667 120),(R Z6541 u44 44),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z283,Z4220,(R (R Z7770 u99 99) u104 104),Z283⟩,⟨Z1127,(R (R Z5137 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2045,Z5732,Z2045,Z2045⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4466 u63 63) u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1349,Z5262,Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R Z6861 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z695 u16 16),Z4759,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5388,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),Z6278,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3635,(R (R Z7145 u44 44) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R Z7612 u44 44),(R u65 Z116 65)⟩,⟨(R u24 Z994 24),Z5057,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1844 u44 44),(R (R Z5597 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2768,(R (R Z6574 u44 44) u99 99),Z2768,Z2768⟩⟩,⟨⟨Z300,Z4274,(R (R Z7799 u44 44) u104 104),Z300⟩,⟨Z1186,(R (R Z5164 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z2160 u44 44),(R (R Z5788 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3041,(R Z6730 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨Z1394,(R (R Z5302 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3422,(R Z6925 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4783 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1553,(R (R Z5430 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6382,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3691,(R Z7275 u44 44),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7396 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4814,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R Z5463 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4047 u63 63) u127 127),(R (R Z7717 u44 44) u64 64),(R u76 Z182 76)⟩,⟨Z1024,Z5083,Z1024,Z1024⟩,⟨Z1936,(R (R Z5646 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u120 Z2820 120),(R Z6616 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z354,Z4350,Z7844,Z354⟩,⟨(R u24 Z1218 24),Z5209,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R Z3179 u64 64),Z6812,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4619 u63 63) u127 127),Z558,Z558⟩,⟨(R u60 Z1426 60),Z5335,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2365 109),Z6148,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R Z6994 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7524 u44 44),(R u1 Z41 1)⟩,⟨Z931,Z4838,Z931,Z931⟩,⟨Z1749,(R (R Z5508 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z6516,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z255,Z4170,(R Z7746 u104 104),Z255⟩,⟨(R u93 Z1082 93),Z5109,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R (R Z5697 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4419 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z5238,Z1321,Z1321⟩,⟨(R u76 Z2275 76),Z6010,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3317,(R (R Z6848 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z4708 u63 63) u127 127),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1469 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6220,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3589,Z7029,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3910,Z7559,Z88⟩,⟨Z981,(R (R Z4867 u63 63) u127 127),Z981,Z981⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z288,Z4235,(R (R (R Z7775 u64 64) u99 99) u104 104),Z288⟩,⟨(R (R Z1143 u88 88) u94 94),Z5142,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩,⟨⟨Z495,Z4486,Z495,Z495⟩,⟨(R Z1356 u94 94),Z5268,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R Z6866 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z715,(R (R Z4767 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1498 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,(R Z7156 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨Z998,Z5062,Z998,Z998⟩,⟨Z1864,Z5602,Z1864,Z1864⟩,⟨(R u120 Z2772 120),(R Z6582 u99 99),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4288,(R (R Z7807 u64 64) u104 104),(R Z323 u39 39)⟩,⟨Z1193,(R (R Z5182 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2170,(R (R Z5801 u63 63) u127 127),Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6741 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4536,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1404,Z5314,Z1404,Z1404⟩,⟨(R u45 Z2333 45),Z6086,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R Z6952 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z812 80),Z4788,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6392,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3715,(R Z7312 u104 104),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38389 ok38389)
