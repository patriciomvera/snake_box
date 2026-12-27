import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s11233 : Store4 := (node (node (node (node (node (lf 155653) (lf 114362968211596) (lf 3457393) (lf 13960249412)) (node (lf 99516339626117) (lf 1990891) (lf 1135001675037114412) (lf 99516339626117)) (node (lf 1974447) (lf 68727597867123) (lf 105564793733166) (lf 1974447)) (node (lf 4362575917) (lf 3211529) (lf 16644030584) (lf 4362575917))) (node (node (lf 13221601413) (lf 102762974726248130400632852) (lf 3408255) (lf 13221601413)) (node (lf 1400995) (lf 16577847527) (lf 116561319559252) (lf 1400995)) (node (lf 64325255864341) (lf 2023543) (lf 138550545711156) (lf 64325255864341)) (node (lf 4362592311) (lf 3309861) (lf 864791190456238134) (lf 4362592311))) (node (node (lf 1006739467) (lf 66526426865737) (lf 13087703092) (lf 1006739467)) (node (lf 127005875364007) (lf 110016824868412175078228012) (lf 16643981328) (lf 127005875364007)) (node (lf 101167352135846) (lf 66528305946681) (lf 138551351017536) (lf 101167352135846)) (node (lf 680003) (lf 3473729) (lf 118756383326216) (lf 680003))) (node (node (lf 918820095354028164) (lf 8389369933) (lf 16644595832) (lf 918820095354028164)) (node (lf 11068532865973856010252) (lf 69826572574767) (lf 138548935098396) (lf 11068532865973856010252)) (node (lf 16711688377) (lf 16980541676) (lf 136353669906516) (lf 16711688377)) (node (lf 119310502125765) (lf 3359067) (lf 127553281785876) (lf 119310502125765)))) (node (node (node (lf 1138821) (lf 7449665551) (lf 3309943) (lf 16376266868)) (node (lf 237595) (lf 7047258181) (lf 1135014320159031342) (lf 237595)) (node (lf 16174817453) (lf 68727329169461) (lf 11677728814) (lf 16174817453)) (node (lf 4094074909) (lf 3457297) (lf 918820094346887196) (lf 4094074909))) (node (node (lf 1543577607) (lf 1098997070629994644) (lf 1597456) (lf 1543577607)) (node (lf 12148121765) (lf 66528037642343) (lf 138549404876924) (lf 12148121765)) (node (lf 134702591025301) (lf 69826975031351) (lf 12214599734) (lf 134702591025301)) (node (lf 8523341879) (lf 3375405) (lf 100064014630966) (lf 8523341879))) (node (node (lf 15944059559947) (lf 16644776148) (lf 13087801408) (lf 15944059559947)) (node (lf 1400875) (lf 139104396091621) (lf 1135019264605519888) (lf 1400875)) (node (lf 1515577) (lf 1121531563521933496) (lf 136352864600136) (lf 1515577)) (node (lf 97926681079912863791333380) (lf 3293509) (lf 118756651761676) (lf 97926681079912863791333380))) (node (node (lf 3154255887) (lf 193520556802136) (lf 1032227) (lf 3154255887)) (node (lf 15906218125) (lf 8523735087) (lf 100067101294636) (lf 15906218125)) (node (lf 499755) (lf 139104597409980) (lf 16107044950) (lf 499755)) (node (lf 8560262142083443769540) (lf 3375457) (lf 101166076067876) (lf 8560262142083443769540)))) (node (node (node (lf 1597587) (lf 132505178579145) (lf 3375485) (lf 1597587)) (node (lf 10478164998020038606860) (lf 15906676933) (lf 105564055797824) (lf 10478164998020038606860)) (node (lf 7717937171) (lf 139104933028021) (lf 11677974574) (lf 7717937171)) (node (lf 8389107741) (lf 3162391) (lf 9150666019036560490540) (lf 8389107741))) (node (node (lf 2617434119) (lf 12618104419557713788998) (lf 10939531280) (lf 2617434119)) (node (lf 1368103) (lf 16712081641) (lf 11677319184) (lf 1368103)) (node (lf 9002857885867424759956) (lf 136356019716278) (lf 12214845494) (lf 9002857885867424759956)) (node (lf 1441187619047702584) (lf 3457327) (lf 1117024657037197408) (lf 1441187619047702584))) (node (node (lf 42333143965709) (lf 680011) (lf 14228676692) (lf 42333143965709)) (node (lf 11745452171) (lf 139104127590605) (lf 100066027552796) (lf 11745452171)) (node (lf 66524816023605) (lf 1121530463204868280) (lf 13690994764) (lf 66524816023605)) (node (lf 5839069255) (lf 3359055) (lf 1703950) (lf 5839069255))) (node (node (lf 1543675923) (lf 843843) (lf 774708756574732316) (lf 1543675923)) (node (lf 11142328850567594852366) (lf 131407344877742) (lf 11543429164) (lf 11142328850567594852366)) (node (lf 516123) (lf 14093884496544902529086) (lf 16107044960) (lf 516123)) (node (lf 1679437) (lf 3514795) (lf 118758396592166) (lf 1679437)))) (node (node (node (lf 2483200005) (lf 7718215763) (lf 3506557) (lf 2483200005)) (node (lf 1573020) (lf 1892455) (lf 954875284275494988) (lf 1573020)) (node (lf 1482805) (lf 139104664461493) (lf 116560312827956) (lf 1482805)) (node (lf 12685058205) (lf 3473693) (lf 7822338317239982850094) (lf 12685058205))) (node (node (lf 9740205138888510980100) (lf 53332287348809) (lf 13087506460) (lf 9740205138888510980100)) (node (lf 11745419399) (lf 68727060930637) (lf 14227767312) (lf 11745419399)) (node (lf 1499191) (lf 66528440393817) (lf 12885606464) (lf 1499191)) (node (lf 1581245) (lf 3391803) (lf 14496235547) (lf 1581245))) (node (node (lf 112710479093899) (lf 8389402717) (lf 786499) (lf 112710479093899)) (node (lf 11068316684945203691532) (lf 8855504637150434525356) (lf 10469687324) (lf 11068316684945203691532)) (node (lf 12953526455) (lf 2072701) (lf 13691240524) (lf 12953526455)) (node (lf 48933166964805) (lf 3424597) (lf 101165002326036) (lf 48933166964805))) (node (node (lf 10182981059645553156114) (lf 1925351) (lf 1135014318951071772) (lf 10182981059645553156114)) (node (lf 1433773) (lf 111830139851395719213236274) (lf 138550008840236) (lf 1433773)) (node (lf 1548459) (lf 3482023) (lf 136355548954736) (lf 1548459)) (node (lf 12249124504285601153036) (lf 3178857) (lf 13960151096) (lf 12249124504285601153036))))) (node (node (node (node (lf 548871) (lf 1062963875027648652) (lf 3482023) (lf 118760409858116)) (node (lf 117110136348821) (lf 1925283) (lf 864786796906020910) (lf 117110136348821)) (node (lf 16174817455) (lf 66528306159701) (lf 112161863598126) (lf 16174817455)) (node (lf 4362575901) (lf 3227913) (lf 16912466044) (lf 4362575901))) (node (node (lf 11074183301) (lf 134704470204565) (lf 3473791) (lf 11074183301)) (node (lf 1466531) (lf 16577781959) (lf 1135023667417153620) (lf 1466531)) (node (lf 134702591025331) (lf 66528440377431) (lf 12080627764) (lf 134702591025331)) (node (lf 4362592303) (lf 3162407) (lf 8855337975369133785142) (lf 4362592303))) (node (node (lf 11476770955) (lf 66526963769417) (lf 12214362166) (lf 11476770955)) (node (lf 1515685) (lf 139104396091627) (lf 16912449552) (lf 1515685)) (node (lf 1107986675685277862) (lf 136905775554793) (lf 12885934144) (lf 1107986675685277862)) (node (lf 1614019) (lf 3506497) (lf 101164465455116) (lf 1614019))) (node (node (lf 918828891447050372) (lf 6241755165) (lf 16912769148) (lf 918828891447050372)) (node (lf 11611234445) (lf 7584210991) (lf 10470015004) (lf 11611234445)) (node (lf 1116998273120780468) (lf 139104597409980) (lf 138552693194836) (lf 1116998273120780468)) (node (lf 119311039013063) (lf 3391835) (lf 135249863294996) (lf 119311039013063)))) (node (node (node (lf 1597573) (lf 183625824419910) (lf 3449251) (lf 16510484598)) (node (lf 1286173) (lf 7047258149) (lf 95668451393582) (lf 1286173)) (node (lf 1974465) (lf 136905641320629) (lf 131953073193006) (lf 1974465)) (node (lf 8389107765) (lf 3490065) (lf 85770363469852) (lf 8389107765))) (node (node (lf 2617319431) (lf 134154714382484) (lf 89620666875920) (lf 2617319431)) (node (lf 12148056197) (lf 13282196222757368004680) (lf 138551552360572) (lf 12148056197)) (node (lf 134702322458773) (lf 113039213253971786519593014) (lf 131953610063926) (lf 134702322458773)) (node (lf 8523341871) (lf 3391789) (lf 1080969471202164800) (lf 8523341871))) (node (node (lf 15944059559941) (lf 16644776136) (lf 13423370312) (lf 15944059559941)) (node (lf 3154485291) (lf 139104396091597) (lf 94568469331996) (lf 3154485291)) (node (lf 35737953558581) (lf 1121531563521802424) (lf 13422805064) (lf 35737953558581)) (node (lf 117111747322053) (lf 3391821) (lf 9932275726) (lf 117111747322053))) (node (node (lf 9346855575561) (lf 193520556802136) (lf 1335422) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 131957436268774) (lf 105564659515436) (lf 8707709974640019669132)) (node (lf 499739) (lf 1720444884832141422) (lf 16643981398) (lf 499739)) (node (lf 8560262142083443753096) (lf 3408225) (lf 13959987236) (lf 8560262142083443753096)))) (node (node (node (lf 7158066364012550996100) (lf 16107839692) (lf 3391869) (lf 7158066364012550996100)) (node (lf 10537312397) (lf 15906676901) (lf 1080969474624847936) (lf 10537312397)) (node (lf 12282405043) (lf 136905641205941) (lf 100067638165556) (lf 12282405043)) (node (lf 12953559221) (lf 3277079) (lf 1116987274044571692) (lf 12953559221))) (node (node (lf 13355786375) (lf 12617969311018801217558) (lf 13087014928) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 16712016073) (lf 12080021520) (lf 10847144907794593103878)) (node (lf 9002839869819446395028) (lf 136356019617974) (lf 109964048269376) (lf 9002839869819446395028)) (node (lf 175926223028284) (lf 3522863) (lf 12348489755) (lf 175926223028284))) (node (node (lf 42334217707533) (lf 12765696388744587329562) (lf 704579) (lf 42334217707533)) (node (lf 15772016811) (lf 139104127393965) (lf 105563585773596) (lf 15772016811)) (node (lf 1405189058262908980) (lf 1024123) (lf 131955086458956) (lf 1405189058262908980)) (node (lf 127007083520135) (lf 3457359) (lf 14496235534) (lf 127007083520135))) (node (node (lf 11946590355) (lf 942147) (lf 878297595318222876) (lf 11946590355)) (node (lf 11745452199) (lf 202317723713644) (lf 11543511084) (lf 11745452199)) (node (lf 1007679) (lf 3187075) (lf 16643981408) (lf 1007679)) (node (lf 59928551710733) (lf 3539297) (lf 107764488110136) (lf 59928551710733)))) (node (node (node (lf 4630814725) (lf 1744981) (lf 3539325) (lf 4630814725)) (node (lf 303139) (lf 7047274535) (lf 112161125564492) (lf 303139)) (node (lf 29140480991253) (lf 139104664330421) (lf 12080382004) (lf 29140480991253)) (node (lf 16980091061) (lf 3490077) (lf 95665968119854) (lf 16980091061))) (node (node (lf 1188989884648439812) (lf 66526963769431) (lf 13087637548) (lf 1188989884648439812)) (node (lf 15503581351) (lf 68727060930605) (lf 704528) (lf 15503581351)) (node (lf 65424767508519) (lf 66528440393785) (lf 12885688384) (lf 65424767508519)) (node (lf 565315) (lf 3522875) (lf 107761266884616) (lf 565315))) (node (node (lf 112710479093893) (lf 6510321693) (lf 1597536) (lf 112710479093893)) (node (lf 11068532865973856059428) (lf 1957999) (lf 10469769244) (lf 11068532865973856059428)) (node (lf 136902151184567) (lf 14020088513050675216444) (lf 14227783764) (lf 136902151184567)) (node (lf 40136939708425) (lf 3359063) (lf 107762072190996) (lf 40136939708425))) (node (node (lf 10182981059645553156100) (lf 1990887) (lf 107212853723164) (lf 10182981059645553156100)) (node (lf 12953444525) (lf 16443662515) (lf 11543756844) (lf 12953444525)) (node (lf 1466539) (lf 3514795) (lf 138554572243056) (lf 1466539)) (node (lf 130306155323533) (lf 3195245) (lf 130854232637496) (lf 130306155323533))))) (node (node (node (node (lf 548883) (lf 129756332400780) (lf 3506547) (lf 118760544075846)) (node (lf 954862087049461892) (lf 8929278100447367282850) (lf 95668451147822) (lf 954862087049461892)) (node (lf 1581229) (lf 68727597867093) (lf 116559910174766) (lf 1581229)) (node (lf 8389140541) (lf 3244301) (lf 783712103512260636) (lf 8389140541))) (node (node (lf 13221666949) (lf 134154915848388) (lf 3506559) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 15503777959) (lf 10939777120) (lf 10773348927598900822020)) (node (lf 134702322573477) (lf 69827109511255) (lf 105565330604086) (lf 134702322573477)) (node (lf 8523358271) (lf 3211559) (lf 9298059833138968330294) (lf 8523358271))) (node (node (lf 11409653899) (lf 136903762026697) (lf 12886237248) (lf 11409653899)) (node (lf 1351817) (lf 139104127639757) (lf 1032208) (lf 1351817)) (node (lf 135252279746738) (lf 136905775554777) (lf 13422477384) (lf 135252279746738)) (node (lf 1630403) (lf 3522881) (lf 107761535320076) (lf 1630403))) (node (node (lf 918828892453707914) (lf 8389369885) (lf 16912449603) (lf 918828892453707914)) (node (lf 15906218155) (lf 7449960495) (lf 95669054717996) (lf 15906218155)) (node (lf 516157) (lf 16980541628) (lf 14228111444) (lf 516157)) (node (lf 119310502109321) (lf 3440987) (lf 1703958) (lf 119310502109321)))) (node (node (node (lf 1597575) (lf 183625824419854) (lf 3187075) (lf 130856380121176)) (node (lf 10478020865789331144716) (lf 6778560549) (lf 107214464090164) (lf 10478020865789331144716)) (node (lf 1466419) (lf 134706483601589) (lf 136351119769646) (lf 1466419)) (node (lf 4094009373) (lf 3522833) (lf 7379517379178834346028) (lf 4094009373))) (node (node (lf 1543626759) (lf 65426781003847) (lf 105564055535632) (lf 1543626759)) (node (lf 125906229502117) (lf 16712016103) (lf 10469212176) (lf 125906229502117)) (node (lf 6936804533563976614036) (lf 136905775538359) (lf 136351656640566) (lf 6936804533563976614036)) (node (lf 1581121) (lf 3457325) (lf 105561572769856) (lf 1581121))) (node (node (lf 24740152582149) (lf 136354006204616) (lf 13691805772) (lf 24740152582149)) (node (lf 11745468587) (lf 139104396091565) (lf 95667980976156) (lf 11745468587)) (node (lf 66524279136309) (lf 9187586568371679461560) (lf 116561923440716) (lf 66524279136309)) (node (lf 8412670170696942895236) (lf 3457357) (lf 180238) (lf 8412670170696942895236))) (node (node (lf 149534722342924) (lf 23623114844) (lf 1032259) (lf 149534722342924)) (node (lf 1433647) (lf 131957436268718) (lf 112161729380396) (lf 1433647)) (node (lf 1007677) (lf 1720444884832141374) (lf 16912449622) (lf 1007677)) (node (lf 630859) (lf 3473761) (lf 101166210285606) (lf 630859)))) (node (node (node (lf 872488965) (lf 16107839688) (lf 3416479) (lf 872488965)) (node (lf 103364630315148) (lf 16443547845) (lf 1135012670153392192) (lf 103364630315148)) (node (lf 12148170899) (lf 136905641074869) (lf 105565196386356) (lf 12148170899)) (node (lf 16980123837) (lf 3293463) (lf 810743596881182766) (lf 16980123837))) (node (node (lf 13356032135) (lf 1777753) (lf 136352529055760) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 16040960235) (lf 12885426192) (lf 10847144912192639614982)) (node (lf 9002857884217955877012) (lf 135805928259766) (lf 112163071557696) (lf 9002857884217955877012)) (node (lf 175926223028280) (lf 3178809) (lf 13153894427) (lf 175926223028280))) (node (node (lf 42334217805837) (lf 6510321749) (lf 1597526) (lf 42334217805837)) (node (lf 1417261) (lf 9298240007368016167116) (lf 112160655638556) (lf 1417261)) (node (lf 12416639157) (lf 1040507) (lf 136353133035596) (lf 12416639157)) (node (lf 126457193447558) (lf 3539279) (lf 15972810766) (lf 126457193447558))) (node (node (lf 1220629) (lf 106994141370981130044981282) (lf 1080953531236483100) (lf 1220629)) (node (lf 16040452267) (lf 202317723713640) (lf 131952938975276) (lf 16040452267)) (node (lf 94905178124558540946620442) (lf 3195139) (lf 16912449632) (lf 94905178124558540946620442)) (node (lf 59928551661581) (lf 3162467) (lf 972891881070067768) (lf 59928551661581)))) (node (node (node (lf 10000375941) (lf 64327135158293) (lf 3359103) (lf 10000375941)) (node (lf 319523) (lf 7449927719) (lf 112163273048140) (lf 319523)) (node (lf 31339638464533) (lf 134705544077493) (lf 131953475846196) (lf 31339638464533)) (node (lf 16980091053) (lf 3178789) (lf 1080962874132398132) (lf 16980091053))) (node (node (lf 13490004103) (lf 53332287332425) (lf 13087653934) (lf 13490004103)) (node (lf 12282290311) (lf 62129722466349) (lf 786448) (lf 12282290311)) (node (lf 65424767508503) (lf 66528440295481) (lf 131954281152576) (lf 65424767508503)) (node (lf 581699) (lf 3375425) (lf 108860778528776) (lf 581699))) (node (node (lf 112711552966797) (lf 8389369941) (lf 16107724912) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 62129856897071) (lf 131951865233436) (lf 11068532857727317475340)) (node (lf 16711622839) (lf 14020088513050138345532) (lf 14227865684) (lf 16711622839)) (node (lf 48933166964745) (lf 3424599) (lf 13959856148) (lf 48933166964745))) (node (node (lf 99516339626131) (lf 1892547) (lf 864785697394393132) (lf 99516339626131)) (node (lf 16174669997) (lf 135256306770098) (lf 98967723868206) (lf 16174669997)) (node (lf 12617924778) (lf 3547567) (lf 16107159664) (lf 12617924778)) (node (lf 130305886822541) (lf 3285391) (lf 108864805060676) (lf 130305886822541))))) (node (node (node (node (lf 77978150488493595035746308) (lf 129756131000460) (lf 3252619) (lf 14497218648)) (node (lf 1252030384766599174) (lf 7315726437) (lf 1135002774548742190) (lf 1252030384766599174)) (node (lf 1974445) (lf 68727597867061) (lf 11677646894) (lf 1974445)) (node (lf 4094074925) (lf 3408145) (lf 9298023790048298139676) (lf 4094074925))) (node (node (lf 1006706695) (lf 118761551593620) (lf 3539327) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 9076870068535266164902) (lf 1135039060579942512) (lf 88255274414894044026257412)) (node (lf 134702322573461) (lf 69827109511223) (lf 112162400469046) (lf 134702322573461)) (node (lf 4228309039) (lf 3260711) (lf 1080963973644025910) (lf 4228309039))) (node (node (lf 1155085) (lf 14564360392) (lf 12885450816) (lf 1155085)) (node (lf 1044936279761125512) (lf 139104127639725) (lf 1135012667535654928) (lf 1044936279761125512)) (node (lf 135252279746726) (lf 136905641238745) (lf 13422559304) (lf 135252279746726)) (node (lf 1613893) (lf 3547567) (lf 13959790604) (lf 1613893))) (node (node (lf 918828892453707908) (lf 193520556802136) (lf 16913031292) (lf 918828892453707908)) (node (lf 11611185293) (lf 7449927727) (lf 98967589650476) (lf 11611185293)) (node (lf 499763) (lf 16980476092) (lf 786518) (lf 499763)) (node (lf 119311039013001) (lf 3318163) (lf 14496235542) (lf 119311039013001)))) (node (node (node (lf 1597579) (lf 183625824387086) (lf 3219847) (lf 135254426697816)) (node (lf 10478164998020038606868) (lf 16443613413) (lf 1135014320561684532) (lf 10478164998020038606868)) (node (lf 3691421747) (lf 139104933028053) (lf 138550143057966) (lf 3691421747)) (node (lf 8389107757) (lf 3178773) (lf 9297978762848117375020) (lf 8389107757))) (node (node (lf 2617368583) (lf 65426780905495) (lf 116561319460880) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 16712016101) (lf 11543085072) (lf 8412526040113556504708)) (node (lf 9002857885867424759972) (lf 136905775440055) (lf 138550679928886) (lf 9002857885867424759972)) (node (lf 1441187619047702584) (lf 3359023) (lf 1117009264277127252) (lf 1441187619047702584))) (node (node (lf 24740957921293) (lf 761931) (lf 14227767363) (lf 24740957921293)) (node (lf 15772000427) (lf 132507057627309) (lf 98966515908636) (lf 15772000427)) (node (lf 66524816023607) (lf 1121531562716496056) (lf 13690912844) (lf 66524816023607)) (node (lf 8412670172895966150788) (lf 3490125) (lf 12348489742) (lf 8412670172895966150788))) (node (node (lf 149534722342920) (lf 23623114840) (lf 1597566) (lf 149534722342920)) (node (lf 11142328850567594852390) (lf 131957436235950) (lf 116559775957036) (lf 11142328850567594852390)) (node (lf 516139) (lf 1720444884832075838) (lf 1032278) (lf 516139)) (node (lf 876619) (lf 3490145) (lf 13960003622) (lf 876619)))) (node (node (node (lf 1409359877) (lf 5839167571) (lf 3441021) (lf 1409359877)) (node (lf 1581213) (lf 16443547813) (lf 105564056043584) (lf 1581213)) (node (lf 16308936883) (lf 139104664461525) (lf 112162266251316) (lf 16308936883)) (node (lf 12685058221) (lf 3391773) (lf 819750796135940142) (lf 12685058221))) (node (node (lf 108862792335495) (lf 53332287348821) (lf 10469531676) (lf 108862792335495)) (node (lf 12282355879) (lf 1941613) (lf 13690830864) (lf 12282355879)) (node (lf 9002857885867424645268) (lf 2039929) (lf 116561118134336) (lf 9002857885867424645268)) (node (lf 175926223011896) (lf 3359035) (lf 13288128539) (lf 175926223011896))) (node (node (lf 81000833945388945089052676) (lf 6510321741) (lf 1335392) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9298240007368016167084) (lf 116558702215196) (lf 24741897609229)) (node (lf 136901614297269) (lf 1007731) (lf 138552156323916) (lf 136901614297269)) (node (lf 1646665) (lf 3391829) (lf 91269397528596) (lf 1646665))) (node (node (lf 46732801187861) (lf 1990885) (lf 1080971123422527516) (lf 46732801187861)) (node (lf 130853629149350) (lf 202317723697256) (lf 136350985551916) (lf 130853629149350)) (node (lf 1548467) (lf 3219847) (lf 1032288) (lf 1548467)) (node (lf 12249052438445024641036) (lf 3195235) (lf 1071971072872398904) (lf 12249052438445024641036)))) (node (node (node (lf 11074117765) (lf 102762974726248130400632900) (lf 3383707) (lf 11074117765)) (node (lf 1351843) (lf 7986798631) (lf 1117004870861127756) (lf 1351843)) (node (lf 64325255864357) (lf 9298262528114529304756) (lf 136351522422836) (lf 64325255864357)) (node (lf 16980091037) (lf 3195173) (lf 98964503003188) (lf 16980091037))) (node (node (lf 109960357789828) (lf 66526963769429) (lf 12080144436) (lf 109960357789828)) (node (lf 100617059360903) (lf 68726792233005) (lf 16107044880) (lf 100617059360903)) (node (lf 65424633159703) (lf 66528440164409) (lf 136352327729216) (lf 65424633159703)) (node (lf 614467) (lf 3408193) (lf 13959757832) (lf 614467))) (node (node (lf 774704907278172292) (lf 6241820701) (lf 16643981379) (lf 774704907278172292)) (node (lf 11068532865973856059404) (lf 8523751535) (lf 136349911810076) (lf 11068532865973856059404)) (node (lf 16711622837) (lf 139104664527037) (lf 131955623329876) (lf 16711622837)) (node (lf 48933166948361) (lf 3490135) (lf 118757188632596) (lf 48933166948361))) (node (node (lf 117110136283283) (lf 1892515) (lf 94568939520044) (lf 117110136283283)) (node (lf 1581231) (lf 2007157) (lf 100067235512366) (lf 1581231)) (node (lf 4362575925) (lf 3178761) (lf 138555109113976) (lf 4362575925)) (node (lf 129756332400836) (lf 3375473) (lf 972891881875374148) (lf 129756332400836))))))
set_option maxRecDepth 524288 in
private def p11233 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xec2055c33104c501ee055812c80f30b2c1b3400180f6000403c40a3814618f2067c0cf02f902b60cb80ad062604ba1d8c3bf03650eb61328191075a023a130c0b307620982070c08101c118b6034826503690eb6200833c87330eb41cc40e781ce04ca03ec07d0102004a1cbc573029e14a2198c39703650afe0cc833084c3098415f862c8c8b05ec0bc83ba8c8702e401e80c68c8305ec0bc812e8c7f02e407b463d822a004a31dc1cb04490eee05083bb02f903ae075813483d700840e741e983f6084a0eac1eb03d200cc0ea46398106025231ac571076a1542316c05303f10ee612283b884530cf403a82ff0451188e1be81b28c3b026420fc1970106017404a43b585720ed21f1c24501060ee60e58228865f0ee41328401083d0306142832d0182050a075c17b01d50cb6196832f05090f7e0d583de86df0d543164357862a0f8a14dc1ab06dd090e121829a85f30d5c17c43cb83520f2a1b1c19b06c502460c8809087ef09741fb4223852a088a2e6c25704d90f8e08980830c390e160c882650716104c04783e30679050605b814084c7098c1c2440784d60db62e6836c86c70c441b1409184ca0242169c2d306cd0e1602880908447009411140c3818604c21b2c30f06c90e0e203835c80af015c1c28382874309940c8835c82a70e840a9461d82ae04c214bc023052d01960cd80648c330d54044825b06fd0a5e09582968bab17341354333819601a40d582e90665151612d841e884f096c20f862504d90e361c683f281c3016c04a40dd81c205a406e441f831a013c0484203842a080a20bc30f082b067c1b2440b8302102a14bc297015d103e10b8252828f02dc0a3439b87360db21d9c19506cd03c607883b304190f8e03a83e2876b09841ae410f86aa0c9c08783b506d910361d780f084cf095411f826685270a5c14983688817032c06f4405833e0d9a059c261016507e60f681f888070c441b243ff834a0ff616f83dc817f02fc0a043fb834a0db21fcc2e90ba90fde0c5830906b50dbe170836e87e3044c09840bd817a05021f7c61906b90f9e16f836e87cb0c941b643e385fe04c21f0c1ed04190f7e17083dd87fe0dba144c2a105110f6611d826e87af0ba41b743cf86de0f4c106430584ba0c141ad43cd8c460d6a1e5c32906d90e8e0d4832706d907de1d181f687670ecc1ea43a387460e621e3c3df08490ec61d88418853f0a7c1d480de807300540138038828b044c0a243c584d60dfc1f543bb81a60a12111c223039d0bae2bc823b0ad10a26175833480ff08ec25d407380fe01ca072c28901c90a6e11d854482ef104c1dc405f851e017a015c02b02ed06d60c681b481cb0a6c07240678056019a059c3530c69023e044808e814f026c05340a581360292048c08901210236044808c813b0274059437186aa0dc21b6c35506d90dae1aa836a87730d4c30e430786a60c1a1adc35306b50d761a9835c86df0d541b7438d878e0e321dbc3f107dd0ec61f883ce872b0f9c1ca43a388060f321c4c40307110dfe20a837e82eb10540ba4391882a0f2a129c41f04a50be620282f884a70f84129437f87c6094a0bac3b902e90a0614082d6815f027c05741cf8386073a19ec19107890aae0bd814281cb0cf407283a305550d7e1f582d5882a0f5a01cc06b00710a96118825307ba102c1f24035806a0a92033c1210676019a09dc40f07f5019e09d806701c90a7e20f83b702e907360e181cc84eb10341c840e5813a0a7a071c40f07ee09d202fc2d505b20d7c072401d803a024c02180e300bd0a7e14f837e8727034c0be40b5813a0a7c09f80b485df01c40434177813a02cc177803a826f0ff41c94133826e05dc09943ad88060eb2199c0f106aa0ec2198c083026109ee198827b06650ed62138175078e0eea1bfc13b01690bbe177837e87470bbc1fc41c9843e105c20583d882a706ec0e440e581ca05f2033c153074610341da406586360d92004c0650012019a317c62f04d518ae0d1862a8c6f0d54192836a8c6b063c15f835c8c67061412c863184da18be0d9837787de0fc41e14375861e0da2003c381000e0ddc1ba462d84da0dbc2e6c61707d100a601480270b9918ae0c281b28c53060430a439f881e0e7a18fc0f302f90bee092829705f60c7a211c29305b10f4e21183d28c4f022c04c41d5838a0752203c41d04d90a960e282a503a90e16203838482c305842c043d1883e0f421edc3e9083e0f6a312c38b07d50eae20a83aa883b104c1f543df87e20f7a1e4c543012e138a1d0c3c907ce0e82183c30703160d6a15ac2b505ad0ffe1ff82f285d709ec14082ea880306dc20c43ff883a107c1ff437986f2100230ec18d0c39188e30b84108c430d5416f836a81430284051817c8c2b0d5416f86148c3f06741698368878b0d4c1e24397877e0e2e20a839686f70f0c036837b0715187613282bb06b9186e0448265011d186620983be87eb065c05480ea878b09941ad42ef881a0e8a176c2ed04f20bba0d7c1af06fb0df41e243b386fa0eca1b9c37307ea09d21d8c3b106dd108e20184228763108c20183b0875f107c1d74413882a104a30bc41f083918560d2836f0c2706cc1cdc41d083e0ef21c3c183011206cc02783c3012206de1bd839a836b0224027809100da0e5c20a838682cb06dc0b281b48c23022412d8183011d) (ReplayFast.packedGroup 6 0xfe1f5841307ed0036225800b03ae003401f80608123004400581c3044a0212044c30f013901860e181c5014d006622d801908a201840ef823507d609ba00cc2650032116c11e826f07d60e2c20d8413067a08741f483530112094c0f683a1056e024402381c3040e113200cc01908b501860e18226803309941368019089a070c1f5838b082602441d08047056e081a00cc01900c20fac1c58413012207d41d0406184ca09b200cc061089606441328011001a002c0e1800f01d6006411483eb04da126c21981ed04c601440fb401981d600640c882650942126413683eb0716098c21740eb8032112c13280eb03e60cf420c81b7076e106c03a82d704da12820f9c01901d60bfc04e845081d7112c00c8061048a114200cc3830896099408681f30422006413683eb0716104c20d8091067a0e8403a804705fe0adc220845d08520cbc075843a83e70994044835308b609b41f483eb0716104c20d8091067a0e8410e825303e61132113c227013908a6122822880c3116c0c88265038609b41f5838b0826077c04883a1008e0adc1038061060a10bc131849880c310d4045800b0386003c030849f00a217121d1c3eb04d90e0e0e1860085c306940d840198866006424642bb88c208ec22a423f88a208fc23042298716104c114841a844f089c17f80750759077e0e1838b0826106c19e807505fe08aa0eec3db04d1076e0d2825907050766170836e831f063c15d82f6814f029c2de85fd03be1812053c0a70b82076c30140a783b207742dd401b8036029a198c3310c210b7616e83fa873f0854303439b8aa613d402a84dc81d7065c05480ea872f06140d2826d07d20fac1f9861708260df41fd835b03620c8417f814906990e0e0c2826b080e0fac1f9841306fa102c19d81b086f7061415d83ef09390db616f826d06cf0bcc1bc83ec855305441544361832a01e20acc15907850d5e12d84ac863f06b404c4317829e0aa615483d885a30b4418b8368863308ec135408f8312023a186c31507c50bf60cc8356821f06a408742f784b20e0a0fec25904b611e20f5c1fd03d50b760d7842485b30db413642d384d60f6c11942c7834a18c2155c26f05530ddc0b2429f834a0dba14ec1990c71090e08b8242836b096c0da429784ae09542cc428b84b20954251425d830a097212fc19900fa0252126c1a50c5d069e29b82370a71028e0d281a6813f06640518131025e027c03e4073822a01ca121c30d05f901fe03f84c083d70a440f54241848208ec11f855a848315ac11b8560840b06040c2848084070664050863d02f906be1db826c834f06141fa840a833b14dc11f853e82eb090c2b582390a9105661db826e82a7024c101413580d204d20a1c17f0c2904a60ca8364811b15dc0468143025206942b88405056e0ff20a1c1290aea06141d1413585d20f82094c5a70119048e0ce82d28237081c08d820482430b7415482f48237072c10a40ab830602aa086c0c308020fda079c0a5035d023604c8105011903be0d28151036103761de861707c9036e1bd8164811b026407f808c81630c3c1b0408d813213cc08582c70162142406d80190a3602342bb40db834e165c0d4859a8163036c058857703561422058c159009e06340448195003203742ce859f0b2a0b841aa80cb01e6037c14f83a9021a185c1d780ef0162050a079c2b706cd03762bb8509011b0d5402780cb011a10842c5408d831a02241c583ab02ea023408d80d8814b064405240db813215d407f84db09e618b428440d181e60aaa064c1ab07ad030e0c4825f00ee023a052c38b0826186c090833c813b070c112405f834a0f9a026c18101b500be061813480330f1c0a0805f078e03442d4824d0202066c20a8311080a0adc032831907ba03b408c839702ca0efc1e083ab06f20b642798019012a04a409382970b8605f418f85e901ea01342f685cf0bf60a74017809d074a15c417b839f0516029200cc1f1056e0464023809303f607f406e839b019205f409185d9048217cc00c81d7051a054a16cc2d904260e4c09185f887bb16b42d582df07ba06a42d08141822605540a0439b8302037a193c1a1064e0e6c0b2424d8b520262120c24d048217d2294c19b06360da2120c5730aba09042a34397872e14ea068c0d102aa0f1c0688113028103462ba85290b5214ec2bb8185034206cc1de86170796159a022c0d100b20112031c063012916a607f83c685af072c113428f851e0b5a060c11306260c2c06044038336100a0a9c1530149169e04b853a81c3066407043c780be142427983330aed02061e3823080f70664040807a8b170a6c2b8449d830206ca15fc31b057d126e24d849d00251616089817c883f0b2c1b443998732037a163c5850666162a12ec1a50365069e0d381ab0b51001e003803a80bf0974083805f058d01b6034806c858f041404c405f832e0b4c20a8405058e03a402f81270129106e0c8861a86e306ac1f2425d84ba041429d414382860c841b8425d835a09742ba43f58c46106a1d1c6150ae109760c281070aee06940d983bd04ba057c0aa86150c2e16c41d185a684bb026408381850aee06940d983bf082602a431a805d083e157412e835d06b60adc17f864107e919260d2864783660ef430b83d6881706141ad43b186221052150c2a1066904b620581810756)) (q (ReplayFast.packedGroup 6 0x37405f41bf8b9a153a001c029000506f60d281bb84b60e1a0d8c569036214e42b7862909e1037e2e6818107d60fcc1d5837d01be05bc24e40df80a60af406f41b181f206c20dcc17f01dd06c62b38569097614e40ae8506835f0b8c1f0417384ee0a02059c25904da1074059400785620d22001c003000d038e00180e28273000c1b940bf8ace04e425d856d04b214e405f85690422141c07e84f1016a15ba05fc15d0a0e063c07c84f080fb0664089815707e202fc022807c82bb0b8c05e41398272159a09ac13507a6032209cc15d0ada12ec081856902720cbc07d84f082bb15b428384bb012e13640ae8569065e0414278415d821206d42784139812e1362078c113070903be0d28613053503460d281810c8d0206182841d04cd016e174829e80b30b7c14f4025877a0fa420881b1035e0d040e1400388da000c22c825b038206fc30c83a280230ce41ad400388b210dc001846d06aa113c12a8097088e0694318826d02d606e41f5400580b2016c00840038006001420b84648007000c22f823b08a5001604b8447030a09641a981c1037e09b41f4825302e218c2001c45308b210dc001825504b2113c2328005082e117a002c33708da034404b8446800711640de81c100060c84002400388b206f40e08003000b077411840038006119423683550102117c0cf845906ca0572001c003088611640e081bd02e608cc09e809701de111a001c0f1027200941a9845904e6001400181c104e206fc0438097072a09ac1e2844708120fac0b580ef0656104c19d835a82e7077422c4025804a1162078c0810652117c2218173089e03c421f8157028905ce22c808108be0bf421f818b012e093422340ef84b20614077416984b2071418340ef838206fc077817102e60f12012c1bd03820b4a010c19f0042029c0128223039e0a440f5415d837607040de81bf078a16d42dc85b703c2091a040c15d02e202020aec355038206f40df8325054903c60dd81c107ee0c240e440d188be06942298081838206f4192808107c902de05b815d01a203da05ec069034603c4318826d02d210341f4407b81160f22021c29d0332161402180730226055403d80bd0021003e085824f001d07562e681d18c4a07520dcc1bf03820dfa0a6c14f029a14520d3c51f029614fa09fc1a5030a076c12c81b1067e0d041e683fa821706ac060c2e906dd02d60c082c6812317c409f85e680830104048407d808201f203cc04100f10066020801880270104009401180820042018c031016902860bf82c68083010423580c104ba0f0c1db820f08ad0106050804102061112020c041018303042314041821601042498097037211d2020c0410216028407c80ff031e11f2085c041034e097423540a181420414060810b0082080c23181d10c6508160c28259058d080e08584970406124c24181d9835609640ec42038142030408284948217041c050c20502160284248410b840a042c06080a10929042e10281b9021610b404b842a821706e4101809708e2063c08584748407081410141b981160264050c1b90141081610282250182087424342058182081432484a9043a0896242847f08620ccc252421d84b2030410282c7043908860d18630843b122c2528211834e18aa107c25904d9080e24b828304fe120c178806907f107f611b862e83d7067c1b4407982ae01e200dc28d003504b60d1812c83d3053c19340f18346093c10680f107aa05a431140ef81de09aa0c1c183066106d603481b48323060412a82c6818303040c8809883ab062413141d1834a068c245406b84b201aa0e2c41d0631070e12c840a835f096413541a784b206560d783c283230654050415982ba0acc1a640c1833e0282051c1d1041d027e11c826e80df0e34037404f809e0e642a2406b830a0fbc0d94057846e085c134835f0441010604684308073010403580570071027612a826a804300840f581cf052a0da2005c00b013d0246005825e8113002c101407d801601f203cc00b0181018e00583ba80bf002c322401980160cb2009c00b050900460058012801b069c29d400b88b6064421c805f0016004411a8019013a08fc006809100c601e414582c708dd01e60c2817f091d018e0cf80628017004411a8019013a08fc237805f033201e40058369056e0ffc22e407980be004411f846f001a08d4233828b05660e5a031c00b06d202540f481c28033018c17f80110032114411b845480c70aec008401980be004411a808908de119c12c80a280230044224846f034a006421d81590939002e0cf8079001500660c8806304de0fa430b843901ba0062031c467034a018a0c8c0110c4d018e12c81c480bf004422440198022112422e805f08dd0046237801103aa025c00c812301f6064200cc063002211dc00c8123094d075622d80630022117422685cd07d2185c14d80fb0879064622d81fd03aa0644042c1ab03b1018e084801188b6025c21d8439084e10a2006c2350019003e0d582e900d20f3a005c0110016003c0cf83b101ba0d94042806283ef06a41b741f5834606ca0f9c36704dd0756255801908f5070e13e81c3056607520efc185076907160c2862e828f05740a341b78426181a0c8c47300321222077c377036103ae165840480c3069403040dd859a1012053c19f012901860bf80dd01dd) (ReplayFast.packedGroup 6 0x1592018c4e9079613ea016c0810a85009e01b81e303c2080200ac55f0c5213ba000c119000e040400a821300aa009c032803100920fcc1be80430106025c045821b0232001c2e885dd00020e3c13a80f9005205942f2827b005a01c4043813d0c1500c600a802700ca071408c8007013203ec03f4027802a092412081b6802b015408c8007013603e40a0827b002a019414e8083048601cc00280b9004e0b5c0ba802b8c1e01b4048858d0b46063c2d24027849600dc0e581e303a608ac0ff831d056a017c31f40178bf2005c2e580270062178a00bc017005500c62ed85d701ca178200ac04503e2092412085d30c1e179c034806d005a00d42f8809100620e9c09b801501260bbc2ef40158116172402080150066170204dc119000e00f607f8098806f02e401e803680db075c1cf4069849209042f38605045e183a02ac1b1023203fc003404b853a020c073404987b209b412c857e8077158c2af820f09dd00a629e84eb031e1502008c1c7040d001e00384fd002200a4003803b0326100c28784b10a22142c12c8097099a0cbc13684e507d20fac0e0861701e2015201dc4b10a22142c2868097099a096c213826d09ca0fa40e0861705be18da014c0070022025c011c1090962006e266842709c9004600380110a01000e12d826d07da0de4090823b07120fa41e883b700d20b8c0d7806d00460bd4179820d0146012402580290076000c143825103de0e0409d80e305820c04191811105f1001e003801b096502161f5815080ff084c00485c704da0e6c02883eb09aa13b40bb855680df08ec29f402184760082003c07f0022001a011c06900de09aa003c3c90136021404b80a709aa136412b800709be0dc401185d4800f029c26a825703560d8c15b83df05b213740038134814f0d8420184dd09be0f7c14d82b7084a14a41db826709ad026e04284d30a860ec4032819d0a6e09542ea80c8810b02142a1800f096902161e4809709c212b40ec84dd02120ccc26540818796149203fc01100fe13140d582e904b60dba03fc00f036a13ec082854280d708dc2b24055879613fa011c23b09b1004600884fd004600442584023802201ac02a850d0046070418f84150636048c14b8511064a0b72011c50d00461334272851103d202d427f8255019e1412011c02309c90156008806b0a1a0c7c287818504b218c404081a10a0a010c27f4023837a1442008c0110966004400dc00f0a45004600d801100d606b401181b1063e048c25b825703da173411083e902da05ac20780850971008e0d1831f00fe008c12a84b90a520a7415b8047025a12ba011c0230c5d00861928406803701540e080d5002201ac18f81070246084c04282490482008413785ff07e60edc054837d0bd607d404d828d0036059c1ce80bd02ba0b9417381390abe15e4181832304320be2042c52901d20a7202ac06b00220c7c0d181ad00aa0044035831f015602140538255001e1592053c0a7001e13ea053c195014d02160d6852900860a7415b8085036102ae05580ad014e0f0c1db826d04aa003c2d740ad801e164a055c19b063614a414e841f056e011c096815d0b2101560d880550156070c0d681b104760c6431783e90302185c1f284fa815714a4021829d056e0216023812d062e13a202ac4f70aaa060412b8630802301ac02a84c10986096400884c480ab01ac18f8055034618cc0ae81070af501560d186330346015427c80850ac50156021829d008e15fc297806900a902160c082550c61013e065804e80d702ac035808509fa03bc0e081c9015a140c27f85cd07d2185c1e5851081df13940c086150a21021603580ab01de055425981c9096e095c04284c482ab057405540ef8156057426284af030203ba035c0ab035a055425884b30986068c12c862b06f601ac1e184af096e0edc0e081510c3a12e20aac0ab02ba055428740ab82ae02ac28e84030af502ae0ac80ab080612ca055c19709fa068c0dd851704ae02ac31884cf0302037427341bb824603ac27381bb099d065e0d68171876202620acc4c30a1e003c2c14157842205561028510829f0adc026401f833e0a4c00f413589a20ca426c40db8a1a0c942834055829e036a029c05302020552029c5510a1215dc09a84bc80a301540298051099501562568055095d055604684bc828b077429a40f182ae03c2003c31106c6055c16482c30032001a067c11302aa0afa056c113032e033c056413f848a0562056c157015a00640a2402586aa07b416f862107ce082c116817106fd00460c281a503b604fc01283bf0c2e104c00883fa841f09641bd420389da12dc21384d483bb12d41308540839f17541b541a785be142a0c6c2b9057a163a01cc42709f5005600a803882a308dc04e40af82fe054202bc25500ad013e0c6804e80b7095c02d406b857201aa053c1a30939008e0c084ae803f02bc011801f014d00ae01585ee82a3062c0c4858681630b3405840678c1217e42f7860b0bba019c2df414d82a205342924151829a14b40a8851280b3016425f414d829a069a0e4c3110c3d071612c82570aad052e298814b0a45070e12a82570a9907060e08109036107060d880fb037e136412d856f0a0e02142b441bf812e06c62b38099017e06fc07581b0837f07042b78539037e06941f9837d093a13c20e0c0990362))) (q (q (ReplayFast.packedGroup 6 0x9bc29b8533046a0c3c31d40198012000c00a80f9000a000404b801f0a2a1494275853f029a058c0c384050b6617a42fc810f03f6035c2e14009802e000c00a801d003209540044019833e14dc006c2d106ea0b1400c8146801300740cf800500120dd415b836c801300740068005000600241908146803b101415b81bf000a01bc16f81f2802b000c00a801b81fe14f200ac1bf000a025c29a8257002a1732003c0f900050016001801d000a160c001818f0035001600380eb037e000c00380f909f601ec0008523055200142c08565061e008c0a582ab046a08e431d854a8047001c0cf857d000603e427d807b0002148c1548581000a15941ba82c5056e0c3c16880190046027c09f854a8047000c1f6837905e60b6c05b400780f6000c003801d820215f2003c559000e000c06f801b81f213ea00bc0ff000500561f483eb0c2e0f44012401384aa0052008c001003a1452007c51d0c52139a005c17f09cd001e00180ff000e130c12c84c5096a0694001800b095e0dec08084be801712d426280070986096400180fd00b1001e25d8007096a002c20b84b88017131402181a502fe005a003c043012e12ec262803b0969000e00185070006003c00880230022003c001800705da144426680130962142c0d3825b0312006c02381f7001609b427f812302b60fac287838b082602941ad808f0bee0bfc03a83b90429004604b800f8006001c0248033008200e426684b1006e096c136800f01620042024c003000e00cc2888501006e105c102850e8067000c01985048083000c00380390a16050c280403980061442019c007000614040bf8511034a005e12a81fc8027000c00384cd002e1412007c4e5099a06f428040038006003c009800303560d5c06040138006003c00982590216000a009c0970006004c01c8033059e1014261403b80c21302019c00301ba00ca01cc4af01a212d2019c4c700b61322009c003000e12d40dc84be800700ec27184c5007200cc2a181090006004c01d84e30066010419b8543000e04342b2818b04b209b41f5838b0826029420d835b00ea0bfc1dc8161042a17e2020c00706b201042b74033800e000c01d84e304b2068c019826c800700ec009858309c6096c00185430346048c27d83870989000e01d84e3000613ec21384c48007035401d80130b060d842be8049025216042718469098a000c0e040498076004c2718583000e159403b80490a86068c0c1404982460ecc27d82b7009e1312009c03b0026001a00bc0170185004e02484e30ab2004c262404984b6095c2c4403b800e00ec0c5807b04b2088201dc5830076131403d815d01d615f201dc0070ab2095c01d807a808f001c28181d50999011627384b301be145a013c2570a2d005e1c58084800b09540bf823702a2085c31882ab07d605bc01383ab05aa005c02680d9000a087a021c001096500d601a84ea8083160c0b48580807f0814290401d8a6e00742a0403d8aa618a4276403b82fe088201ac4f109f6018427b401187d2185c00880c90a86138c01a858280230fcc1be83eb015e140426685110022143a01bc5070a021444030850c8017144428680db001500d60d1803383120fac07983f2805f070c029402b838a014a013c11f023a015a00ec03f02a1005e17f811f029e07aa009c1d104d9004605282e0801708ec004c2df039d001615b80470021000600080090232001c002800b01fa03ec009814901320a7402380e906c6071413683eb07e60e441be81650a6a14f42a082b903f1004e000800500120c54025809a80170464003800901f61874002400980260024005803b001600240e280bf04da0fa430b8005012e010c0148027016a00c2005c001000a0c5408c8007013606640418043061a038410a815f005e002c099817b0172031431f828900cd0026002800103360d92002c005000204640038009020603f400e8027038a005c05a81448013046400380f9000a00240158029006e0814013402b800a00ac0048099036200040cd83110b0a07ac15b803304aa08dc01a809c8013084c0008009012e00ee0e2807e80130ec4004820300a2171a015c119000e040408c800701a60334002800102be03fc01581c504da0fac1f9841306fa05040148037030a0d740d981a10a4e063429540378aae15ec26180df09f100ae0bc817b06220d8c211812e804f13ec2ac80b30b05007608c8007020605c200bc4f909d6081427d4005800a004e08c8101000d002e022800a800b04640038001000a00f4089819900fa0e4c03c40058002057c08c800701f20004201809b03320384002801305660ab41578247039a0d2c19a811702e6054c09840138232001c04d80e1000a011400580b9000206641a88349048e0a2407b817b0262007401340058002100c08c800701fe026c0df803703320c4c185801305660ab41a1834700c604540938095000a02e401540138002100c08c800701fe026c0df80370616004c1a785d3066a0a84151860d04121812009c04506160c4c070819908060d1412380130176005a009c19900be004c1c98089024a190a00bc24704f20a3c00b81e703ca07fa00bc29903ae03b406382fb025605f407a82a703c2078c00b85be806f00340358237034a00ea01ac3e907e6185c1be802d0062127405a81a10a6100ce2af853707fe) (ReplayFast.packedGroup 3 0x1400180f9001a06fc00081a500160ef430b83cb006218a4295400d800e03ac006400b893a002c0d9400d8006001c007819f001a002400180f9000a000400984e703221462009c009000603e400280130141003e004800301f20014000800f0012000c07c8005034a05fc0d983c3076e09bc0d682eb0c5200d2003c005001206fc00d80070002000c00e80fd082e00bc05a80a109cd0076001855504ae02d407e84f6803706940008061004e0082003c00500120004003801b0142095c01e401b808a1472004c0090033040400140098006006c00a80050012006404b81bf0a4a06a40168329084a0b641db8255013e)) (q (ReplayFast.packedGroup 2 0x1600084bc80070234000c01701320064003800500060024000803e8013000c0038005001208142bd400982fe18540024003800e000c04b80288007000400180fb0a2a002402e81c1000e00442a0818b05ee0adc08d4009800e0014000802b04da0fac20980150142148428e81df0a2d001e00380eb0012) (ReplayFast.packedGroup 1 0x30202001c0008004800f041c001c00300090006004800706660004279400980021422003c0010aed))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11233 : (runProg 5 (evenMask 217) (s11233,get4 s11233 0) p11233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h111 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u75 := (R u111 (R u80 (R u79 Z757 79) 80) 111)
  have u71 := (R u111 (R u80 (R u79 Z759 79) 80) 111)
  have u95 := (R u111 (R u80 (R u79 Z760 79) 80) 111)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u125 := (R u111 (R u109 Z2320 109) 111)
  have u77 := (R u111 (R u109 Z2321 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u111 (R u109 (R u79 Z2412 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2421 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2424 79) 109) 111)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11233 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1972 u101 101) u110 110),Z3829,(R (R (R Z7747 u40 40) u64 64) u128 128)⟩,⟨Z502,(R u113 Z2515 113),Z4362,Z502⟩,⟨(R u88 (R u84 Z1234 84) 88),Z2947,(R (R Z4968 u12 12) u76 76),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u29 Z1502 29),Z3352,(R (R (R Z5055 u12 12) u76 76) u127 127),(R u29 Z1502 29)⟩⟩,⟨⟨(R u65 Z68 65),Z2159,Z3882,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2612 113),(R Z4656 u112 112),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1323,Z2999,(R (R Z4989 u12 12) u76 76),Z1323⟩,⟨(R u29 Z1554 29),Z3495,(R Z5658 u112 112),(R u29 Z1554 29)⟩⟩,⟨⟨(R u1 Z195 1),Z2256,(R (R Z4072 u12 12) u76 76),(R u1 Z195 1)⟩,⟨Z980,Z2759,(R (R (R Z4748 u12 12) u72 72) u76 76),Z980⟩,⟨(R (R Z1407 u75 75) u95 95),Z3068,(R (R Z5010 u12 12) u76 76),(R (R Z1407 u75 75) u95 95)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3617,(R (R Z6868 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R Z295 u72 72),(R u45 Z2337 45),(R (R Z4112 u12 12) u76 76),(R Z295 u72 72)⟩,⟨(R Z1121 u24 24),Z2796,(R (R Z4919 u12 12) u76 76),(R Z1121 u24 24)⟩,⟨(R u84 Z1457 84),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R Z5039 u12 12) u76 76),(R u84 Z1457 84)⟩,⟨Z1846,Z3733,(R (R Z7282 u64 64) u128 128),Z1846⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u39 Z1996 39),Z3856,(R (R (R Z7816 u40 40) u64 64) u128 128)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u49 Z2525 49),Z4416,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1242 88),Z2965,(R (R (R Z4974 u12 12) u76 76) u112 112),(R u88 Z1242 88)⟩,⟨(R u29 Z1506 29),Z3395,(R Z5164 u127 127),(R u29 Z1506 29)⟩⟩,⟨⟨(R u1 Z90 1),(R Z2186 u105 105),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u1 Z90 1)⟩,⟨(R u84 Z920 84),Z2633,(R Z4730 u127 127),(R u84 Z920 84)⟩,⟨Z1349,Z3018,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1349⟩,⟨(R u29 Z1566 29),Z3527,(R (R Z5701 u112 112) u127 127),(R u29 Z1566 29)⟩⟩,⟨⟨Z249,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z4080 u12 12) u76 76),Z249⟩,⟨Z1042,Z2771,(R Z4874 u72 72),Z1042⟩,⟨Z1413,(R Z3100 u128 128),(R (R Z5018 u12 12) u76 76),Z1413⟩,⟨Z1735,Z3639,(R (R Z7021 u64 64) u128 128),Z1735⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z4117 u12 12) u76 76) u127 127),(R u39 Z310 39)⟩,⟨(R u88 Z1137 88),(R u39 Z2807 39),(R (R Z4954 u12 12) u76 76),(R u88 Z1137 88)⟩,⟨(R u29 Z1470 29),(R (R Z3209 u110 110) u125 125),(R (R (R Z5043 u12 12) u76 76) u107 107),(R u29 Z1470 29)⟩,⟨Z1865,Z3758,(R (R Z7521 u64 64) u128 128),Z1865⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2068,Z3873,(R u65 Z32 65)⟩,⟨(R Z695 u16 16),(R u113 Z2554 113),(R Z4534 u112 112),(R Z695 u16 16)⟩,⟨(R u29 Z1273 29),Z2985,(R (R (R Z4978 u12 12) u76 76) u127 127),(R u29 Z1273 29)⟩,⟨(R u29 Z1510 29),Z3422,Z5503,(R u29 Z1510 29)⟩⟩,⟨⟨(R u1 Z102 1),(R Z2210 u47 47),(R (R Z4030 u72 72) u112 112),(R u1 Z102 1)⟩,⟨Z936,(R u84 Z2672 84),(R (R (R Z4737 u12 12) u72 72) u76 76),Z936⟩,⟨Z1356,(R (R Z3048 u107 107) u127 127),(R (R (R Z5001 u12 12) u76 76) u127 127),Z1356⟩,⟨(R (R Z1629 u16 16) u64 64),Z3540,(R Z5863 u112 112),(R (R Z1629 u16 16) u64 64)⟩⟩,⟨⟨Z262,(R u45 Z2306 45),(R (R Z4096 u12 12) u76 76),Z262⟩,⟨(R u93 Z1082 93),Z2777,(R (R Z4909 u12 12) u76 76),(R u93 Z1082 93)⟩,⟨Z1426,(R Z3104 u128 128),(R (R (R Z5024 u12 12) u76 76) u112 112),Z1426⟩,⟨(R u39 Z1770 39),Z3680,(R (R (R (R Z7151 u40 40) u64 64) u71 71) u128 128),(R u39 Z1770 39)⟩⟩,⟨⟨(R u1 Z408 1),(R u49 Z2497 49),Z4130,(R u1 Z408 1)⟩,⟨(R Z1172 u24 24),(R (R Z2839 u103 103) u127 127),(R (R (R Z4960 u12 12) u76 76) u107 107),(R Z1172 u24 24)⟩,⟨(R u29 Z1475 29),(R Z3237 u47 47),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u29 Z1475 29)⟩,⟨Z1924,Z3763,(R (R Z7617 u64 64) u128 128),Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 Z2089 45),Z3878,(R u1 Z43 1)⟩,⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z2575,Z4596,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1307,Z2990,(R (R Z4984 u12 12) u76 76),Z1307⟩,⟨(R u93 Z1532 93),Z3455,Z5552,(R u93 Z1532 93)⟩⟩,⟨⟨(R Z164 u20 20),Z2247,(R (R Z4052 u12 12) u76 76),(R Z164 u20 20)⟩,⟨(R u84 Z968 84),Z2748,(R (R (R Z4744 u12 12) u72 72) u76 76),(R u84 Z968 84)⟩,⟨Z1360,Z3055,(R (R (R Z5006 u12 12) u76 76) u107 107),Z1360⟩,⟨(R u88 (R u80 Z1646 80) 88),Z3591,(R (R Z6649 u64 64) u128 128),(R u88 (R u80 Z1646 80) 88)⟩⟩,⟨⟨Z282,(R u45 Z2332 45),(R (R (R Z4103 u12 12) u76 76) u112 112),Z282⟩,⟨(R Z1116 u24 24),Z2783,(R (R (R Z4915 u12 12) u76 76) u107 107),(R Z1116 u24 24)⟩,⟨(R u84 Z1444 84),Z3158,(R (R (R Z5028 u12 12) u76 76) u127 127),(R u84 Z1444 84)⟩,⟨Z1820,Z3710,(R (R Z7247 u64 64) u128 128),Z1820⟩⟩,⟨⟨(R Z482 u12 12),(R u113 Z2511 113),Z4184,(R Z482 u12 12)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z2916,(R (R Z4964 u12 12) u76 76),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u93 Z1486 93),Z3335,(R (R Z5051 u12 12) u76 76),(R u93 Z1486 93)⟩,⟨(R Z1948 u40 40),Z3793,(R (R (R Z7711 u40 40) u64 64) u128 128),(R Z1948 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1973 u101 101),Z3830,(R (R Z7753 u64 64) u128 128)⟩,⟨Z504,(R u113 Z2517 113),Z4378,Z504⟩,⟨(R u88 Z1236 88),Z2949,(R (R Z4970 u12 12) u76 76),(R u88 Z1236 88)⟩,⟨(R u29 Z1503 29),Z3353,(R (R (R Z5056 u12 12) u76 76) u127 127),(R u29 Z1503 29)⟩⟩,⟨⟨(R u65 Z69 65),Z2182,Z3884,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2615 113),Z4668,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1337,Z3002,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1337⟩,⟨(R u29 Z1555 29),Z3498,Z5668,(R u29 Z1555 29)⟩⟩,⟨⟨(R u65 Z226 65),Z2259,(R (R Z4075 u12 12) u76 76),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z2762,(R (R (R Z4749 u12 12) u72 72) u76 76),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1408 u95 95),Z3080,(R (R (R Z5011 u12 12) u76 76) u127 127),(R Z1408 u95 95)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3618,(R (R Z6991 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z296 u72 72),(R u45 Z2338 45),(R (R Z4114 u12 12) u76 76),(R Z296 u72 72)⟩,⟨(R u88 Z1124 88),(R u39 Z2797 39),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u88 Z1124 88)⟩,⟨(R Z1462 u76 76),(R (R Z3206 u125 125) u128 128),(R (R Z5040 u12 12) u76 76),(R Z1462 u76 76)⟩,⟨Z1849,Z3735,(R (R Z7292 u64 64) u128 128),Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u39 Z1998 39) u40 40) u47 47),Z3861,(R (R (R Z7817 u40 40) u64 64) u128 128)⟩,⟨Z671,(R u49 Z2526 49),(R Z4418 u127 127),Z671⟩,⟨(R u88 (R u84 Z1245 84) 88),Z2976,(R (R Z4975 u12 12) u76 76),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u29 Z1507 29),Z3397,(R (R Z5186 u112 112) u127 127),(R u29 Z1507 29)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z2187 u105 105) u110 110),(R Z3978 u72 72),(R u1 Z91 1)⟩,⟨(R u84 Z923 84),(R Z2652 u20 20),(R Z4732 u127 127),(R u84 Z923 84)⟩,⟨Z1353,Z3021,(R (R Z4998 u12 12) u76 76),Z1353⟩,⟨(R u29 Z1568 29),Z3528,(R Z5743 u112 112),(R u29 Z1568 29)⟩⟩,⟨⟨Z258,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z4084 u12 12) u76 76),Z258⟩,⟨(R u29 Z1044 29),Z2774,(R (R Z4906 u12 12) u76 76),(R u29 Z1044 29)⟩,⟨Z1414,(R Z3101 u128 128),(R (R (R Z5020 u12 12) u76 76) u127 127),Z1414⟩,⟨Z1749,Z3672,(R (R (R Z7052 u64 64) u71 71) u128 128),Z1749⟩⟩,⟨⟨Z354,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z4118 u12 12) u76 76) u127 127),Z354⟩,⟨Z1146,(R (R Z2834 u103 103) u127 127),(R (R Z4955 u12 12) u76 76),Z1146⟩,⟨(R u29 Z1471 29),(R (R Z3232 u47 47) u64 64),(R (R (R Z5044 u12 12) u76 76) u107 107),(R u29 Z1471 29)⟩,⟨Z1870,Z3759,(R (R (R Z7545 u40 40) u64 64) u128 128),Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z2080 u72 72) u103 103) u112 112),Z3874,(R u65 Z34 65)⟩,⟨(R u80 Z708 80),(R u113 Z2555 113),Z4538,(R u80 Z708 80)⟩,⟨(R u93 Z1281 93),Z2987,(R (R Z4979 u12 12) u76 76),(R u93 Z1281 93)⟩,⟨(R u93 Z1527 93),Z3427,(R Z5507 u127 127),(R u93 Z1527 93)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2211 u47 47),(R (R Z4032 u72 72) u112 112),(R u65 Z118 65)⟩,⟨(R Z959 u20 20),(R u84 Z2674 84),(R (R (R Z4738 u12 12) u72 72) u76 76),(R Z959 u20 20)⟩,⟨Z1357,(R (R Z3050 u107 107) u127 127),(R (R Z5002 u12 12) u76 76),Z1357⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z3543,(R (R Z6529 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z263,(R (R u45 Z2312 45) u47 47),(R (R (R Z4099 u12 12) u76 76) u107 107),Z263⟩,⟨(R u93 Z1083 93),Z2780,(R (R Z4910 u12 12) u76 76),(R u93 Z1083 93)⟩,⟨(R (R Z1437 u12 12) u20 20),(R u45 (R u29 Z3115 29) 45),(R (R Z5025 u12 12) u76 76),(R (R Z1437 u12 12) u20 20)⟩,⟨Z1801,Z3684,(R (R (R Z7157 u64 64) u71 71) u128 128),Z1801⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u105 105),(R u49 Z2502 49),Z4136,(R (R (R Z455 u75 75) u77 77) u105 105)⟩,⟨(R u88 Z1175 88),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u88 Z1175 88)⟩,⟨(R u29 Z1476 29),Z3318,(R (R (R Z5048 u12 12) u76 76) u112 112),(R u29 Z1476 29)⟩,⟨Z1934,Z3764,(R (R Z7696 u64 64) u128 128),Z1934⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2136,Z3879,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2579 49),(R Z4602 u112 112),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1315,Z2991,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1315⟩,⟨(R u93 Z1533 93),Z3456,(R (R Z5580 u112 112) u127 127),(R u93 Z1533 93)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z2248,(R (R Z4064 u12 12) u76 76),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z969 84),Z2749,(R (R (R (R Z4745 u12 12) u72 72) u76 76) u107 107),(R u84 Z969 84)⟩,⟨Z1369,Z3056,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1369⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3596,(R (R Z6847 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨Z291,(R u45 Z2333 45),(R (R (R Z4104 u12 12) u76 76) u112 112),Z291⟩,⟨(R Z1117 u24 24),Z2787,(R (R (R Z4916 u12 12) u76 76) u112 112),(R Z1117 u24 24)⟩,⟨Z1446,(R Z3181 u64 64),(R (R (R Z5036 u12 12) u76 76) u107 107),Z1446⟩,⟨Z1822,Z3716,(R (R Z7256 u64 64) u128 128),Z1822⟩⟩,⟨⟨(R Z485 u12 12),(R u113 Z2512 113),(R Z4188 u127 127),(R Z485 u12 12)⟩,⟨(R u88 Z1229 88),(R u113 Z2928 113),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u88 Z1229 88)⟩,⟨(R u93 Z1493 93),Z3337,(R (R Z5052 u12 12) u76 76),(R u93 Z1493 93)⟩,⟨Z1966,Z3811,(R (R Z7729 u64 64) u128 128),Z1966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1974 u101 101) u110 110),Z3840,(R (R Z7781 u64 64) u128 128)⟩,⟨(R Z509 u76 76),(R u113 Z2521 113),(R Z4402 u112 112),(R Z509 u76 76)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z2958,(R (R Z4972 u12 12) u76 76),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u29 Z1504 29),Z3375,(R Z5110 u112 112),(R u29 Z1504 29)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2183 u105 105) u110 110),Z3885,(R u65 Z70 65)⟩,⟨(R Z907 u20 20),(R u113 Z2617 113),(R (R Z4706 u112 112) u127 127),(R Z907 u20 20)⟩,⟨Z1342,Z3005,(R (R Z4991 u12 12) u76 76),Z1342⟩,⟨(R u29 Z1557 29),Z3500,Z5670,(R u29 Z1557 29)⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u101 101),Z2282,(R (R Z4078 u12 12) u76 76),(R (R (R Z244 u71 71) u77 77) u101 101)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z2768,(R (R (R (R Z4750 u12 12) u72 72) u76 76) u127 127),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R Z1409 u75 75) u95 95),Z3081,(R (R (R Z5015 u12 12) u76 76) u107 107),(R (R Z1409 u75 75) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3619,(R (R Z7000 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z297 u72 72),(R u45 Z2339 45),(R (R Z4115 u12 12) u76 76),(R Z297 u72 72)⟩,⟨(R u88 Z1125 88),(R u39 Z2803 39),(R (R Z4952 u12 12) u76 76),(R u88 Z1125 88)⟩,⟨(R u29 Z1468 29),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u29 Z1468 29)⟩,⟨Z1859,Z3737,(R (R (R (R Z7376 u40 40) u64 64) u75 75) u128 128),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u39 Z2001 39) u40 40) u47 47),Z3866,(R (R Z7829 u64 64) u128 128)⟩,⟨(R Z692 u16 16),(R u49 Z2532 49),(R Z4452 u112 112),(R Z692 u16 16)⟩,⟨Z1254,Z2982,(R (R Z4976 u12 12) u76 76),Z1254⟩,⟨(R u29 Z1508 29),Z3399,Z5444,(R u29 Z1508 29)⟩⟩,⟨⟨(R u1 Z99 1),Z2203,(R Z4006 u72 72),(R u1 Z99 1)⟩,⟨Z927,(R u84 Z2663 84),(R (R (R Z4733 u12 12) u72 72) u76 76),Z927⟩,⟨Z1354,Z3029,(R (R Z4999 u12 12) u76 76),Z1354⟩,⟨Z1606,Z3531,(R (R Z5746 u112 112) u127 127),Z1606⟩⟩,⟨⟨Z259,(R (R Z2294 u76 76) u112 112),(R (R Z4088 u12 12) u76 76),Z259⟩,⟨(R u93 Z1070 93),Z2775,(R (R Z4907 u12 12) u76 76),(R u93 Z1070 93)⟩,⟨Z1417,Z3102,(R (R Z5022 u12 12) u76 76),Z1417⟩,⟨Z1762,Z3675,(R (R (R (R Z7067 u64 64) u71 71) u75 75) u128 128),Z1762⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R Z4119 u12 12) u76 76) u127 127),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1148,(R (R Z2837 u103 103) u127 127),(R (R Z4957 u12 12) u76 76),Z1148⟩,⟨(R u29 Z1472 29),(R (R Z3234 u47 47) u64 64),(R (R (R Z5045 u12 12) u76 76) u107 107),(R u29 Z1472 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z3761,(R (R Z7587 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z2081 u72 72) u103 103) u112 112),Z3875,(R u1 Z36 1)⟩,⟨(R (R Z722 u77 77) u110 110),(R u113 Z2556 113),Z4546,(R (R Z722 u77 77) u110 110)⟩,⟨(R u93 Z1286 93),Z2988,(R (R Z4980 u12 12) u76 76),(R u93 Z1286 93)⟩,⟨(R u93 Z1530 93),Z3428,(R Z5516 u112 112),(R u93 Z1530 93)⟩⟩,⟨⟨(R u65 Z130 65),Z2242,(R Z4040 u72 72),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),(R u113 Z2708 113),(R (R (R Z4740 u12 12) u72 72) u76 76),(R Z960 u20 20)⟩,⟨Z1358,(R (R Z3051 u107 107) u127 127),(R (R Z5003 u12 12) u76 76),Z1358⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z3581,(R (R Z6565 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z267,(R u45 Z2330 45),(R (R (R Z4100 u12 12) u76 76) u107 107),Z267⟩,⟨Z1095,Z2781,(R (R Z4912 u12 12) u76 76),Z1095⟩,⟨(R u84 Z1441 84),(R u45 (R u29 Z3121 29) 45),(R (R Z5026 u12 12) u76 76),(R u84 Z1441 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z3688,(R (R (R Z7169 u64 64) u71 71) u128 128),(R (R Z1817 u103 103) u107 107)⟩⟩,⟨⟨Z459,(R u49 Z2505 49),Z4174,Z459⟩,⟨(R u88 Z1178 88),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4962 u12 12) u76 76),(R u88 Z1178 88)⟩,⟨(R u29 Z1483 29),Z3319,(R (R (R Z5049 u12 12) u76 76) u112 112),(R u29 Z1483 29)⟩,⟨Z1943,Z3765,(R Z7705 u40 40),Z1943⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2146,Z3880,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2588 49),(R Z4604 u112 112),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1321,Z2992,(R (R Z4987 u12 12) u76 76),Z1321⟩,⟨(R u93 Z1535 93),Z3488,(R Z5643 u112 112),(R u93 Z1535 93)⟩⟩,⟨⟨(R u84 Z177 84),Z2253,(R (R Z4068 u12 12) u76 76),(R u84 Z177 84)⟩,⟨(R u84 Z970 84),Z2750,(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112),(R u84 Z970 84)⟩,⟨Z1370,Z3061,(R (R Z5008 u12 12) u76 76),Z1370⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3614,(R (R Z6855 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z293,(R u45 Z2335 45),(R (R Z4108 u12 12) u76 76),Z293⟩,⟨(R Z1118 u24 24),Z2794,(R (R Z4917 u12 12) u76 76),(R Z1118 u24 24)⟩,⟨(R u84 Z1448 84),(R Z3182 u64 64),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u84 Z1448 84)⟩,⟨Z1827,Z3719,(R (R (R Z7271 u40 40) u64 64) u128 128),Z1827⟩⟩,⟨⟨Z491,(R u113 Z2513 113),Z4326,Z491⟩,⟨(R u88 Z1231 88),(R (R Z2942 u105 105) u125 125),(R (R Z4966 u12 12) u76 76),(R u88 Z1231 88)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3339,(R (R (R Z5053 u12 12) u76 76) u127 127),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨Z1969,Z3823,(R (R Z7740 u64 64) u128 128),Z1969⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1975 u101 101) u110 110),Z3854,(R (R (R Z7802 u40 40) u64 64) u128 128)⟩,⟨(R (R Z533 u12 12) u15 15),(R u49 Z2523 49),Z4414,(R (R Z533 u12 12) u15 15)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z2959,(R (R (R Z4973 u12 12) u76 76) u107 107),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u29 Z1505 29),Z3393,Z5146,(R u29 Z1505 29)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z2184 u105 105) u110 110),Z3886,(R u1 Z89 1)⟩,⟨Z908,Z2626,Z4716,Z908⟩,⟨Z1343,Z3006,(R (R Z4993 u12 12) u76 76),Z1343⟩,⟨(R u29 Z1564 29),Z3503,(R Z5698 u112 112),(R u29 Z1564 29)⟩⟩,⟨⟨Z247,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z4079 u12 12) u76 76),Z247⟩,⟨(R u84 Z1039 84),Z2769,(R Z4857 u72 72),(R u84 Z1039 84)⟩,⟨(R (R Z1411 u75 75) u95 95),Z3092,(R (R (R Z5016 u12 12) u76 76) u112 112),(R (R Z1411 u75 75) u95 95)⟩,⟨Z1712,Z3620,(R (R (R Z7015 u40 40) u64 64) u128 128),Z1712⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z4116 u12 12) u76 76),(R Z299 u72 72)⟩,⟨(R u88 Z1133 88),(R u39 Z2806 39),(R (R Z4953 u12 12) u76 76),(R u88 Z1133 88)⟩,⟨(R u29 Z1469 29),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R (R Z5042 u12 12) u76 76) u107 107) u112 112),(R u29 Z1469 29)⟩,⟨Z1862,Z3756,(R (R (R Z7382 u64 64) u75 75) u128 128),Z1862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R u39 Z2002 39) u40 40) u47 47),Z3868,(R (R Z7832 u64 64) u128 128)⟩,⟨(R Z694 u16 16),(R u113 Z2553 113),Z4464,(R Z694 u16 16)⟩,⟨(R u29 Z1255 29),Z2984,(R (R Z4977 u12 12) u76 76),(R u29 Z1255 29)⟩,⟨(R u29 Z1509 29),Z3412,Z5452,(R u29 Z1509 29)⟩⟩,⟨⟨(R u1 Z100 1),Z2209,(R Z4024 u72 72),(R u1 Z100 1)⟩,⟨Z934,(R u84 Z2669 84),(R (R (R Z4736 u12 12) u72 72) u76 76),Z934⟩,⟨Z1355,Z3034,(R (R Z5000 u12 12) u76 76),Z1355⟩,⟨(R (R Z1628 u24 24) u64 64),Z3536,(R Z5851 u127 127),(R (R Z1628 u24 24) u64 64)⟩⟩,⟨⟨Z261,(R u45 Z2299 45),(R (R Z4095 u12 12) u76 76),Z261⟩,⟨(R u93 Z1077 93),Z2776,(R (R Z4908 u12 12) u76 76),(R u93 Z1077 93)⟩,⟨Z1420,(R Z3103 u128 128),(R (R (R Z5023 u12 12) u76 76) u107 107),Z1420⟩,⟨Z1763,Z3677,(R (R (R Z7127 u64 64) u71 71) u128 128),Z1763⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R Z4120 u12 12) u76 76) u127 127),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1170 u24 24),(R (R Z2838 u103 103) u127 127),(R (R Z4959 u12 12) u76 76),(R Z1170 u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z3235 u47 47) u64 64),(R (R (R (R Z5046 u12 12) u76 76) u107 107) u127 127),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z3762,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u45 (R u39 Z1885 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z2084 45),Z3876,(R u1 Z37 1)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u113 Z2557 113),(R Z4550 u127 127),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1287 93),Z2989,(R (R Z4982 u12 12) u76 76),(R u93 Z1287 93)⟩,⟨(R u93 Z1531 93),Z3452,(R Z5527 u112 112),(R u93 Z1531 93)⟩⟩,⟨⟨(R (R Z139 u71 71) u75 75),Z2243,(R (R Z4051 u12 12) u76 76),(R (R Z139 u71 71) u75 75)⟩,⟨(R u84 Z967 84),Z2734,(R (R (R Z4742 u12 12) u72 72) u76 76),(R u84 Z967 84)⟩,⟨Z1359,Z3052,(R (R Z5005 u12 12) u76 76),Z1359⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3589,(R (R Z6597 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z269,(R u45 Z2331 45),(R (R (R Z4102 u12 12) u76 76) u112 112),Z269⟩,⟨Z1101,Z2782,(R (R Z4914 u12 12) u76 76),Z1101⟩,⟨Z1443,(R u45 (R u29 Z3124 29) 45),(R (R Z5027 u12 12) u76 76),Z1443⟩,⟨Z1818,Z3708,(R (R Z7226 u64 64) u128 128),Z1818⟩⟩,⟨⟨Z478,(R u113 Z2508 113),Z4176,Z478⟩,⟨(R (R Z1200 u71 71) u95 95),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4963 u12 12) u76 76),(R (R Z1200 u71 71) u95 95)⟩,⟨(R u93 Z1485 93),Z3320,(R (R (R (R Z5050 u12 12) u76 76) u112 112) u127 127),(R u93 Z1485 93)⟩,⟨(R Z1946 u40 40),Z3767,(R Z7708 u40 40),(R Z1946 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2157,Z3881,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2590 49),Z4612,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1322,Z2997,(R (R Z4988 u12 12) u76 76),Z1322⟩,⟨(R u93 Z1536 93),Z3489,(R (R Z5646 u112 112) u127 127),(R u93 Z1536 93)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z2254,(R (R Z4071 u12 12) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z979,Z2754,(R (R (R Z4747 u12 12) u72 72) u76 76),Z979⟩,⟨Z1380,Z3062,(R (R Z5009 u12 12) u76 76),Z1380⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3615,(R (R (R Z6862 u40 40) u64 64) u128 128),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R Z294 u72 72),(R u45 Z2336 45),(R (R Z4111 u12 12) u76 76),(R Z294 u72 72)⟩,⟨(R Z1119 u24 24),(R u39 Z2795 39),(R (R Z4918 u12 12) u76 76),(R Z1119 u24 24)⟩,⟨(R u84 Z1454 84),Z3202,(R (R Z5038 u12 12) u76 76),(R u84 Z1454 84)⟩,⟨Z1833,Z3722,(R (R Z7277 u64 64) u128 128),Z1833⟩⟩,⟨⟨Z495,(R u113 Z2514 113),(R Z4350 u112 112),Z495⟩,⟨(R u88 (R u84 Z1232 84) 88),Z2946,(R (R Z4967 u12 12) u76 76),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u29 Z1501 29),Z3351,(R (R Z5054 u12 12) u76 76),(R u29 Z1501 29)⟩,⟨(R (R Z1971 u101 101) u110 110),Z3826,(R Z7741 u40 40),(R (R Z1971 u101 101) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11233 ok11233)
