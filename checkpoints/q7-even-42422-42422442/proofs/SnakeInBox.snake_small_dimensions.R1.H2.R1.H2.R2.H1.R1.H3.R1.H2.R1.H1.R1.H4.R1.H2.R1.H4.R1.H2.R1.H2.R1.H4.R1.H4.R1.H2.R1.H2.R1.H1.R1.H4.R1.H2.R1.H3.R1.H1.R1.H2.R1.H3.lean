import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 7305793436785970806798) (lf 57349)) (node (lf 53330676293663) (lf 12080144436) (lf 9002902921859335503928) (lf 53330676293663)) (node (lf 499755) (lf 7822203200455068467230) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3211577) (lf 6493992586751244533782) (lf 1006739467)) (node (lf 10920940896786848227366) (lf 954849988058529808) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 106115624304824) (lf 1135019264605519912) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3342711) (lf 882806686598234144) (lf 12013707411)) (node (lf 131403384938639) (lf 14362001424) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130517868967493702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551489900690) (lf 10201096216) (lf 8707800041680603316260) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 7084261378811794538524) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820741) (lf 1130485979237498892) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3490073) (lf 792714901499150356) (lf 1335435)) (node (lf 1351843) (lf 963886881576763476) (lf 9002947964452679057476) (lf 1351843)) (node (lf 2056371) (lf 109961766567966) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1130512368188047382) (lf 8389369885) (lf 8389369885))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 8781442895090918227990) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 327696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 98967589650476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 828759098861748272) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 83567380201488) (lf 1098987168514752544) (lf 99516071190675)) (node (lf 4362477615) (lf 8264852997332330070040) (lf 4362477615) (lf 4362477615)) (node (lf 130306960662733) (lf 116560447045686) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407344877742) (lf 1130538760359821392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 963859940924637212) (lf 7305739406784581795878) (lf 101715094462613)) (node (lf 101717107957927) (lf 7527046286976412385308) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 8560181039900245147660) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 7305658332095684329492) (lf 10000375941)) (node (lf 1026919682631049378) (lf 83565568262160) (lf 9076861048134287851600) (lf 1026919682631049378)) (node (lf 12953559213) (lf 1008900880973791272) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 138001057775648) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3457359) (lf 8781695096670051434518) (lf 25840603766799)) (node (lf 103915460010125) (lf 963865983540641808) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 117659287601196) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1107982275759226928) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309074) (lf 109955995164688) (lf 8560036937906308562980) (lf 7822230220957885309074)) (node (lf 12886352046) (lf 7084333434206809341976) (lf 12886352046) (lf 12886352046)) (node (lf 12322920481182422974478) (lf 116561118134336) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7315726385) (lf 1130538762373087342) (lf 7315726385) (lf 7315726385))) (node (node (lf 85837127663781805736280084) (lf 963859941058854942) (lf 7231952435987167510576) (lf 85837127663781805736280084)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 882790748645785614) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703804) (lf 7305586271203111387150) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1630343) (lf 3457325) (lf 9002893894868871446548) (lf 1630343)) (node (lf 819750800901554310) (lf 810733698323546128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 15101296848) (lf 792723704772952100) (lf 15101296848) (lf 15101296848))) (node (node (lf 26940249612303) (lf 3514795) (lf 828753594659684384) (lf 26940249612303)) (node (lf 91277957880799342247591950) (lf 963875879145439248) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047094345) (lf 8265096203806836424750) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 1130538758749208632) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301523) (lf 702645109250031640) (lf 8707691955289546227748) (lf 87421443301523)) (node (lf 93089501971846011145191444) (lf 105563317338136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 8559964867118130970636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014031999119) (lf 123158389325864) (lf 9002902917461288992816) (lf 105014031999119)) (node (lf 11511025036863824265240) (lf 783713199668396062) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549291054145536024) (lf 85222083526676) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293443) (lf 6789140487533087719438) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8560181040999756775438) (lf 155659)) (node (lf 35736342732817) (lf 1008913531800387648) (lf 9002947957855609290808) (lf 35736342732817)) (node (lf 94905178124558540946620442) (lf 7084360459103108497438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3359035) (lf 8560027923010472411158) (lf 11476770955)) (node (lf 7181033515) (lf 10603446288) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 14227767336) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 3375485) (lf 1062950674377408544) (lf 15944596496403)) (node (lf 8781505959783715651726) (lf 5829873772398985314328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 89620666974236) (lf 8707908128071660404772) (lf 1253401)) (node (lf 9002839869819446395028) (lf 8264852999531353325596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130494775330652172) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 8560081960708442816524) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 1044916484389994516) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135024762163740739) (lf 9003083072441500418116) (lf 1351717)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1062934734277804054) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093899) (lf 3227975) (lf 8560117995003019984918) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 918828887084204048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 891809493645049904) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 86863767650320) (lf 1071971067906097184) (lf 86321931657349)) (node (lf 3288703017) (lf 864774695634141208) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 7527172407557188288576) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 1130534363923857512) (lf 7449976937) (lf 7449976937))) (node (node (lf 237595) (lf 1134992876326379548) (lf 7305793449980110340134) (lf 237595)) (node (lf 105015777091735) (lf 6641611578635998052380) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054807) (lf 698139315632504846) (lf 6376054807) (lf 6376054807)) (node (lf 135256306679992) (lf 8707908114877520871436) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7674638249566820237332) (lf 13221666949)) (node (lf 1368103) (lf 819738698689216528) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 864786790262095912) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 114359611818016) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 9076870023447705403414) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 819754091852234768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 891813891691561016) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 112163272884240) (lf 7231916400593078714404) (lf 1237015)) (node (lf 12282405043) (lf 7084360455804573614104) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 9298167925027583557696) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 639588115048153100) (lf 860241) (lf 860241))) (node (node (lf 846763051944411276) (lf 10940039198) (lf 8707691961886615994416) (lf 846763051944411276)) (node (lf 1515577) (lf 7822338307344378200092) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 936833944174329870) (lf 5839167513) (lf 5839167513)) (node (lf 1024097) (lf 738668406630514702) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 9002902902068126203924) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 963856087935844368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 963875879145439272) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44532435656717) (lf 3211625) (lf 1062940778772611104) (lf 44532435656717)) (node (lf 97318524510351) (lf 963880277192015888) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 138550143057966) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 936856485035114564) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985504407) (lf 89620398538776) (lf 7674728330355460833316) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 7822338305145354944536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 117661435084876) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 738667307118886924) (lf 16980549875) (lf 16980549875))) (node (node (lf 999903581552459926) (lf 918828892922937388) (lf 8707908134668730171440) (lf 999903581552459926)) (node (lf 101717107974297) (lf 918821190502776862) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 792714901499109396) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 8781587005880947834894) (lf 1204357)) (node (lf 53328528744465) (lf 13422362691) (lf 9003074058645175894072) (lf 53328528744465)) (node (lf 1548443) (lf 7896026205547059920926) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 747682760361295894) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3350935) (lf 6789149499130388987926) (lf 1155085)) (node (lf 11745452171) (lf 100059182333968) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 16912449576) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3473789) (lf 936856480001851424) (lf 46732801155093)) (node (lf 26941189365801) (lf 7084252369413516525592) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947140) (lf 123157382692916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1130538759688732742) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2214797335) (lf 878297595318222876) (lf 9076861023945032040484) (lf 2214797335)) (node (lf 34638441930791) (lf 810733698323644444) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 6493992585651732906004) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 15033720928) (lf 8707908146763358076998) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1130537656955863062) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552966797) (lf 3375437) (lf 8560172038198548529174) (lf 112711552966797)) (node (lf 95119232770189) (lf 1135001672419213328) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 8265042159511796252716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1044931880975925296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 13086556176) (lf 1108015258624950304) (lf 117108257235077)) (node (lf 35737416572945) (lf 10200875032) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 109964048269376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909417) (lf 1071986464089030764) (lf 909417) (lf 909417))) (node (node (lf 1269907) (lf 13087506460) (lf 8560181054193896308774) (lf 1269907)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 137998239006734) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 9076590799171296296980) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 954846689523597328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 900818886352863272) (lf 16980091037) (lf 16980091037)) (node (lf 6510223393) (lf 129752774836256) (lf 6510223393) (lf 6510223393))) (node (node (lf 86871016292486) (lf 3293529) (lf 882795691481792544) (lf 86871016292486)) (node (lf 8707709974640019669132) (lf 12080021520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899528773) (lf 8264961095818015064110) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1044936279022436408) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 123151745310736) (lf 8707655926492527198244) (lf 47830836387863)) (node (lf 16308953267) (lf 98966247473176) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 112163608428616) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 666609712812425228) (lf 7986913395) (lf 7986913395))) (node (node (lf 8117414155484147122316) (lf 107213926793256) (lf 8560172052492199690288) (lf 8117414155484147122316)) (node (lf 35737953558569) (lf 112160655638556) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510256201) (lf 1062934733740933134) (lf 6510256201) (lf 6510256201)) (node (lf 211114554818624) (lf 882783596853854222) (lf 211114554818624) (lf 211114554818624)))) (node (node (node (lf 13490135173) (lf 3375413) (lf 792716001010778134) (lf 13490135173)) (node (lf 31339370061863) (lf 86864103194640) (lf 31339370061863) (lf 31339370061863)) (node (lf 35737953509409) (lf 918844280247222312) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876163) (lf 936838890701586468) (lf 1876163) (lf 1876163))) (node (node (lf 10035389081661512728588) (lf 3285391) (lf 882802288551657504) (lf 10035389081661512728588)) (node (lf 131403519221927) (lf 954875276826345488) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399365) (lf 7527136372163099492404) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782161559) (lf 900809545872900120) (lf 9002893903664964468772) (lf 118209782161559)) (node (lf 134702322573477) (lf 8265096191712208519192) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1062926485121400844) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022470673) (lf 11543273516) (lf 7674728341350577111096) (lf 18144022470673)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 828747553519894548) (lf 1827037) (lf 1827037)) (node (lf 3260685) (lf 6494001589552452780046) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 675621310113693716) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 1135019269370642508) (lf 8707755023276515573828) (lf 87046201075363972919787536)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 828747553654112278) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957921293) (lf 3178821) (lf 7305703369191469744150) (lf 24740957921293)) (node (lf 26941055082509) (lf 116553870016528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 7527082324569524437036) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3178881) (lf 1098986069003108384) (lf 83418980840616371656237074)) (node (lf 35737416622121) (lf 85772107743256) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 105565330604086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909419) (lf 1130533262801600592) (lf 909419) (lf 909419))) (node (node (lf 3825410069) (lf 900809546141335580) (lf 7305703377987562766374) (lf 3825410069)) (node (lf 30239992635415) (lf 954848888546983964) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 936825696562053132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1112522164304265398) (lf 7305793435686459179020) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1155205) (lf 3522847) (lf 8707601874500905631764) (lf 1155205)) (node (lf 99517413499013) (lf 16912449603) (lf 9076861042636729712710) (lf 99517413499013)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 137999849668640) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828892453707914) (lf 3490125) (lf 8560181045397803286550) (lf 918828892453707914)) (node (lf 97318390243469) (lf 864786790262095888) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839069255) (lf 8265060173910305767468) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1071953478740197424) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 95668450738192) (lf 6789149506826970382372) (lf 117110136348821)) (node (lf 106114751783085) (lf 7527046284777389129752) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436399631) (lf 112163071557696) (lf 5436399631) (lf 5436399631)) (node (lf 909361) (lf 1108015261108060268) (lf 909361) (lf 909361))) (node (node (lf 33537319477269) (lf 900809546275553310) (lf 8707908129171172032550) (lf 33537319477269)) (node (lf 135802505322647) (lf 98966515908636) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 792718756098211854) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566573) (lf 675618011578810382) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 8707691946493453205524) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 711654505045000208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 12080021544) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 135250333057056) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3473755) (lf 1062939679260966944) (lf 783713206178758790)) (node (lf 61026184060967) (lf 1008906378532012048) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028807) (lf 7896107279136445759534) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 1071957876786708536) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 1335312) (lf 7231952429390097743908) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 8265105225299742343240) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 675616912067182604) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664234464075638292494) (lf 109962102112296) (lf 9076680886557006659632) (lf 86441664234464075638292494)) (node (lf 35737953542169) (lf 116558702215196) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145634376) (lf 1130534357884059662) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3219847) (lf 1071934784021987342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109961364422788) (lf 3506485) (lf 1062931982679539734) (lf 109961364422788)) (node (lf 57727649128485) (lf 819741997224149008) (lf 57727649128485) (lf 57727649128485)) (node (lf 96716463925156082222497824) (lf 1135017065582231592) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090458612408332) (lf 3309941) (lf 1062946276330831904) (lf 10035389090458612408332)) (node (lf 96218744414351) (lf 13690830864) (lf 96218744414351) (lf 96218744414351)) (node (lf 630859) (lf 105565196386356) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 1130534361507938372) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782210711) (lf 1008895936929988632) (lf 8781541981979301953572) (lf 118209782210711)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 138553498501216) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 11678277678) (lf 9002893914660080746552) (lf 35736342749209)) (node (lf 12953526425) (lf 6715398556030482104350) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 936833944576983060) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 7674638246268285353998) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 8560172033800502018062) (lf 90117)) (node (lf 18143888220177) (lf 1135007169977540662) (lf 9076689898154307928120) (lf 18143888220177)) (node (lf 516139) (lf 7895990176750040891422) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715))) (node (node (lf 2885804043) (lf 3277113) (lf 6789140491931134230550) (lf 2885804043)) (node (lf 10920940896786848227364) (lf 963857187447488528) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 106115624304816) (lf 13690830888) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990851) (lf 1130504672680280102) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3449251) (lf 891813885987192864) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 1135030259721961488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 8265060178308352278580) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 8781587017975575740452) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 7526983236581629083676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 85221546655756) (lf 7852433477) (lf 7852433477)) (node (lf 65428660084791) (lf 6789194529629104635916) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1597579) (lf 3375389) (lf 828743699054985236) (lf 1597579)) (node (lf 1368227) (lf 14228414548) (lf 9076734940747651481668) (lf 1368227)) (node (lf 1400987) (lf 7822338308443889827870) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1130517865746268182) (lf 15101305045) (lf 15101305045))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 9002803823975835500566) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 783720896249823248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 100067101294636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130504673351368752) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 85764256006160) (lf 1107994367903711264) (lf 117108257235091)) (node (lf 3288719377) (lf 86871619387416) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 117659958689846) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 1062977065811017832) (lf 16040935598) (lf 16040935598))) (node (node (lf 12416393367) (lf 963856087936163868) (lf 8560118003799113007142) (lf 12416393367)) (node (lf 101717107957911) (lf 7895981168451274506268) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 1071941932861472780) (lf 5839151175) (lf 5839151175)) (node (lf 16510779624) (lf 8707754992490189996044) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 6789194534027151147028) (lf 11074117765)) (node (lf 1026915284114751620) (lf 774702701744422928) (lf 9076861061328427384936) (lf 1026915284114751620)) (node (lf 12953559197) (lf 1135001672419213352) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 107762541953056) (lf 778271) (lf 778271))) (node (node (lf 2080514063) (lf 3539279) (lf 9076843001849941131286) (lf 2080514063)) (node (lf 130304812884133) (lf 1008901980485435408) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 9298167914032467279916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1130538758212337712) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230218758660702340) (lf 109964249595920) (lf 8707610890496253411364) (lf 7822230218758660702340)) (node (lf 12886352044) (lf 8264925054926368129048) (lf 12886352044) (lf 12886352044)) (node (lf 12322920488879407054862) (lf 8265105220901695832128) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 893009) (lf 1130538762775740532) (lf 893009) (lf 893009))) (node (node (lf 85837127663781805736280076) (lf 1008895937332641822) (lf 7305739412282139934768) (lf 85837127663781805736280076)) (node (lf 9076626847213796245654) (lf 105563585773596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130511268139532302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054572732) (lf 7674521152677973508110) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 8560181044298291658772) (lf 10134610055)) (node (lf 1035927981531652258) (lf 864776894657298448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130500274499485732) (lf 942181) (lf 942181))) (node (node (lf 44532435656719) (lf 3162467) (lf 882796790993436704) (lf 44532435656719)) (node (lf 91277957943850287122169870) (lf 1008911876090232848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 116559910174766) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 891820488761327684) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 878287699444989976) (lf 8781478931584518651940) (lf 100615582834835)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 9298113888429124780108) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781667380) (lf 8707538819708075819020) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 122606218043535) (lf 1335336) (lf 9076689893756261417008) (lf 122606218043535)) (node (lf 11511056563710617518104) (lf 810734797835272222) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549291054011318296) (lf 738675560972320788) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3318163) (lf 7231862345302922264590) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8781541969884674048014) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 12886237248) (lf 8707908139066776682552) (lf 53328528777233)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 85222217744406) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3391803) (lf 8707601875600417259542) (lf 11476787339)) (node (lf 11745468587) (lf 94560953106448) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 14362001448) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122323) (lf 3391869) (lf 1071957873766367264) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 9298113875234985246772) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1071965573368102982) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619768341) (lf 107212853018652) (lf 8781695104366632828964) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 86871887822876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 792718755963994124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1684411688424226870) (lf 8707655913298387664908) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1071938082556870676) (lf 1089541)) (node (lf 29140078370853) (lf 14362632278) (lf 9076870048736472842308) (lf 29140078370853)) (node (lf 1548349) (lf 112160789856286) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130533258909286422) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835723) (lf 3260743) (lf 8707691947592964833302) (lf 112711552835723)) (node (lf 97318390292645) (lf 954857684640038928) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130512369932877872) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 86865915133968) (lf 1107999865461932064) (lf 99516339658901)) (node (lf 35737416605713) (lf 918817891967893528) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 7822320312737077985344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 1099005862830047336) (lf 909421) (lf 909421))) (node (node (lf 253979) (lf 1135014318951071772) (lf 8560172046994641551398) (lf 253979)) (node (lf 135802505339063) (lf 7084333436405832597532) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667591) (lf 698140415144149006) (lf 7986667591) (lf 7986667591)) (node (lf 16510681272) (lf 9076861010750892507148) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8560081965106489327636) (lf 13221798021)) (node (lf 30239724216359) (lf 864774695634010128) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 1008901980485435432) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 138002668584992) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3211609) (lf 747687700647411744) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 900818886352863248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 9297969756748374245422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130512370469748792) (lf 16577798375) (lf 16577798375))) (node (node (lf 17044108140563) (lf 116559171977232) (lf 7305703376888051138596) (lf 17044108140563)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 663629) (lf 123158187999296) (lf 663629) (lf 663629)) (node (lf 860209) (lf 6051171644292049518604) (lf 860209) (lf 860209))) (node (node (lf 990878240020267148) (lf 10603749406) (lf 9002839867066505691184) (lf 990878240020267148)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 1130517865209397262) (lf 6510272585) (lf 6510272585)) (node (lf 1024065) (lf 747675606019473422) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 8707800032884510294036) (lf 13355901063)) (node (lf 26940786663461) (lf 1008892084880637968) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819226783) (lf 1008911876090232872) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398541) (lf 3260777) (lf 1071947978161569824) (lf 44533509398541)) (node (lf 131403519221931) (lf 1008916274136809488) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399367) (lf 7084369478396991160372) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 936856482887630916) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 107212584583192) (lf 8560172045895129923620) (lf 118208171548823)) (node (lf 101716973740197) (lf 8265060162915189489688) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 123158993305676) (lf 14027423944) (lf 14027423944)) (node (lf 16443662549) (lf 792710503452639244) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552459918) (lf 918841537910636588) (lf 9003074054247129382960) (lf 999903581552459918)) (node (lf 12416639157) (lf 1134993975837786142) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 792718756500865044) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 8781388847497343172622) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 8781695092272004923406) (lf 1335429)) (node (lf 53330676293657) (lf 13423370312) (lf 9076861034940148318264) (lf 53330676293657)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741))) (node (node (lf 42332338626571) (lf 3375425) (lf 7305658333195195957270) (lf 42332338626571)) (node (lf 15772016811) (lf 105557411561488) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 7084333445201925619756) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3506557) (lf 1044942872669356064) (lf 46732801187861)) (node (lf 35737416622125) (lf 7379400274593406222360) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 138550545711156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1044949473161969744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410071) (lf 819740898585133084) (lf 9076870031144286797860) (lf 3825410071)) (node (lf 31339772698647) (lf 819740897712603164) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 891797947766325260) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 7305739392490930634764) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 6789140490831622602772) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 15033172035) (lf 9003056051943247773766) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1107970730551590934) (lf 14832738461) (lf 14832738461))) (node (node (lf 774704907278172292) (lf 3391821) (lf 8707745990788493377558) (lf 774704907278172292)) (node (lf 130303739125925) (lf 11543085072) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 94568939094032) (lf 1108016358136594464) (lf 117110136316053)) (node (lf 4362477609) (lf 6420241640352802766872) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 7822338327135587500096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1130534364192292972) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269899) (lf 89620801191966) (lf 8707755006783841157158) (lf 1269899)) (node (lf 100617327796375) (lf 7822230220953321111580) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 6493920524759159963662) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 7231952420594004721684) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 963853888912556048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 918833285130780712) (lf 1564735) (lf 1564735)) (node (lf 794657) (lf 138004547862560) (lf 794657) (lf 794657))) (node (node (lf 95667109314694) (lf 3342681) (lf 891802890870751264) (lf 95667109314694)) (node (lf 8707709976289488437388) (lf 864791188308672528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 8265006131814288850990) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130531062167699512) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 123158389325840) (lf 8781442902787499622436) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794705) (lf 7896161336625625464904) (lf 794705) (lf 794705)) (node (lf 7852679251) (lf 6051198665889813790732) (lf 7852679251) (lf 7852679251))) (node (node (lf 1302559) (lf 95668450738216) (lf 8707746005082144538672) (lf 1302559)) (node (lf 35737953558553) (lf 7896161312436369653788) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 1130533258372415502) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 891790796242812942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10201645188) (lf 3391797) (lf 828744798566613014) (lf 10201645188)) (node (lf 57727649128487) (lf 774706000279355408) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362543153) (lf 954873077803057192) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1130517866685792292) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 891809487940616224) (lf 10035389090457605750796)) (node (lf 105015240155279) (lf 963882476215304208) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012101) (lf 7822284277342989189172) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 918841536568459288) (lf 7674737337554715590692) (lf 118208171532435)) (node (lf 134702322573461) (lf 116558433779736) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1071933684510359564) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749213) (lf 918829992434565166) (lf 8560172056890246201400) (lf 35736342749213)) (node (lf 106115288703129) (lf 7895981169550786134046) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 6789149494732342476814) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 8781325800401094754324) (lf 1335431)) (node (lf 87046201075363972785569808) (lf 13691543628) (lf 9002902928456405270596) (lf 87046201075363972785569808)) (node (lf 2056383) (lf 105563719991326) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1130504671606538262) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3195205) (lf 7674638250666331865110) (lf 42333143965709)) (node (lf 59926672416805) (lf 117653515862032) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 7822230229749414133804) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 109962102112323) (lf 1107993268392067104) (lf 83418980840614172431630340)) (node (lf 26941189333009) (lf 711652306692849688) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912724082885) (lf 109963377180726) (lf 114912724082885) (lf 114912724082885)) (node (lf 909359) (lf 1071971070926241872) (lf 909359) (lf 909359))) (node (node (lf 3825475609) (lf 918841536836894748) (lf 8560081975002093977638) (lf 3825475609)) (node (lf 34638307581975) (lf 1008892084880736284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1130517865075179532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 8560172032700990390284) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1220741) (lf 3244321) (lf 8781388850795878055956) (lf 1220741)) (node (lf 125906229502117) (lf 16913031292) (lf 9003083073541012045894) (lf 125906229502117)) (node (lf 8389107757) (lf 783720896249823272) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 96767425511456) (lf 794719) (lf 794719))) (node (node (lf 7527046286980775231620) (lf 3539277) (lf 8781541974282720559126) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 900815587817930768) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 112161729380396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1130534360165761072) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 107214061027344) (lf 7231871364596804927524) (lf 117110136283269)) (node (lf 105564995961004) (lf 7822194189957278826520) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747471) (lf 7896161332227578953792) (lf 7449747471) (lf 7449747471)) (node (lf 7449747505) (lf 1130538762238869612) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521685) (lf 900827138461597726) (lf 8781713119864653971494) (lf 51129505521685)) (node (lf 135801968320663) (lf 7084369465202851627036) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1130500273023090702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3375405) (lf 7305793440084505690132) (lf 1171591)) (node (lf 100617059360903) (lf 85764591550480) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 864791188308672552) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 135248185573408) (lf 15101313244) (lf 15101313244))) (node (node (lf 18143082831885) (lf 3490139) (lf 1071946878649925664) (lf 18143082831885)) (node (lf 61026184060943) (lf 12214255632) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416069) (lf 109962840309806) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 1130534360702631992) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279848181778) (lf 548880) (lf 7305739405685070168100) (lf 84023517546408279848181778)) (node (lf 64325255864357) (lf 7896071238244798824472) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 117661166649416) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 6493929530858903093260) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572614550798358) (lf 112163272884264) (lf 7674737344151785357360) (lf 86441664369572614550798358)) (node (lf 31339638497305) (lf 117658213859356) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792315561036808216) (lf 1107970730014720014) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3227907) (lf 1107963581577822222) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13423018118) (lf 3359031) (lf 1071939182068498454) (lf 13423018118)) (node (lf 57728185999397) (lf 864777994168942608) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691389105) (lf 13422362664) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 1107975678689460260) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3162487) (lf 1071953475719790624) (lf 1543675923)) (node (lf 131403384971431) (lf 1008922871206674448) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 7822320306140008218676) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1098986071620747332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 1008913529116033048) (lf 9002902910864219226148) (lf 118209782145159)) (node (lf 134702591025317) (lf 711654505716105244) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 698136016963354636) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 8707601870102859120652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 53328528793625) (lf 13087653934) (lf 7674737348549831868472) (lf 53328528793625)) (node (lf 864792845495992472) (lf 7084333437505344225310) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 1130517865612050452) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 8781442890692871716878) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8781532962685419290638) (lf 155653)) (node (lf 35736342732825) (lf 12215148598) (lf 8560226100085774745656) (lf 35736342732825)) (node (lf 1007679) (lf 9297942726354516951070) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 5033287691) (lf 3309881) (lf 7305649325995941199894) (lf 5033287691)) (node (lf 3154485291) (lf 1008893184392282128) (lf 3154485291) (lf 3154485291)) (node (lf 106115624272048) (lf 963886874261880872) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 936849882931986464) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 15033171984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551489900678) (lf 734173611149213724) (lf 9002947946860493013028) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 7822131141761518780444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 738675560435449868) (lf 5704818709) (lf 5704818709)) (node (lf 1684411689229664342) (lf 7231916387398939181068) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 1335443) (lf 3391773) (lf 882786895388737556) (lf 1335443)) (node (lf 1400995) (lf 14227767363) (lf 9003074065242245660740) (lf 1400995)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1044920335768289302) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 9076590800270807924758) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 864785690750451728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943859833552900) (lf 7379562415175108132908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 882802294390292528) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 89620666875920) (lf 1044949469739221024) (lf 99516339626131)) (node (lf 35737416605737) (lf 810731499300388888) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 1130533264412213352) (lf 16040902830) (lf 16040902830))) (node (node (lf 12416393365) (lf 963877533110681628) (lf 8707691956389057855526) (lf 12416393365)) (node (lf 135802102669491) (lf 8264916049926136627228) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151127) (lf 1130534357749841932) (lf 5839151127) (lf 5839151127)) (node (lf 135256306679992) (lf 9002902897670079692812) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 7231916391796985692180) (lf 13221601413)) (node (lf 1026919682161262724) (lf 783709901133381648) (lf 9076870070726705397868) (lf 1026919682161262724)) (node (lf 16980123837) (lf 11543085096) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 138001863180320) (lf 15101321431) (lf 15101321431))) (node (node (lf 3154255887) (lf 3391829) (lf 9003074039953478221846) (lf 3154255887)) (node (lf 130303739076749) (lf 1135002771930857488) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 123156845821996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 882806692436803640) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957683957892) (lf 112155286593552) (lf 8781397866791225835556) (lf 7822230220957683957892)) (node (lf 1466419) (lf 95667712540696) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407022094) (lf 9298122889031309770816) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 892977) (lf 5460875833932270125068) (lf 892977) (lf 892977))) (node (node (lf 85837127663780156267462668) (lf 1008913529518686238) (lf 7674674293757002055728) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 8265042150715703230492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 891797947900542990) (lf 6510272597) (lf 6510272597)) (node (lf 1139548160517701820) (lf 8781325797102559870990) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 8707754996888236507156) (lf 11208351879)) (node (lf 1035923583015338118) (lf 900805692213133328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575583) (lf 12214255656) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 828752501791981604) (lf 827459) (lf 827459))) (node (node (lf 44533509398543) (lf 3309923) (lf 936839987327189024) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 1135012667535654928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 117659421818926) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1130512371275055172) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879251) (lf 734173610880778264) (lf 9002839860469435924516) (lf 118207768879251)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 116561923440716) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 8781325796003048243212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 855771350710796430) (lf 783720904101576748) (lf 8560226095687728234544) (lf 855771350710796430)) (node (lf 11511056563710483300376) (lf 819741997224230942) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 778333) (lf 747682760227078164) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 9002902898769591320590) (lf 1106053)) (node (lf 53330676293661) (lf 12885450816) (lf 8781695115361749106744) (lf 53330676293661)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 137998775877654) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624270987) (lf 3473723) (lf 8781388851895389683734) (lf 13624270987)) (node (lf 11611234443) (lf 95660598951952) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 1135030259721961512) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 936839992360697894) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3416479) (lf 1107986671322202144) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 6420169582758764707864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 116560312827956) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413930598572) (lf 1130534361642156102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 8781713118765142343716) (lf 31337759301653)) (node (lf 1499191) (lf 774704900767809564) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 828747552983023628) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 8781442889593360089100) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1098959680723746836) (lf 1409392645)) (node (lf 24741763391493) (lf 14362001475) (lf 8560226107782356140102) (lf 24741763391493)) (node (lf 4362575925) (lf 7896161313535881281566) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 1071941933532561430) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3293511) (lf 8781478923887937257494) (lf 95118293049477)) (node (lf 97318390292621) (lf 963864884028997648) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 105564659515436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 936845489918836784) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 107212987154448) (lf 1071984262045827104) (lf 117108525703317)) (node (lf 4362477613) (lf 963853888912687128) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 7896107289032050409536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 1130537662458789992) (lf 7449976913) (lf 7449976913))) (node (node (lf 1286299) (lf 10940022812) (lf 8707745999584586399782) (lf 1286299)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 1130485979371716622) (lf 5839052823) (lf 5839052823)) (node (lf 16376463544) (lf 5534689832924518449166) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8781442893991406600212) (lf 1105927)) (node (lf 25841275035655) (lf 900803493189845008) (lf 25841275035655) (lf 25841275035655)) (node (lf 12684992669) (lf 11677319208) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 127553751547936) (lf 794719) (lf 794719))) (node (node (lf 96217938911367) (lf 3227993) (lf 792723697592205344) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 954862082686615568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 936849887965347896) (lf 15638257863) (lf 15638257863))) (node (node (lf 17044108140551) (lf 117653515821072) (lf 7674638258362913259556) (lf 17044108140551)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 5436448785) (lf 138551351017536) (lf 5436448785) (lf 5436448785)) (node (lf 7047094321) (lf 8781289767206029213708) (lf 7047094321) (lf 7047094321))) (node (node (lf 990895282651873428) (lf 13087522846) (lf 7305793455477668479024) (lf 990895282651873428)) (node (lf 31339772813353) (lf 8265060165114212745244) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272537) (lf 1044920335231418382) (lf 6510272537) (lf 6510272537)) (node (lf 8389402689) (lf 792711602964267022) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 9076861015148939018260) (lf 13356032135)) (node (lf 31338833174565) (lf 1134992876326060048) (lf 31338833174565) (lf 31338833174565)) (node (lf 864796144030826654) (lf 1135012667535654952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 936838887815544859) (lf 1925349) (lf 1925349))) (node (node (lf 44533509529617) (lf 3309929) (lf 1107976775717404704) (lf 44533509529617)) (node (lf 105015240155303) (lf 1135017065582231568) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012103) (lf 100067638165556) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 8707745998485074772004) (lf 100615582834823)) (node (lf 101716973740181) (lf 112160387203096) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097868) (lf 138552156323916) (lf 15034097868) (lf 15034097868)) (node (lf 16443662517) (lf 936825693675978764) (lf 16443662517) (lf 16443662517))) (node (node (lf 8191210140077751713934) (lf 954857689941966892) (lf 9076861030542101807152) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 10603528222) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 792714906532446228) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 9002749776382260445198) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 8781713106670514438158) (lf 1597573)) (node (lf 53330676293649) (lf 954875282128011340) (lf 7674737355146901635140) (lf 53330676293649)) (node (lf 1564851) (lf 7527136360068471586846) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 792718756635082774) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888523) (lf 3408193) (lf 8560036930209727168534) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 109955994943504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122309) (lf 3539325) (lf 1062957271447273504) (lf 46732801122309)) (node (lf 26941189365777) (lf 7526974227183351070744) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 1130531063778312272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31338296188949) (lf 864780749122306076) (lf 6789194543922755797030) (lf 31338296188949)) (node (lf 65424767508519) (lf 864776894657396764) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 1130512367516958732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 7305649324896429572116) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 15033983072) (lf 9076843028238220197958) (lf 88255274414891845003001860)) (node (lf 4094074909) (lf 9298167906335885885470) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 90170355646496) (lf 16980353181) (lf 16980353181))) (node (node (lf 918820095354028164) (lf 3440973) (lf 9002893895968383074326) (lf 918820095354028164)) (node (lf 130303739125901) (lf 810743593928343568) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1062946279485440048) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 94562496643088) (lf 1108019656671526944) (lf 99516339626117)) (node (lf 3288670225) (lf 6641602569237720039448) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 1099008061853302892) (lf 7449944113) (lf 7449944113))) (node (node (lf 1286173) (lf 107212987236382) (lf 9002902911963730853926) (lf 1286173)) (node (lf 135801968418967) (lf 7896017197248293535772) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 747682759824424974) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 6789068429939049660430) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 7305739396888977145876) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 1008889885857349648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 954862082686615592) (lf 4362592311) (lf 4362592311)) (node (lf 6510223393) (lf 130852286480416) (lf 6510223393) (lf 6510223393))) (node (node (lf 95668115988618) (lf 3359067) (lf 936838887815544864) (lf 95668115988618)) (node (lf 1433647) (lf 900819985864507408) (lf 1433647) (lf 1433647)) (node (lf 5436416071) (lf 9298023799943902789678) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 1062950677531951160) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 138551552344080) (lf 9002803831672416895012) (lf 47832447049751)) (node (lf 1482805) (lf 8264961083723387158552) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 8265096218100487585864) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 7674512144379207122956) (lf 16577896691) (lf 16577896691))) (node (node (lf 18144022421519) (lf 107214061027368) (lf 8781532981377116962864) (lf 18144022421519)) (node (lf 31339772715033) (lf 8265096193911231774748) (lf 31339772715033) (lf 31339772715033)) (node (lf 5704851481) (lf 1071941932995690510) (lf 5704851481) (lf 5704851481)) (node (lf 3187075) (lf 936826793187606542) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109961364422788) (lf 3424565) (lf 891795194289324054) (lf 109961364422788)) (node (lf 57728185999399) (lf 783713199668314128) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362543137) (lf 963880277192015912) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072140) (lf 3195253) (lf 936845484885409824) (lf 82209907429036952849072140)) (node (lf 131404458762415) (lf 1008918473160097808) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638077641) (lf 8265006135112823734324) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 1130533261996294212) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782145171) (lf 954852741401444376) (lf 8560181053094384680996) (lf 118209782145171)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 1107962482066194444) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793629) (lf 918841538044854318) (lf 8707746009480191049784) (lf 53328528793629)) (node (lf 12953526453) (lf 9297933719155262193694) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 8781397854696597929998) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 738671705165398036) (lf 1597575)) (node (lf 303139) (lf 13690830915) (lf 9076689904751377694788) (lf 303139)) (node (lf 1466539) (lf 7896107270340352737310) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1130511268676403222) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217707533) (lf 3227973) (lf 8560081966206000955414) (lf 42334217707533)) (node (lf 59926672416781) (lf 123151745089552) (lf 59926672416781) (lf 59926672416781)) (node (lf 55531042086981) (lf 8264952087519248678956) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1130537658029604902) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 83565232717840) (lf 936857579513495584) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 7084261376612771282968) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 7896125297933001785398) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 1130534362313244752) (lf 16040935654) (lf 16040935654))) (node (node (lf 10330428900450345598996) (lf 954852741669879836) (lf 8707655927592038826022) (lf 10330428900450345598996)) (node (lf 65424633159703) (lf 1134992876326158364) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 8707745985290935238668) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1351813) (lf 3277089) (lf 6494001592850987663380) (lf 1351813)) (node (lf 125906229436549) (lf 702645106632753168) (lf 9076870049835984470086) (lf 125906229436549)) (node (lf 8389107741) (lf 864785690750451752) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 138000520839200) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707908) (lf 3359055) (lf 9002902903167637831702) (lf 918828892453707908)) (node (lf 103915728511117) (lf 918829986595848208) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 8265096202707324796972) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1098975076504469552) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 105564055535632) (lf 7305658340891777351716) (lf 6641530511650192507012)) (node (lf 11879694508) (lf 7895981166252251250712) (lf 11879694508) (lf 11879694508)) (node (lf 7449665551) (lf 8265096213702441074752) (lf 7449665551) (lf 7449665551)) (node (lf 893033) (lf 1130537662861443182) (lf 893033) (lf 893033))) (node (node (lf 85835946946058649289785356) (lf 918841536971112478) (lf 9003074048749571244070) (lf 85835946946058649289785356)) (node (lf 7010591510958326464662) (lf 7379562406379015110684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 828747553117241358) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527069) (lf 6493929531958414721038) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1237127) (lf 3391789) (lf 7674728321559367811092) (lf 1237127)) (node (lf 127005875364007) (lf 774704900767711248) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 900819985864507432) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 138005219033120) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26939175854093) (lf 3539291) (lf 1107975676205760544) (lf 26939175854093)) (node (lf 61026049777679) (lf 900825483422728208) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 8265060175009817395246) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1130537659237564472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546404981246148614) (lf 1597456) (lf 7674674287159932289060) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 8265006119719660945432) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 123158724870216) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 6789077436038792790028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572614550798350) (lf 116561319460904) (lf 8560181059691454447664) (lf 86441664369572614550798350)) (node (lf 35737953443865) (lf 123155772080156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1549291054145634328) (lf 1130538755930636302) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3260675) (lf 6125057700878335901710) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13423018116) (lf 3424567) (lf 1107967979624333334) (lf 13423018116)) (node (lf 57728186064937) (lf 900806791724777488) (lf 57728186064937) (lf 57728186064937)) (node (lf 869299194305118384) (lf 954875276826345512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 792724804284579878) (lf 1990891) (lf 1990891))) (node (node (lf 5570224147) (lf 3252619) (lf 1098975073886666784) (lf 5570224147)) (node (lf 105015105872015) (lf 14227767312) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1130537660042870852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 1134990677303123992) (lf 9076689887159191650340) (lf 6715326495144419672198)) (node (lf 134702591025301) (lf 6346391615862070296604) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130481581190922252) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 8781388846397831544844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 35736342749201) (lf 819754099167117364) (lf 8560181064089500958776) (lf 35736342749201)) (node (lf 516157) (lf 7379481342685233922078) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019)) (node (lf 3440913) (lf 7305739393590442262542) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 9002893891570336563214) (lf 155655)) (node (lf 53328528777241) (lf 918841539252813888) (lf 8707800052675719594040) (lf 53328528777241)) (node (lf 417835) (lf 95668115193886) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3326265) (lf 7674584207470803320854) (lf 9597722763)) (node (lf 3154468875) (lf 1134993975837704208) (lf 3154468875) (lf 3154468875)) (node (lf 106115490054320) (lf 1135023662652096552) (lf 106115490054320) (lf 106115490054320)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3219847) (lf 1044936275599491104) (lf 1220629)) (node (lf 8781442908838841073806) (lf 16912449552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 112162266251316) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 878288799225069596) (lf 9076734923155465437220) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 7895918118056491204636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 747682759690207244) (lf 7852433429) (lf 7852433429)) (node (lf 1684411689229533238) (lf 7305703363693911605260) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 1597587) (lf 3440925) (lf 936830091722489876) (lf 1597587)) (node (lf 1466531) (lf 14228676692) (lf 9076861041537218084932) (lf 1466531)) (node (lf 2056347) (lf 8265060166213724373022) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013))) (node (node (lf 95118293049483) (lf 3211591) (lf 7305739397988488773654) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 900814488306286608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 7822284272944942678060) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1130511270421233712) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 107212852920336) (lf 1062963868517138464) (lf 117110136283283)) (node (lf 26941055115281) (lf 819738698689347608) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886822541) (lf 138550679928886) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1071984265065775208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101165338640532) (lf 1008895937198424092) (lf 8781478932684030279718) (lf 101165338640532)) (node (lf 105015777091751) (lf 94568469331996) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054855) (lf 1130537656284774412) (lf 6376054855) (lf 6376054855)) (node (lf 16510779576) (lf 9076689873965052117004) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 7305703368091958116372) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 810731499300257808) (lf 9076897092324469669996) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 819750793317302312) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 108862053597216) (lf 15101321375) (lf 15101321375))) (node (node (lf 3154370575) (lf 3424597) (lf 9076861016248450646038) (lf 3154370575)) (node (lf 130304812884109) (lf 11677319184) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035937878814244998) (lf 138550008840236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1130511270958104632) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309060) (lf 112161125400592) (lf 6789194542823244169252) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 6715425574329711493144) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 117660629778496) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 5534662810227242549260) (lf 7315529777) (lf 7315529777))) (node (node (lf 103914386137229) (lf 1135014319085289502) (lf 8560118009296671146032) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 109961632350236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167561) (lf 1130512367651176462) (lf 5839167561) (lf 5839167561)) (node (lf 9335178535360133824700) (lf 9076473702282449567758) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 8781541973183208931348) (lf 13355835527)) (node (lf 1035927981061849222) (lf 954848888546885648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 900825483422728232) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 882795697320525860) (lf 942183) (lf 942183))) (node (node (lf 26940249612301) (lf 3178857) (lf 1044926379994693664) (lf 26940249612301)) (node (lf 97318524510375) (lf 12885426192) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512069) (lf 123156980039726) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 936856480001851419) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301511) (lf 878288798956634136) (lf 7305793448880598712356) (lf 87421443301511)) (node (lf 93091568025196665124454420) (lf 109961363914776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101521842143284) (lf 9076473701182937939980) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 999886538786652302) (lf 900814494413422636) (lf 9002947953457562779696) (lf 999886538786652302)) (node (lf 106115288719541) (lf 864777994169024542) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 9076689875064563744782) (lf 1138821)) (node (lf 35736342700049) (lf 13087801408) (lf 8781713129760258621496) (lf 35736342700049)) (node (lf 1548459) (lf 7822239229252087496734) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 738675561106538518) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 9076536757075279380502) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 98959536488464) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 15033172008) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130517866820010022) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3441021) (lf 891820483057057824) (lf 46731190542357)) (node (lf 1450033) (lf 6641530511643681980440) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1107994370387132486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 783715955829489692) (lf 9003074047650059616292) (lf 1677910037)) (node (lf 31339772796967) (lf 783712100156768284) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1130504670935449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 9002803818478277361676) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1107966880112705556) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 15033172003) (lf 9076734941847163109446) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 9298113863140357341214) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093893) (lf 3342663) (lf 9076626829067826954262) (lf 112710479093893)) (node (lf 130304007577771) (lf 1008900880973791248) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1130517867491098672) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 10939072528) (lf 1108013059601661984) (lf 99516071190661)) (node (lf 3288702993) (lf 1008889885857480728) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 9298059838636526469184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 1130538761970434152) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302683) (lf 10469531676) (lf 9002893904764476096550) (lf 1302683)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 85221680873486) (lf 7986667543) (lf 7986667543)) (node (lf 1024123) (lf 666610812324053006) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 9002803822876323872788) (lf 1543626759)) (node (lf 56628003282983) (lf 918817891967762448) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091053) (lf 864790088797028392) (lf 16980091053) (lf 16980091053)) (node (lf 794705) (lf 138004279394336) (lf 794705) (lf 794705))) (node (node (lf 783713206178758790) (lf 3277145) (lf 828752495148040224) (lf 783713206178758790)) (node (lf 8707709976289488486540) (lf 1008905279020367888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1130517868027969592) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 123156241842192) (lf 8560081973902582349860) (lf 30238650343447)) (node (lf 12282388627) (lf 7822230218754297856024) (lf 12282388627) (lf 12282388627)) (node (lf 663625) (lf 9298077857433082495048) (lf 663625) (lf 663625)) (node (lf 663601) (lf 5534689831825006821388) (lf 663601) (lf 663601))) (node (node (lf 990895282651873420) (lf 94568939094056) (lf 7674728336952530599984) (lf 990895282651873420)) (node (lf 31339772813337) (lf 9298077833243826683932) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839069209) (lf 1130531059349127182) (lf 5839069209) (lf 5839069209)) (node (lf 794689) (lf 828740400520101902) (lf 794689) (lf 794689)))) (node (node (node (lf 13490135175) (lf 3522863) (lf 738672804677025814) (lf 13490135175)) (node (lf 57727112241189) (lf 10469212176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 12885426216) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 936838892849070116) (lf 1990885) (lf 1990885))) (node (node (lf 10035244966473436872716) (lf 3342697) (lf 828759092217905184) (lf 10035244966473436872716)) (node (lf 97318524477583) (lf 13422362640) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 878307490654584856) (lf 8781532974780047196196) (lf 118207768879239)) (node (lf 99517816152213) (lf 7896161310237346398232) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 117661971955796) (lf 15034097864) (lf 15034097864)) (node (lf 16980549861) (lf 1044912086343483404) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 11544059948) (lf 7305793459875714990136) (lf 18144022470681)) (node (lf 12953526455) (lf 7527046288075924013086) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1130500273425743892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 9076536752677232869390) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 9076861011850404134926) (lf 1138823)) (node (lf 87045020344130017658339344) (lf 1008918479804039244) (lf 8560181070686570725444) (lf 87045020344130017658339344)) (node (lf 1564843) (lf 7822284265248361283614) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130500273559961622) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217674763) (lf 3547567) (lf 9076545764274534137878) (lf 42334217674763)) (node (lf 1417261) (lf 112155286634512) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 1071964470836232224) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 8264843990133075312664) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 9298023804341949300790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1062963871671484496) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 878307490923020316) (lf 7231916401692590342182) (lf 2214797333)) (node (lf 65424767508503) (lf 918820090991149084) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 936833944040112140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 8707691942095406694412) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 9003074066341757288518) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 123155906297886) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 91269867290656) (lf 1826911) (lf 1826911))) (node (node (lf 918828891447050372) (lf 3457357) (lf 7674737329858134196246) (lf 918828891447050372)) (node (lf 103915728511141) (lf 819750793317302288) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130533260654116912) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 107213926793232) (lf 6494001601647080685604) (lf 117108525670533)) (node (lf 4362477585) (lf 7084324427007554584600) (lf 4362477585) (lf 4362477585)) (node (lf 7449747527) (lf 9298077853035035983936) (lf 7449747527) (lf 7449747527)) (node (lf 909393) (lf 1130537662727225452) (lf 909393) (lf 909393))) (node (node (lf 18143888187405) (lf 878307491057238046) (lf 8707800042780114944038) (lf 18143888187405)) (node (lf 105015642742935) (lf 9297969746852769595420) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8781316789903305113614) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3375401) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 10200743952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 1135006070465789992) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 135247849324571) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988614) (lf 3391835) (lf 1044925280483049504) (lf 95668115988614)) (node (lf 26941189316623) (lf 963870381587218448) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874311) (lf 105564793733166) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130533261190987832) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 286736) (lf 9076590807967389319204) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 100065759117336) (lf 33538930286629) (lf 33538930286629)) (node (lf 663569) (lf 116561655005256) (lf 663569) (lf 663569)) (node (lf 16443662515) (lf 8707529812508821061644) (lf 16443662515) (lf 16443662515))) (node (node (lf 86440483642843358226989070) (lf 107215269134376) (lf 9002893910262034235440) (lf 86440483642843358226989070)) (node (lf 35737953542185) (lf 9298113862040845713436) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510157849) (lf 1071934784895041550) (lf 6510157849) (lf 6510157849)) (node (lf 3195139) (lf 1044913185855111182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13422870660) (lf 3473717) (lf 1044917583901622294) (lf 13422870660)) (node (lf 31339370061861) (lf 810734797835190288) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362477601) (lf 1008916274136809512) (lf 4362477601) (lf 4362477601)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090458612408334) (lf 3277173) (lf 1044931877552914464) (lf 10035389090458612408334)) (node (lf 131403519221903) (lf 1135019264605519888) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747652) (lf 9298023803242437673012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389500973) (lf 1071964473856475204) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615985488007) (lf 954870333587488792) (lf 8707755005684329529380) (lf 100615985488007)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 138552827412566) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022437905) (lf 954870335063883822) (lf 8781532985775163473976) (lf 18144022437905)) (node (lf 12416622745) (lf 94568603549726) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 891797948303196180) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 7231916388498450808846) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 747678904554356756) (lf 1204363)) (node (lf 319523) (lf 13691805772) (lf 8560226106682844512324) (lf 319523)) (node (lf 1466523) (lf 9298059819944828796958) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 891797948437413910) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217805837) (lf 3260741) (lf 8707655918795945803798) (lf 42334217805837)) (node (lf 59926403915789) (lf 138546786926608) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926090784102505085681668) (lf 9297969755648862617644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1130538757541249062) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 89620398407696) (lf 1044943972181000224) (lf 86321931657363)) (node (lf 35737416622097) (lf 7895918115857467949080) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130537660848177232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 8781442903887011250214) (lf 10268893333)) (node (lf 93694038668630720082395158) (lf 10469310492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 1130531059214909452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577798329) (lf 9002893890470824935436) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1613957) (lf 3178789) (lf 6789149498030877360148) (lf 1613957)) (node (lf 810742502000967812) (lf 711652306021711888) (lf 9003074071839315427408) (lf 810742502000967812)) (node (lf 12953559221) (lf 918828887084204072) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 101165472088096) (lf 778327) (lf 778327))) (node (node (lf 1171471) (lf 3408207) (lf 9076734915458884042774) (lf 1171471)) (node (lf 130304007577741) (lf 954858784151683088) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 116559775957036) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1130537658700693552) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822122132367603810436) (lf 107215269134352) (lf 7674593222366639472676) (lf 7822122132367603810436)) (node (lf 105564995961004) (lf 94568200896536) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322848423588385046542) (lf 9298113881832055013440) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7315726417) (lf 1108016360619688046) (lf 7315726417) (lf 7315726417))) (node (node (lf 85837127537679366701088780) (lf 954852741804097566) (lf 9076861025044543668262) (lf 85837127537679366701088780)) (node (lf 9076653869361651925158) (lf 7822284264148849655836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 1130504671069667342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703836) (lf 6789077437138304417806) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1368199) (lf 3440941) (lf 8560172037099036901396) (lf 1368199)) (node (lf 127005875298439) (lf 783712100156669968) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228243487) (lf 918834384642424872) (lf 4228243487) (lf 4228243487)) (node (lf 15101313232) (lf 747687708499165220) (lf 15101313232) (lf 15101313232))) (node (node (lf 44531361898509) (lf 3318163) (lf 792724797103849504) (lf 44531361898509)) (node (lf 91276186993368266130636814) (lf 954868679756480528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028805) (lf 112161863598126) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1107986673805738040) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181766) (lf 734172511369134104) (lf 8560118002699601379364) (lf 84023517546408279848181766)) (node (lf 64324987297813) (lf 9298023787849274884120) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 138551887888456) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 7305586270103599759372) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 117660831105064) (lf 8707755012281399296048) (lf 86441664369572064459407374)) (node (lf 11511056563710617616408) (lf 138548935098396) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549285556453179416) (lf 1130485979774369812) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3285391) (lf 6493992582353198022670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3178809) (lf 6125057705276382412822) (lf 1138699)) (node (lf 10920724719606218145828) (lf 918821190502694928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 869299194305118384) (lf 1008918473160097832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1130500274633703462) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3309943) (lf 1107982273275625504) (lf 10134659219)) (node (lf 131404458746023) (lf 1008923970718318608) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 109963242962996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 936857584546742342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7895918115861830975622) (lf 10939990040) (lf 8560226089090658467876) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 6420178592157042720796) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933445) (lf 1130484879725854732) (lf 5704933445) (lf 5704933445)) (node (lf 9298262528114529304756) (lf 6494001588452941152268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 53328528793617) (lf 12080930868) (lf 8707755016679445807160) (lf 53328528793617)) (node (lf 499763) (lf 7527055295275178770462) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130531059751780372) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 8781478919489890746382) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44006817ca75f1aec02a82568987124c261418d843e03ec0c6839304ae057442893ad91e220521c5c067098d0e261c5840d07114eae31193a98c8a1962460c06d11814e9e0b586490b7906162b393a08303061400c8180a74b0884021823e96a70f6c1e683d716a5408e9d29023032640629d2c199031e41ca9d1c0ff02794e8631186588e2b007c054926a8e231c543368710a73f2444430c8f310c14e7635c86e2a7370a1417153998dda1c7a1d5c08701650e961d583a5085109a6234846b04d14e5e23383bca72b03fc0bf53918aae4e429c9c84b018a09529c8c0c50e3640429c7c46509014e3604e8bcc84670874017829f04654e2e07f8142a713021c0695387810e033a990c087016d07ae0d785f103d52e2636c82688a33118c28c4b5f8922188c31284b4962f1f245af4661a6422c5a32fc6610be2197a43ec90310f92c5e5c48b1703e22c825c4c1f704062e220f5c0d303d5073e0d681ce8f8b1f1410a821104162c429c2c6470cb12c7658e820f03fa08245844b1da70a2c440f88b1ca70b07dc1018b80a707021c05a5381836606b405a45758aea1d729bfc8a711eb241c47a537d810e03429bdc225051a00a29bcca3f147a07d452a5377872a095a9bac2d715714dce231847ca6e3006c343536f80fe034a9b6c48b00b212ea9b5c84511ef23c447b5369869210a29b3c049027d4d9611186d50d0d4d8e36a805f04c94cd602d9334a6c31c94473535f8032007c068535d85160c0a463c903118d4d6e01f84b2a6b31a1c3d987590c194d5e0f98a70a6ab08749548236a6a712242505351920a22929a7d34f26a2439c13590d6a6a309e413990caa69f433487b826f21bd4d362fc860b0a594d2e10e8232a69306dc52d5347947e07cc525534583aa29c29a1c3030e4129265298a4902aa28fa9a0ce4d1bfa062c02e8e24a67f122434784dd09414cf63f78842a677065c2c28b70a6730d64348803304694cde34784df0dc54cd6145808b019d4cce3be87c2a66303fc09f532f83d211ac391532d89f2184c28940bd82d619240f640b98172003c05e532b8aba07fc07a526988d249a2994c62b094e14b2993c1ab08ba053c0ed53258356117c06381dc83d306bc0f4451985160ce418445158a2a179c28c53238f6218b43b887c6a643084410581ff16114c7e6a5931d8f9635e23e2c7c5162e08245ae47c58406083c5e041478c621f120a0c1410022051a98dc009000a14240514487844200f4356837b04891216243840b090901f603e800d00f54c6602e807a8fb3002c3ec87d6a62f01ac98b528986724a2240fc903103d4c5e24985b7262b1b5c26544ad8d4212b2989c6a30dd14c463488232a61f088c13247e384461f8a405c2230db609923f1c3ad04cd16463f1880a8b1b16342c8860ca61b1b3c133487f84461b3c13247df813231123eac87f11061f543ef88fb11d64c2e3c486630dc54c261a88428a60f1de43d4530586920efa981c84111014bce3ef88cf0bbd0006003800125e60f82980c0ff03054bfe4788882a5fb088c13052fb8446230297cc5e10c9615b297bc4910442012c01452f58ae61832979c11b100e2202978c57d0bbd1496353852509694bbe97786e2a547001c00092a2900f241c40348f98fc623e26eacdd91baa1832977c84111d14bb6357804b09614bae46f88a0a547046c95185dea5d3232c420c90710814b9e1e58b24a5cb13a4971c6cd25b1212608084288fcb1f94424480d91a6045c3f2880c811f06cc04742ed85da0b9c21452e191d64b7e47888cea5bb023406852db8926131296cc493098d4b3e24992cea5af14fc96ac7e710694b4e376871ca5a322f448452cf8db6131a966c6d904cd4b2e2b38658a4a718a492952c9889a0732963c123026200a20e6c62f03994b163158596a587124c26552c189261b6c26552ad835a4ab295fc2230db609a295ec44309054aee31285670a594ae644e87ef91fa1fba955c1ad255522f648b88bca56f227c95ac8f110114ace312852ca5474a8c40352b18f621f12957c9071135230636d82668fcf1f9c460485d921a217294dc1ad25354ab631992ab8886073a954c8a111be211a953c5df254b226c951c907119549563199254a54321d4481882691c719a44718898a53718d494d529f9136241c474529d835e06cc068529b88a2073a94cc6ed0e194a5e43a8903121d4a56368871ca5270a2c18252918cee19f438e528f8cd619b438e528d9056244a945caef03e23082944c44108f94a1e1f99256a50b10741865283844a089c214528185160b3a93fc40f061949f63d8844f0e121f1a93dc05b00ee003c06852798fce1ffc07a4825912a200648688248fd31fa44004873921a21ca93bc34706c949d637b82a6a4e70d24938c28b088e10a2937c1a90c420702936c4490256492a935c1cf039611240a15269835e05a40f452678d5612ca392c90510951c8e39186750e49499638d8fd890df03047e640d581aa005c06b47eb8fd621ba435c8f310d5498e09981a690cb245c432526181fe00a292fc1af03d549762b9859892172434485525b80b6034292cc893105f245c417483791c220da92bc43f08f9238e48288e2a4ab06b40589253889a073a415c7e9105549460d480990386493e07a924d904a24343fd41cd835a04b40e6524b835a0732924c4fb0a55) (ReplayFast.packedGroup 6 0x4a7c9ce540d81f6063c0ae459f834a167a035c49300d616dc26453bf8c5616628bfc6cd27dd01ee9df917f0d9a01ec26693ef89260184263488591be22129e9c6c90dd14efe8b993ef00b63f9c8bf93d3277e45ca9f7d17300f61334268916927db00fc03b53d38d924f4a9dfd17f00f613448b484cd0d421ba2444c6970b121d923fac9050fe90dde48b8889081101ee03d806100f601348bf9173277e017402f9087227e1b1c3cf87a1230e46142d693df0ea20e741bb411b81f6063c2c2803502350bae1758428a7bb054c25d53bfa2e6122c026915d00ba017c02d9087227e3f9c1c986c7032616b425d88ab11e220549f7815e9a870e340ab4b4f8b620e5c9df4b4b87264faa03dd17f284201ea3c2d2b728451b0e2448b648b3f00ec03a407b8f0a45fc8b9848b00f6167c03980110d864fa49e8913f00b21b1c25d88a7120e226c9f687a123091b0e8bf878500f6167c039803b206e45cc8438057031e50322cfd17322fe1e1403d81a3210e015c0c4940c80f745cc8ae8b4f1696421c03d807309e600ec8b4903703321b0c2cf913e9697015c03d8073169613cc01d9169206e064c2d6942e969f45748b98189169e13cc8b48d43033e40dc86a85850d8644fca1b91870f36197c8c283890b36194c1ae8d088d87122c11186cf04ce0e341dd91870d8616ac5b24d43a2e62d3c0c4908700ae16b437290d527c21afc8c18d430d8e44fa6a1d0d50ca6197c8b990870b5a4574111826728524f74242914d08e6350a9f0c48b19fb4f8425d4b4b871a0e4c5a54b4f831250b4843819f21aa01dc01c8f7901ce036c8a68fe7280e44fc67e8b4ea85b062402b8077002600fc01d9169206e50b489f85ad0d9e099c1c6942e8f0b45fc3c2942189261b3427684c6a61b088c4604a838f2a0f0a47fc19f00f11e168bf917315061e7c3d09187230a1b0c2d58751261a421c9f4913f00b24f7c45688df11fe1e129f6c02b007e4d6c8b4530d8d86122c02b93bd115a237c47f8789071a0e745a5d13f04464c32541d17322ba2a0c5a586e509e645a4a1c913f28424fb49f1859e969f50dc8c3459fa2d2457481b85852876461c3cd918507120d745a7859b8b3617cc2cf543b8d8e122c2d5839516c950e68ae94210446099c1dd91870b561b0c1c693ed091650cc5b2c585006a177c46588d1120e237c44d88ff0946198c3c44b4ba2e62a0c9f6915d16ca44fc03c803b206e06645a5879b230e50dc86a540f80b2503a5b2d17304461b3c1338079077600fc01d918722d240dc2d5858503322d8c5b285730b2e17c42dc53eda2ba06240cf903721aa4fb489f9437230e1e6c32f91850712194c1ae8acea86f0164a18c5ab27c24f7a67ed0d5206e45743cd865f230a0e24329835d19f94fb686a915d04461b3c133826507760edc0b891870b564fb48a6943115354f86452890511924f82a1ad42f286740dc9f1c03b00e52d6e238832916b64a2459e4a83a2e6421c2d6915d0326015c2458a83227e1b1c696d3e309752a0e6969173210e16b48ae86e51cde088c13382652852119c54d90d528624534a038fe703ca0754541543188e20ca45709289155950be07d858502ba177c40c889111a534b6843915d0326421c8b98d2d227e50b68ae83930d8e015c24585ad097622ac478881502ba03ec81b942b807601da5a5d03722ba46141c4835d169534b6367822304ce45cca1490870b5a1b3c111826704ca119c8ae90d52856501c8a68471090a34b2a15d0d5210e39bc7f381e503aa3072a14c7950b7d509e81b9425832e4352454c19121a91fde3fb88a8a7a316842d593d10305508e01880fb0b0a06dc08b47f791fa1fdc06444b3892212caa10c19b21a9507e9eb84baa83b18bc0e5541b8c0617f42dc5419883a0c0aa0bc0350b0a03ec251815d282b2264a09c905101d50461c98256a7fb149c25a42e9892201141744377915a4ff43c4436d86ee0db4214540fa7be4f5c9bb540d8f3e461ca05d3df0b564f8e452890511924f8a9bbc21f26ed4fd61ca839327ea461a471c89b0b0a241c46585e28dd71bac471540985aa074c9c3540785de21faa02c6790cf600a2a01c2d501a54f5e9eb88ac85d3149c25842af85d20abc0458294a8030e3413344e589ca1ba29ffc5a109954ff646f88fea7f7088c13348f991f2228247dc90511f54fe63ca84ca8177007c05d53e3a7c617829bbc6c526ed4fde376870e875f0ebc133530183424c029f3d3e707c54fd62db9086a7e7200441853f1852610a23c5c1c702891e1e3c586670f0d4fbe0ea90d4a7db4f7417791830a7a3f9a9f5c21f0d8e095a9f4c6cf0fc54f9e23890d4a7cb0b5406c53e38ca643529f0c6530bc14f7e24586c30b5612ea9eec2f110fd4f6e8a682f104c94e4e10f9392a76f1aec1c993b726c24f529ecc2bd055a10a29ebc8df10a54f5634586e28e4f1b443cc867d0e4d4f4e29e9182a7a30ec48c353cf85b209529e6c21f0d7619a29adc4890d2e160c25145c18926139c9ad45bf8b7e17ec2e053cb80da4b3a9e4c5730b794f1e3aa86ab0d0d4f162c284a2a77f4ef49df815ca4cf124493353c3873a4eda9e0c48b097605649dfd3ad11554ef636185b109750f1636b806109910f0e1e1841507894eee01c9320a773013c0ea8158a673087499c53b7843e4eba9dac2d50e454ece47e87f6a763)) (q (ReplayFast.packedGroup 6 0x1334249808300ba40dc2c28cfd1136241c4658d2c8f071d543cc45a989ce45a426685a90076020c0dc871980ba01ca2d4c083262e461c03d86bb0736139c8b48489099a124c02e903716ca1684a2045a5a30a460a12bc6bb043e512412b439b871a0e6c986913e87371334273916903720e6c81b808300ba4f8a1cdc083262e461c26684e722d201ec3478489092601742c28cfd1142226c46f890711ca232c2ef85a10f06132c9e686d30e32460a0dcc07b0d76020c0cf81a3206e457413a944e810701ec04190870372013c1cd8fe687c7017c11182ef04c906e60dc881901050b4e0ea847102be0f8c4428816859b0b3420782d2878b041c0d341b980f6421c0dc804f1fce020c1cdc22300be015c8b986db037609920dcd0871152421c0418525230e16bc111810b11820e3402f81b9078a1334273943522d106ee1778301287a45320dcc0830446042c460838d00be1b6c2929187210e16bc03d81a5206e46048b4808589ce4b62041d0871152421c89f88ef00aa042c030808328660154085808300c201cc3c290d4810701ec02a810b24d6139c8b48489099a018424986bb043e39c473681a5206e435407d858519fa00d44508899113e237c48288f110a61f4c40788090016508c08b807f1ef206ec0dc80831fce02141cd839d262a461a1cdc055043e0964a048156810b16840ac81d301a1020e02a81d52772021404181570b5216941cc839b102b17bc204881511b549ae93581a5206e43543c28055021649ce03080768f0b00fc01c927322d21e147bc527380f600ac01f916909be4f12935c05502160184935839d230e1b5c96c526b80aa0f1608583c500c201ec2cf8079206e00fc8b4918189121a3c26f9416878b124c1e248efa10e44fc02a88ef099a44fc02a810b00c246144b4918291df421c085849300f645740c98819227e087c35d827507264ebc42a889111a623bc99b86e322d21a2427385c10afa177c1e2c5a10b5e0f148c34819a86e088c08586db00c209941778fe711820e34843915d032646048c385af10314606111810b0db601848c088c0a30b1cc403d42c7858e10a28c0c49327f139ce07093449a5b4ffc2ef4cfd806a4f125a7c06112d31b4c96c48a58d6e51249e1488f8dda1c2a085c10b284e223c843803b00ba042c0c48072911f22a408542e98d4e0ba2425c21f0d72122c9ce88e7120a212c45293dd04ad220e2339272902b2384447426780be088c9b186d505f60bfc13347d786aa050a292c05f075d12864488854822b09d4a08410b8216045486a9173033e421c2d6807b09b21ae49f0411580f645cc26c86b90916045484385ad1a59045608a807b22e6136408586b90916017407f93d11a590456250807b22e6136435c848b22ba09d408a90870b5a507ca084115a2ba45cc03d84d9094209d4085803b0d7239bc02e80ff022a45343eb890511ce4cdc9ce943927aa45a4344918523021244a1f85930a4a49ac99847d7843e122c42588a50fae095a08ac10b01fe01748ae917300f613642508275281e461c01d86b909161b7c39a918300f225a44b586d109ee04549e347d789760e342d08182894344fc02f93e30215099e13383a1874210a20c6c031013a128208ac8e711d6241447888a5110612ec2d08183071a4f9a085c115227e042c81b91730fae421c0d1818c8faf01ec26c86b9091616b425d88a51156241447888c9102a177ca068587073a39ca0c6c07b22e6136408590370dbe01740c691870f3a46142c387d7007e01ca3ebc4f70b362d8a0c6c07b09b2502a08ac10b206e01ec8b9805f075e461c26c85ab27be22ac4788815022a0e341d6940d210d045602f822300f6510c133410ba06e01ec8b986b922ba2d3c89f8275031a01ec26c86b90916435467e915d21aa01ec35c84d904ea503c8c3810b27aa460408a9401043e01ec35c8851288a095208ac07b09b21ae49ea918121aa40dca279169007e1244737857d0b8a4ff42928f79039606dc32f8b9a821701ec26c88eb11e2233c86a805d206e514403d86b90916239c4828275043e212c12a82d511d623c444188e9120e1f5c86a85c50cbe11d454e83e52726042c08a8fe726de002aa00c8f1119e51425a7d17300f6457426c90370d72122c111805f2862421c07d85ad169e12ec8c388ab0db25002a18d17321aa017c03d84d9077650c48c3418da10e16b40c654518ca6178aa00c8f1102a5004a06544f806a4cdc94f93c4a89b017c039544b84ea4ddca24d3610dc54b36039800f01a50eee11183bb25992d3e2458b4e84d3088c13481e4a86f50dc8a649018fb2229a40cd0d503aa057c40c8787912224043c347158c661c521d7c223075d231648688c4a78b122434793c4a88301eca2484caa87f01ec15f852728821c3a412c82508f139ce8c3879d23091636245943e800339cc737857d00020d742c69184a78f01ec37193d50d1a46048c293c728831bb4a20544585aa5112985c6b72615128e24484a2a8931b4ca205447843e095aa08c21f0d765042157c6ef055d4ff602293fca88b1c6c8c186d12731510e36a94418e62460a5c4c06904460eec5c453fd892201ec35c939d27aa1a249fe9180a61723bc480930aa877088ca1d543f8b5a12ea9e7c21f279d50f639a9182a8770eb446054398d1a4e721d7c6d9075d50de3a5807aa85b) (ReplayFast.packedGroup 6 0x194458d516f89ae139c03084cd00022376028853b23164b0c36b86d3232645bc46e916291e723cc7e4536f8c46165a9b1c04f0d761d348a4868f266e229412b88eb22ae4b7c3ce91550b06193c2f181530bb14d163a691490d76014434793370b4a095c473838d0e4a457484093012061451629d92c30da6451299fc8e72739462e29d92c30da6462a99cc68f04ad4cce29d92c30da645ba093c12702094cb634686e2a28300c48a053258a72000298ccfe90e92000298bc0010a721d248ba531585ae0952988c03f0d4212c258dcb1b24ea2cba978c0e301ca433293ec46b03c93f9e0f2846908d64bf26acc443249529f623281e489af460c53e8fe509ae3eec2d68fe700023f24328865f1ab1494601a935aa11f16ac84750d591564b7c2f04a7da3063f9c26b800124fa435407181d524a249d453e8c1d01c6494e92990d2a5db017c03b515f84461b549fd802922730d3c0824b6396c6457c89c8273228d4b6e02f8b4aa57f013c8b38f7721a640d489e84890062020407d88db043e2412944c5ad0b5e45f293ec5392109237634788dca4eb191c0f3526b9eee434c0db9034a4a716b4837525195d614e48c3c65121a545e629d853922f146162c99266a307018496d48f180c223c227ec4fd011d46067348e6b0c1945ce9d6800aa2d342240ea90d690a7511c3f088529a5b14249a9490d8d3a1ba226bc90d00ba135c4789037007600e46968000921b017426b88f1206e00fc4868000a27f44f48ad82712295135e8b48001206e00fc01c84d7007634b6696913e89af017426b516980ba4b6a26bd2db09ae45d426e9166a2bb014416b86bb04a945363a6873b23154506284933e8eab1eb43aa87aaa27f3f2486ac53921a5135e26b84cf22d5421e35384b0a06f017403b4fe78a9e00027bcc0ff272a060c738c4691cdf191c92f4d2d9a5a39c429c8fb11cde3d2a738cf77206a39be32881b715d62994736c629039534b607180e91e9533f629c85371fd52f162fd859896cb22bc250825496c72d8c8a7827122812d8e13a827d226d2d2e17889178daa4c3a486c4db09aa459a483d14b0e9a45d232ac655263d241695a800a920707c45e248fd8db61322479c0e301da3f7a478c6cd09910b4e02782d291df063ca0b48e5831e50ba06bc06301ad238602b93c091bf10e4928418d8912063246ec6bb289509a60d7826891b7065ca1148d984ea4eda46bc43b24e9042e248810a91ab00e403948d180b601ca467c4d92871230624593bc917301645a548b7843a4c42459c7b1266522b62a4932c838306a40e041d78356075a0eec1ab03b91eee3d787ba846308741184237843a08da117c21d045d08d610e8234838706a40e141c5835207120dec1a9037906fe0d481be893f122424f44a5891212920efc1ab03bd076e0d581da83b306ac0ec4259843e0962128c21f04a112ee24584ba84ab087c12a4253843e094a44bc4df19f920e644b8838905b225c4164803912e200a448c8e1117120864708820910f224444347e191be1f82454c8df11a1228646f88ac8fe7237c3f9489b91e622da3ffc8f30ffd21d6481887490b3240c42c4855921a21523eec90d0fb9223648688b2910b245c442487b922e21ea41ec8f1107920ee47e883a8fa724143e9466991ca19a22f7c8dd0bdd222e46c85ee910b23542f7485591ae17ba204c88d08111f76445840880171f7400547db8fb6002a3e9c7d300151f863f0800a903319f43864817835a5072407c05927d50e2e249838a8aeb1ecc2ba42338d2a08ca05ec1af0179051e3d881469013190c99247e384f64ce23eac463251112b624884ac8f8f01a43f147c38d9e4c4a3e0c1ad24a504160d881048ebb1ecc3ae4295844a0a52131c22304c513fe24a84fe839306b40e441cb835a072a0e8c1ad03a1091e1108246848b0884122424184420902121c221048512be24884ae896b124425a46f18f6a1bc23dfc7b10f851e1e3d887c08f0b1ec43df44c9892613221a9c22706a508fe110823e83cf06bc0f341ed835e07b20f2c1af03c916d63d887c68963124425843bb80d20eea035c6d700d516a603493e8855f089415744c780ca501a262c06d257d0e6e24892ec84cb18c493e426180a601647ee410b8a3e12c2041c41d082e0efa03dc0290cf20992000c2610002020c02e810b00f61b7c039803f09ed09860859319010506ee2b985b8821700048b9810b00b244fc041807b00a63f9c02e81bb01af088c06b816904c106e60b080288003020c000818900ba5094a1940018736020c02e92cf073600043c2915c8003020c1cd805d00f644fc35d82750b521e1c89f839b0926020c02e84c527ea01ec13a81b90106067c81b839b092601742628165098e19ac33d85b5007e1704258802909fa00023c3d13f0736124c041805d098a4fd403d82750b424c5c8c393770f0e21523c2c08303460174737807b00f2167c01f8039206e45a47bc858521aa137c0db8b63283a2c4a2d4c075007e00ec8b490370b4b137ca2741b9a2d2137c0dc44cb83464c621cdc0830b5244fca1d915d0f0a067c07f803b0db60e6c03d84e722d21a3c266849300ba4c5c26591870b421adc2d286e30faa23ac1f088f106aa233c97881428b4b16a489f86db010650ec8ae85a50446020c02e807b04fa4f6a3c2c5a9227e1b6c03d84e722d2))) (q (q (ReplayFast.packedGroup 6 0x9d48c89213007a44c49d7906d034a01ca297c52f0bea14d2460c03521190c0636380590e4a500c12a42ff8602245a051c5ad211d000e001805f01460bfc9608fe485ff0bfc0518003000233f496d88f28b1b015c2c644d78ed21a1a17fc0a30006135c2668001120e3f9455688dd1f76015c2d682ff0a4a3fbc46088ab275a33f402f86d527f60e34a0693e31f610bfe05189071fca23747dd85ad0002000c5568fe1032633f45968fe100be1b5496d930f1fbe0bfc5ad8fc8955b028c46e8fbb120e3f94001805f000216b454d8cfd0daa4b6c98793fb1fbe0bfc1948333155a2b8422083ed08f923760518fc9120e3f94001800107763fbc32885ab0cbe2bfa466c5ad2105022621482b50dde022245cc34907050a4e149868685f710fc1c242c78d4a1eb214ac7790eee12d2051d325014509a62c984b48113022414a40a380062d0c483917504d20b1c051915a858f1b3c869805f0b52149458f40a384d2000c02f8b430002135c590890722ea1b3c98782d521a6066c16380a321090b1e45c8b430002135c590890721a611c40cd8269000645d4367805f27f64c3c23384f322ce39ac73484cd076645e417d88dd085240d401d8f7916ba110c21f93a284d3000c5a188b90002135c590890722ea1b3c02f93fb261e119c279916701ca09a423b90d284d3434c02f84cd00020b1c842826903aa3d2a163c1891cd639a40cf83b3206a161401a85e3254a233428085090a0e20ec7bb9177043606d405c82b5058d3d2e32f8a84963f421413481d503224a2458f4b4380021d3445c4b1ba512421245cc00300be2c6c45c4b21a30e194427690d696370004001805f169645e4483c00300be4b0245cd2c12295213e13888b88013119424140038002000c004874f1fbd20363bc859480074c9400147158d924e62362c693010200c414e80a525724d4a001c001000644f4030914480ff17ec2cb400389ae002403f880d09da452c16b90d30002461c00190850322028e0ea865f164249f45a1400389ae002403f880d09da1c548a582d709e6459c869800100a24bc4266805d120e065c81a93952602074c1c683b122fa1b1412c884d109e4abc9d980c900064d6c051490780ba135c27684f322ce00048c384cd11ba4f8c81a48dd8b0a00d42a592a48e2b434c000918722b644fc0cd8714901b203403f800909ae1334000890700c2139c46e8f4b16364d8c9a248dd80ba002426b84cd0002139c46e8f4b8a76462c96182730da6454a46ec14900024d148c5480d8012135c2668001120e018427388dc8e2b197c597407f800214e426b800100fe01bc8a2913c80ff135c038818900121334000821f00a21c540d181a51e9613b42799187210a40d48b392bf01f6161401a8489101a4a942f181b50a02232c05a807f0fb13d2e0048001120e4e4c999471580024bc438a84ed230e44fc7ee471580022d8c48384e70e2a000497884cd1e96435c3288fdd8cbe2a727a5c0510d761d342d2868f228e40c412b819f0726420238ad1490e9a45aa130c5ad20fd042607d93b88013135c08484ed00123f747f282610d8e1c524bcc585031e177a38ac4d709da3f9426680011f921c547dd85ad1026464c25d47158002135c7e4865109e63f8c2768fe5099a01747f688d51e9600c428487150336065c7f08fb126020ea49ca8f790762497c7f785f10bfa16ac2968d668e2b01746d992a50afa16147d8803b1ef203fc09f897912f62dac38a8028a54b178c952849e9fdb06240cf8fb1006a16142f188cb11924abc9a8935b27be3fb43cd8fee8013135c08484ed00124c9489e526ba326204a004d325001142362c2849e902719440c885e084330b5419e40a38f4245ea004c4d7021213b42799167099a000405190d3230e038c00493b711a9002686980e300a206249bb81a5033e456c842839324d6204c98b81d5113222743fa94131076055c10c800908de4234064481383aa000c002815710264ecc41d80c904320b542378340a6ef40d401a85850bc6232c957935b0946127c8bd86930a0245dc15f834301721c4422187bd2495028e26b810909da13cc8b384cd00023ddc284808101be434c8c380a326ee00ec03993b780ba42140c881d51fd14dde7bb80df0102142405190d3006201440d2819f22b642140ea839324d64c5c44c889d0fea1fbc06480a526370b5498cc29706794c5e9ad879b22f549ae1e1928915ad028e7bb8031206a49ac2c280a32572127a084c1092631464e96f88aaa1ab4f7c2d590d4a2df4a443cc410982124c5a86dc6270f09423616a83409fd3295493a8a3e9efb16b486a41098002018408491451fb90426030800102123fa439993771fd504268b784d709ce0184266800126664e4c46a81092316014429d92c30dae1b4c84690db23263df40c881d5073a16bc8a0941502bd042603088d50926042401d930101fe4e541d4925f258617ec2f885fd0cf600a4047840f039e4e8c998903b86fa1652084c06111aa1224028821f0a76462c96186d320763df401a889701be020444c889d0fa61fbc98d81090aa6238a9d7c651032e238a9c9c4d700c2133400081a3034a014429d92c30dae1b4c81d908d23260e742d788e4901b20342f1533389ae139c0309333000145a6231848091c7238c44b4b1ba11245a458d90d6a6ef1b4c9614b1b8322) (ReplayFast.packedGroup 6 0x121453d4219882e0b3a08dc1e503ce49d4232864915ba2b8c2e58ae0822f062404b91ed01ba0204863804f012203ec01683c5226206dc08b9191059a087414c893501421fbc3ed4117a18e03ec01e848700ee491c0308587247216fc08b848b0b5a253448240d783aa29fa04bc11b237e4b6c9228097202e035c534415d807e13c403b41158d5e090a06bc11b237e4b6c922805f01ae3eac01c807709da13ac92187332481035e08d91bf261a0e3402f80d720da025c80b8081005a045427588fd00ee01f42d0803f007a06240b892272322431c244821d009e03ec8b9815c822b025c80b9241022a046e04b90170432490c08d84f509da2cb22c8c2b90485046e2c8805d0236025c80b8077099600f401c9213226246447d5826d01b62a522c8c2192486431c2c880d720da063c07d811b012e405c36385ad11c2075489842198236035c83680970d76086413a826f24264644243803d248e161c480923916b6431c67ec18f19b316342d68c1da5e622aa15bc0fb010200b415b4b5b80ba068c039490180c201dc29ac4e709d614d215bc48b1202163210cc6bb0236025c80b80d720da08648c8803d0b4a489c357824305720adc7d5906d2262072406d934884331aec02880330d222d6c45b82970dc6239c392821904a92d6e35d92ee965b204c91c4aff807a08fa556c7e30d224bba08dc4cd0236490c26c84df2472489c03093ec953b25a4922411b899a025c80b8051043e035c8368a9d244e13442c2923900c21b3403b86e9007a00e434f91911f56491c2cd835f0102046c86384cb22620e2406d8acc823700d424480fb120a046a54ec4cd012e405c3508b2127a601849228a698a7a48e248bc539202d035e01d80d7218e23ce02e819f00e5204e29c924081af44c40a4803b012e405c0ea80d72482204c91c85bf0b5a23cc92184f525da01f48df81a524260f0c1c98c1124ea15ba479c813247216b40a485bf01ae490404b901703aa064426c86b90b1a238445388ab000a4abc96f88f309e2489c34793530a024be2479cae9183a079423580c519b1204e06b92410076018459640d781ae204c92148db80c2230627680769027025c80b85390b2348e424fc061284104568df92db0a76491206bc4e10ca2025c80b80e30a8e07540c8814900763fa40d292130a7248e406b85a100c2025c03b84e70a6a03a696091be81af01842708097202e07540c8804f102623243929413022a057c8df838d25f5025e02d849f244e00fc590807700e6490c26684f109ce2ab49209239012e41b40cf9131218e16b4935858c812f016c24f92271642490c48b8fab007e01dc273923909e2490404b90c70b7e16b4898810701d219440db8aff1cda29a204bc05b012e127c9138b21248600fc03981a3242609d48df82ef01ad127e02d88f3099a23049098a9d237e2d6c03981a5034644c483690c7093e229c2c8889f256a236c7d58917248613b491c86c70b191646460921300b62d6c03981a520da161401a88f3099a225c25192430d3616448c8449f9182484c02d8b5b00e6068c86381a520da44c447984cd255e201c24f88db1f552d6e54e91bf11e6025c02d800f007a4644137924309da13d491c92410a6e034c17b9244953b230490988f3099a016c26383e305de490c36d92fd0d1e48e41c683ad218e4b3402b8489034a41b42d688ee9183025c02d8f3b1e722d6c8c8803d0b22490c13a91bf07c60bbc33592fd048609141a482b7055610a423480d48b23016c01e807311e6133424c84ed09ea1a8c91c92410486091415c83551f5614bc284859120da067c89890c70b7e03a42d68af28b2300c40c485851182164444f48f3812e016c03b802b007a00ec01c919120da3eac34d88f3153a484c5adc27b04da490c26391be953b132c86391310b0a236c95b84a291e7016c46ec4df2486136c268924125ca48e2402c5010ad5025e02d88f320da2a7492184c7237e2c8491380350b0a2374007803d007246447d5869b16b601f40c4809724260d6411a88450b234ad467e811c812f1a6c2c280350912087c26590c7226203ec02a88db100a164495a87d3108e227c9a5809709492d6e02d84cd09da128c5ad923891bb016c03b84cd11b92c8601f84f300ed2a7648b8fab155a23cc836805b0b4a489c01f807709e2490489880e9036e194452d8e6d153923ce02d803b00ee01cc89884cd0312067c46e90c7244e13c427384f3248248e492186510d723df42c648dd80b623444799243098e46fc03b84ed09ea48e489888dd010e0c0444c849f20da067c86385bf0b5a2c84630c3c907860e4c630449f806a161424f84a30a021a6c9dd82b923212376920849911b92ab635986bb07c646fa479c917155a23cc9204aad955a48e402d8b2d89d601da556c8d10d722cb49a8858d155a431a67ec1b722612d6e1808898968704ac224863324952cb6347933e96430694909491780b6021c48b8b1f8e624912556c19f0b4a41b248bc2f701a5241e479874d23da1ccc92282f7271123ce2a3849911e514d692092270a6a405c028868f0d76241c90993390b4a1b8c1c9906d11d2431c0cf92af228223547d547d7806e128c11a857d0fad241e80b9241120e44c40d1865101c6431c54e81d524ea29c2483d22724822354479d13111bb3eac29786510a12197c63f453584de)) (q (ReplayFast.packedGroup 6 0x1a443fa4a998d5e012c25a4a6981fe0de40a14a5d86f60912529c04b0965253635084ef0215251602491848217011408549358a2e226c44546c18d824f3a495c6a312530de4122491d86b62472490c69b26a520f6366883c923b1a6411a49178d3634b2483c4ef0dd1241627d86f091bb0d241e048c1a6060f82451c6c104a9213e1e1839318b920f6274838a8fef1b343744375855610a2074c37501d10c0602d808706011fd6017829926951fc602a8393288d1f963568244819300dc26980c904691f6e1a4846707811f662f885bc8ccb111c940453582c64dea160c05d034601e210bc03d00be240208bc6a304850426139931526c24cda064c84111d24e72050c1d501020a64017804f043a03ec0db80a10fda1fc43f987f50fa620f442380c90cca085c18c934a81db17ec32c4097806e1a6c409835911461f9411a400b812e47b400582c1247214d40769191021200ac01f803b0072489c8368fab09a2161414c88dc8213002c160923901da045c921919100ba025c8f68109099a135426880752482489c0cf86a1096641b4898810b1f560b3440b829901ce0b4e0db8a5c8213002c160923901da045c921919102121a6c3fb4109822e490c8c8853500ba04243ec87db244e03fc01b906d05a6204a084d1910a6a025c8f683550e3206240cf81a320da484c898803308e2042411a48138b0a128a3edc53500ba1f6491380370fb60b4e45187e5046a01cc0cf81a305a51fde3ec92268fb700dc251857d0b0a41b40cf81428fb3017459042d3a4260d648364117a3221ae408b809723da00ac01f803b0072489c8368fab0b0a0a6416940ed858248e400580ed24861ae401e81178a6a017404b91ed00ee01cc0cf906d0b4a489c278811681db00f4005853500ba025c8f68b210d4601dc0399227048a13d40cf9131248241b4076858515321de42cd453580ba025c8f68f3b1e7214d48c8803d16b6484c13e8271120914d613c826b04ee490c8df85a924250b4e13c84df11b90b06005809723da1fdc02e809723da00b43ec924282370d643f18109a6060f92016c05d25c5002e0058fab0072204c91c8061005a2304921402d902648e4030802d0d664b644099239012e046c8f640e9858208fa016c813247201843ed802d0b4203a42d08535230500b6409923900c2431c3ed9017009e002c7d58039012e47b401691bf05ae09cc12a8851275a14d403a81890212062404b91ed04e60694909913107260b4a29ac061099a14d2016c8132472018486387db202e013c0058fab0072025c8f6884f099a139c27592272482122434780e500e64c341c688ef20da00b4494484f90264f2c91c4813a18e1f6c80b800b1f5600e4409884f25da46fa427c5ad009e00e404b91ed05ae1b1c4839243122e22ac45793ad0942213c909807d03120694084d131021241b248bc5ad097605642689241244e1a8408549078d8e13641398b650975204e86385ad202e013c04b91ed099a204c92186b9097622bc2508907237e09cc98a4907899a431c2d69017009e204c92186b90976229c957805f122e49042789227112e41b40398fe71251204e80b84f510251f6e0058fab0072431c04b91ed00b601dc03984cd031224748df8055120e48e42d686c70976229c45792af0942213c90981a520da03ec47081d3270e0b5412a826b0fb64644921848709e6491c9289226920f016c04b91ed09ce13b42759227248649041398906923b016c0058fab007201dc04b91ed05fe491448e923909da1cd4921491d80b60bfc922800b1f5600e403b84cd010e431c04b8f3b1e72015c2d686bf0976229c9578b1f248613cc48086cf244e4644987869b006e4d4c17c8501016e4e0c22682ca8fb31cd454e41598b5a135425d400b8016405c3ec815891bb1a6c9a592a90945056602d8091012e47b403b803f007a489c8c882cd053223740ac8aa68fb3025c8f687d924721fde27684eb022e490a3ecd0c70016405c3ec84b70b5a16fc54d87f70fb6490a3fbc09109e613d491392410a5e142457947db80b6025c8f68273237e0bfc39a92448fb3025c8f6815981ce44c208dc4eb022f1d34920400ba18e025c8f6808101ba045c266811b03a6002c0ac802d807600b40394159809e025c8f6806100be48e48df85ad0d8e0b5c3fb84ba805b02fc04b91ed00de06948988fe703ca484c23891bf08d611949ba400b83a6025c8f680dd0102431c83680fb031e00b43ec804f123a248400587db275a4ecc0ab815901920e342d682d505ae48e426291be8fb341b404b91ed01ba02fc048806f22623f9c0f281b7237e102c23582d70392297a08dc117218e046c038806f125241b407d802d0fb124a604b91ed1e763ce40d29131242639cc13b827d04e24644482d243120246fa3ecc06f0312025c8f680dd0102013c04887d920da44c40ea81b7125224ac52c800b1cda205c9d68a85150217149dc49018d9e1a8c408d3fb261e091444182428fb30624027809723da0694898921303aa39cc494892b04fa09c43ec9243237e20443678d4327f5046e08b809723da037404090c7009e046c91c85bf0b5a294c0c89130878b1abc122411b8122139c27684eb244e490c920852f091200c42849141128a29fc527889902961f4a08bc07d012e47b406e80bf218e045c83681a52262484c23881d50236) (q (ReplayFast.packedGroup 6 0xe1aa32c3ad276127a64f494651b4127a614c829d1ced25264a482db05ae3a624a4c60b0c0217e43038db505b2375249bc1b3035e0362483c41108460b3c30581b10bf206cc49b8eb51b162524730829f13d214c429984910052088c73e867b0ce6273c13789071d6127a6730829f036206cc4f4850b0a1e3ab47528491005219cc27884b09293362c75a841108460b3c30581b1035a17e40d9822125ee00a42998ea50a1e27ac4cd8099129151ae74282d71b8151a60d881b328d14d0e2118419268551a612182210ce200a24f4c1b1036627a44f58028a8cf13cc98ad31504f209cc72f53159cea09ac74849378e8a104421182cf126e06c40d98da11d2a4c5401482211cee0a6413589cea62b104421182cf126e3a546d081b3035e12442498ef31e0e00c4363805928ce39dc14c869b04d64d2c98a883ea8cf19c412153158e4a4c5412a93e51ba124de30581b10bf206cc1118029092219c429987451b4224dc1218e76926f06b414c89eb131a026c49b546585363612a31c15103b122ce316844b116530762d58c1d27bd50f610a943ca8c3027c0e1545f892e124c2dd54518a92184c04f81c3228a5142a2ec22504460c0aa2dc61524c1516694d80412829515e1068213147951562b98596a8a70a4418454518c264ee2a27c32701f1512e234864902f207a2a24c61504165102a22c46902d20792a21c64902d6079a154c64902d607a20bbc46902ee0792152c2a908020a92a20c4390132070aa1fd43d14c607d453d543d841607fc5c054398ade14baa19c62f0ee250caa1bc6290cb544c630e9131278d4f1631a93c4a82b18d4a0a54358c6a50ce22887bea86304ac1c45427885e0c4ca13542f8d4a1c34a0bc67d0efd0c2e31a9416860f0c2c20b8306902f04b440b53c188924f02a13c285054d0ffe1ff8d31184207f457754258f96357aa11c12d0b2d507e3149190a83b18a4936541782565056228924aa823114494d8523028d4c0e44d8834a02b189c95842638db2098a481c76106c90ffe1ff8c212606405448184432821504e3799400a8230fe498b940d890a502e231833ca51718942b55015a60630841ff8cb325162f1c221862920fe2bbc98b865f1626118c291872301aa336ca0080c10e36357c37b9014a813111480b540788c6500e2229316a803111495853ff88c64ff62219316a7f3191432d85f30b794fde21f83f309014fd603292fca7db0a1406382e2a78304ac0e451879abe1f246ae51738d52090a56ac2e322e6150a565c439230e1d844168915278d21f621f848087ff30845b381f707fe2a52436c83705c50ffe9818c2116ce07dc553832918422d9c0fb886d088649ac9e08ad50886073c43e924b020e02441ea814f06c20ffc55d8acb27d7118c434c3f509010ffe22e828504960ffc434487d8de61bdc9588aec90d3031c16f43ff90ce21a442e887d279a0ffc1cf53c183f607dc3148aeaa0b301a497e436188660d1c1e6822b06c24f04154486d90da3082532c6a904812936088905890db29340fb81ef14c920de41b886ca7d3110c93553e7a78e4a340e253e18c4646429eec40706c54f6e35686a90b694f4615493c106d14f3e316844524254f361428317054d4f1e37d861d0f754f1622892b0a78711440e653c190ea217a9dec56900014ee627c8516a76f1a949fb539784b64e5a981d30318414ece220930125714ebe0d38039206d4e762209300a7271a9c2595387889e4dde31387bea6eb13e42885363826616629adc62926b54d8637a8510a6b71f049258041014e047c014534990fa20ca9a2c62924954cce2bb8104a56b190c95a532b85921aa41225303a6064a2c95b8bc6a64b110498bc3f909014c0e6ae81ff15dd240e48181ff03ea2992481c90315d54c0694d8635057e4ac297dc12b070d47b6220833923d94be62b985baa5e7189c8c852f189f2150a977c133070d4afe0328028a5730fe424252b7a4aa2c4e2b5865e949b2c4c0f88a4ca56b031c0ef516f8da245ba94bc46125130fbc23e52698c8e49a2935c46124d54a06230844524d70fbc2405261821a070292bd29706c9491e20e82caa48b15cc2ca52438bd2145a920c139249548e61fa8484a44f1dcc3df52138ee21efa8f6c463090546fe3148d58a323191432d518ba28a144a8c3c4330c2e027c8c2c113038945f6311865aa2f31b3c13151738fd6230a40ec81d0339451644d8828a27f1b5c9f744ff89fe1832898c9111136145a40ec8011039431e164828f0e15421e0249086a11f11841f39256a11b011c11f508387de121283fc629255541b631481cea02f11841f684809fdf0274060831503ba4cac7f6c7ff10691fd634d87f49fd316142f192df006a227c4094fe7833e4e527f1c1990b0a00d495384a29fbf29140638a3e9fbb1a8c7ddc03d04853ec67d584ed02e201e27d5c4ed11e1230648e835b11813df603192609ef31b1c12a486b82020d4a204c2e310d610227bbc041016d3d2e364928f0dd13cee03389689ce71f9c4454e6b8b5a238217fc06505fd350e35d86e29a5b1aec99b4c5d888612025b2c04304852cb63568240845f0d6411744e58d421392529c6af14a524ae023892a8faf1a6c3eb4b1f8c92497a3abc75706a52bce97f847307c91e2e020878a95c31abc02588108703011c356838104892b7602284ae953b) (ReplayFast.packedGroup 6 0x108c18189f5082225cc16481ad09ba19ec4f2898f0532027c73489f3010a4d3226ed30b00aa3614075841908460c0c4fa841112e60b246c989e7099a361c55182991cce137473a4d878c1618042fc8607151a4b8c6c34d93836206cc248803f0051279e98580551b0a03ac21189f5082225cc164860b035a18042fc86070a5a2a5c98a89e709da361e6c38e8893cf4c5430586010bf2181c97189e71b0f09ac8c04d858832108c1818973261601546c38d7b1b0a09ac07282d7151927d6985929d1b26108c94e860b13ea10444b982c9261601542fc943b0a5a37dc9f282991ca150ee20c8423060603ac0d881b3007e5014014868112721c844a453e58a7236ca54bca5b152e027c54553a38e9a36724fac411084625cc16482d30c1617e424886710cfe51da4b9d30b00aa0b4c3058423036210642fc81b304424bdc01e852d280a00a44b9929d0606364c4fa9399129127d64fa85091bef14e46e04d938a7235ea4b9c493082206b420c81af1b263b8c284899b137a391c0db81ef03e637dc4b98a07034a11f299ec221007a00a2985cd9700aa4c2c0738e4893a306c40d989cf13a200a2985d29d1d1a365c02a84230362104420c81b30606372416b893b127200a401e82c900020a6455149a5934a4c3a6d1cd930a6e368a81dc5371ded3b063b4875c9d7b11cc3278c6a995f1e7c2de4a9d8d3a107c30386ed0d0e1e843cf875c93fb1cec77449e98ed21efa4f3ce8d1d0a397c2848299195d276636684e493af3a64744853d1b6926e62c28c1c934b4a74184499f8c0217e432d856e93334cf405249778da61c724b8c6ed12cd25be96982d292cf1b2438e49638b06277248dc47d08e206dc5ca490784f22a72452c0492745212e3a58054901f06c40d68047027d094e376936483431ae499b405593d23ac402a8ea11b160b4c211841104a6068411082230592398473e802f0d2209ec35d88a513b21b8c4e788e911ce027c957880f26a63aa42738ea4834327a475880551b16212c7508411083238ec23e81a0909727a475882d328e2094e26f9475291506860cd81b1035a06cc0d781a1163a094c014803d1cc209ec5204253835a06bc4b1896703e625ba0d0c1b1035a17e430381b300e200a424886711d4a068413d8e61048a094c6f58597036e16144cf425389263aa42488ea50c02067c1c081331c2a517c75e85ad0b0628820d0c98b126208244eb405593d23ac46c582d3036206b40d9805504a6522c0d08ec1034638544258e3b0a4a069473e8deb036e22940148493134a16b475448a5835a08844c4885384de3982425c9e91d62015416982532916068c0d886010c0e06cca2f85bb005238ec110841108460b24340867305a606bc1ff84e709d627f20d0ceb1036206b43008607036606bc3c0884b034237ac71d81b707e2061c2dc8493005208841118e611cfa09bc4c4484b9d6206c40d98e15109600a411082231cc239f4348826f1149212e0c4849109263a947548057183a06942c28dea84a701544f48eb10c02181ca438e7d075e094c2de884b099a136447e8ea8909706bc038890684a706c43008607035e0eb40c3943b0b7101564f48eb105a606c40d7805502fe05f41c683ad076239f47608253291251cca3f948328f9094e30386010b72124c76086bb0b4206c40d981af291600a41108e610d2209bc12b930b00a212846dc93e504a501560d881b31c2a5214425849100aa00a41118e7c909706c42fc860703663a9404a8deb0b2e16140c7897712ea00a204ac1b1035a17e4303813f207604f202ace1500aa27a475886bb05a65214a458d8b084606c420881ad0366124497b802905923984017869104de025442984e710963aa2429c96d12be026448f409580aa087c0d681af12e2246c4cc89e7137202540a5814f10a5522e26684df09c23a9475686a7142d52164f48eb1290a39f4a43d4872913137ca3a5487a8e61aeca3f86e32907520c474547384de51caa42d4851d521b6c3008607075e16f496154859c2a3ac435c84d90b1a229ca41d2af007e00ec75288971bd5520633a870ea8ff1a3c3488ea500963982a3ec6b70dc551ee11c82c8942f147425849fd8c1617e4a3b49e99b16182c0d885f9036627a44fe802909223a94a3d8ead0a5a142475686010bf2195c3278a16a8f727a4a0282d30d3a51e2a3bc52d0e1d27f64f482d3044639f41108e610822108c16486810d3a06c40d684190bf2107c38687bf0f421e6c3b887731d420efc7608145072a37ac1ac89fc901f088c73e80590d8e088473081b1035e1c949a8858d27be12ec70a8ec10b42061c1d8838d1d4209b44075405836206cca024d538a7a36e2578d4771d5127a601f82d31d4a00f401d8deb0822108c1648d8b035a17e430385850b2e354c756934d0a1227a45e4809915e1354e34e86010c0e13d437486cd0d963aa476085b909a216ac6a9547989ea1ba2a3bcead0a7236e2a38c1af120f0ffc71d42d3920e0b4ca389475807e3a92a38c2d31b163ad44839471053e51ce01e8e60a8e317e430584990a660b4c6c58eb50a1e241c2088423059e27a60d68ba1007637ac0db8e3a85a7241c2088423059e1d146d0803d13d20b4a728c0eb0a122aa2169c2d3253a3742169c03b1c0206b406e82d31ca102860c580a0a8df020406e80a48d8b143c362546d8eda))))) (q (q (q (ReplayFast.packedGroup 6 0x15402d805f0606266c52289bd1fbe26d46c5818b1bd52b067ef8a7502a22b024dec9bd1b7129162fc860709e616649c9499b858a015402d80610832108c02f830301ce0de424381ad0bf2181c2ce8af11b4226944a48a5f157e29144fb899a9b432bc402a805b0832108c02f830301ce06bc4de8fdf1b1726d49a0818b04e63792578c05500b601845784d878142052430085f90c0e01f403984cd09ea13ac026805b00be16ec04a859705a6361c354896b04860b146c58eef1bfa03247814d8b843e1aec1398db91b163aa415b8dea9b0f181c2fc85970c0205242dd899f16de0324623cf0304de39a25b7ce6704de3bba4cfcdfd04de378a4b5c2bb22e50b4e30385f90b2e18040a485bb1d123a146f280c98b5a16140c78b6e810b06bc1698f1712d613344cf8ef3010a39dc01b869b09ea13ac7918f070d720324137827b1d2a3b546238e290b1a229c95788131c0200ec0d28094988f068c50bd46516b503264b582d31e2e13ac78384f51e46267c77980851cee1a6c266942d12d60b4c78b84eb1e0e13d4791899f1de6021473b869b006e13340d881ad0946204c2be8e01007605141aa80c8810b00f41698f1712d6021427a8f22810b08844cf8ef312d60b4c78b81b10c0217e430381b309d63c1c50b8f350b2a160c623880f00de067c0148e2928be0212623c2d31e2e25ac50b899f1de613ac78386b90d1e088426681b10822107c0d981af1c0200d4409889926a21634714805d005219c4122838703460fac0be4a1792d60b4c78b84eb1e0e1ae44cf8ef30d1e13342438ed5070238042d28fe304ea16ac2d68e951e720eec714499f85a63c5c278896b85a6267c78b48c187262302272c03900ed0b4e2728dd1188e25ac1698da1008a139c0308a16971f06c40d9822300da00a24b5c5470bf2182c29582d3171e3682272c2d31b42151c30585f912d613942958b8f80724e024b5cb8f1d6a06bc4b58d7b85ee03524b5c96b1e0d13961698da1008a2e3c75a81b3035e019c067940505ee3cc427287331e452e3e5c782d31b42151c2118411061e0b2c30581ad0bf206cc05c80b3008a14aa5c7c2d31b42151c30581b10bf206cc0218b8f00c23c1c02d85391ba12e3e97b852b270125ae29b8f3081b30bbc06c42d385a637440d981af24b5251e0d881b326790b4e2a3860b0bf2024429881b10366020406f82d31d2a14ec29c8f311e0e124c3698061171e4b6477984ed006214247919141113a1fbc052829712d6251c014496b835a00f44b58a96971f018401f8d9309ce19cc25842d38122017c16992db171d311e29c8f06971f14ec7984a5d94ba091454ec3790b31288632792a4942f501496c496b84de39da06cc1b3035e019406c4201835a06bc10081ad035e25aa503ca8503de29aa4fec0a100c224da4fbc9f513a1202e036880a93eb14ec29c8f0a93ab0ebc2de49d18c1618042fc86071b92375429b8dc4937b37341398db4840326f452c820114d526f610681f3150926d671d8e4d04e638da4d2c01b003a1b2454e498d877a09c41c98c4681cf039c4c649919822030466740e780aa039c6c580db00b636e2073c0e701c2016c6bd498d80aa38ec6c180dd00b636ba4c5c1ad035e249c49681f3127d25be01b869b12de1fd24b5d43f15c524de4b584df126d25ae77184d91ddd24de2688f02909719c433980288f8f39e429e8db281431a9c01f84f1142d02162d68a2080ab212c02a8d93014101560428d9d00aa108c20882210026088c1648e75262a0a644e840a1810a367402a82d3084606c420881ad036624dc94e8dcd12d639344c587c7059239d405082991bfa263401d80288f8f108c0d881ad083206cc354803d048a5014014831d066626444cb8303211e4fea050c0dd262a39d436a827701423b443e38e2493174a746e680dd0362104420c81b3036e37f401d802900e60ccc0d2847d127d25ae0428d9d253a37341698423036210640d981af1c9a262c0db8dfd007650140149399136a0c0c0ea81ef27f638944b581711fcd262e0428d9d00aa108c0d88411035a06cc4c58029007a0b2473a8299171924de0428d9d00aa0b4c4d2929d0846106418480851e4e24dc4058dcd0a7a3c0a4d2cf271dde108c0d884190bf2181c0d98e91060a0b644d2931504e21aa401e82451da200a424383791e5616746fe858913ed26960d881ad03662e3c4ea8029007639340db8dfc810b021402a82d30846104420c869d09ea1ba436486cf280a0c1401e893705922524626842308320c141948c96933715f4087880f1bf125be9549352810b02144cd86d512dd266e4d2805513363c6c39a8f12933702141118d9305a606c40d989fd0d5200f4122940500524fec249908f133626f42848da2937b124c81d499b8926182c2fc852d035a06bc4cd89bd140e07cc4fa49fd80aa02144d28d870c1617e41118d930a5a108c20882c9274639444fe8ef6a07740ec7714d87852e4b8c8a68d86a5c700f4a34514da7460a648a64d879b2e0a640004d858d9e24324d2c4230832021436789a493eb39244f9ce470a6e39524f3ce3504ee38fa4b9c03b034d021694e8411084625cc164930b00aa0b4c20c83031b0a02144a4871509ba0a644c78907108e4bac4f3914128d5279e07589331b25263e6e682d71d21137672f82d71b65021602a8d850832) (ReplayFast.packedGroup 6 0x6c40d986c30052088c0c588528d87032420c8095082211f435ec98b0cab06b40d78968875f03240d881b300ba015401c8c27075e214c1118d930052124c32a884b09ed0ebe02e805500720b4ca0280c908320254208847d03171ba40d881ad0c0217e40d981af09ea196410088e1134e00a44a389c48193265c1d780c900ba06c40d7818b04460eec36792db1b2639649fd890d1caa390c35e838d099a13b45b88e4702fe3f9c2d581890d863782064c3af132e032404a89a50317062c71b49a59b2e00ec0d88411035a10642fc841f0c0e088c02f86cf1b264fec1e0879b070a16540a240c9812a0ebc705818b1c6e088c02f86cf1b26243427681a70191265e0c58e3700be025471d8055184e279a0c5c0951c7e09c4136818a91fb3844138826d1c2a365c70748e59cea09b474844c9899209ec13a8e5e899339941378e80875f025471f8e4d04f609f40c5ce351b2e38ea04ac6010c0e06bc04a8189034a068c4d2818b04460ebc6c985bd0992239447e893707fe382c7238de11c86396402b89b891cb088c6c981a3034a06c40d681b3035e1334038940500524fec249838d07da23944c58969928e26dc1048986928f07c40fe899691cb382c7238de100ae390c2d688e491c306b40d7943d0401212e291938089931b3c1f893fa831702540d186010c0e062c2648caf1f5513264d2818b0926251c04a81a5084610642fc8607035e26d4264859711c2212c27584e5253a0ffc4b484df061a3c9c7488dfd1b3a373416e858501b62afa425c947036218042fc81b3035e19644de83ff00e200a44d386511095269e0d681af129e269c0f889c2937b136c26f8f128993269404a81a3034a18042fc86070d4e00fc27385c1280a1664264899f8f3a16f2470cb6f1d0919560d7807707fe00fc49b418b934a4a744d280950346108c20c88e1137a267c0389405031619541fc83410e3a0c3232ac18b280a17e430086590c0e16ec21181ad0832107c0d9830300aa1c849c080b30e121e7c1e389d507f22dac71b86551d19267e34e84230832267a4dec69d0846106427a899f89ca1ba402a86c907f20c341a048e1934a02540d181a5031226d44de84cd00e2275c05088e112d6309c02a48e18c1618042fc8607133e383c6d98e752302378c72f80fb03aa16b435d88e0933f181c2fc85970c0216ec6c5899f1d2238447448de50d7203ec0ea8e6a933f06bc623899f04de2dbc712858503aa16b461649d7836206cc27b92f715e126f604a89b50346180430385bb134a06c40d981af13ae0ffc49b80a125ee000c62384d51379269604a81a3035e01bc02d805f00c226944da89fd07fd26d64da8a451b2e38d24fec095034601bc02d805f00c2269400681a50bf2181c4fe893715e24e4c243859893af06bc71b8e911d1213641ff49a58c02181c2dd84230832107c4d2879f061a0f1c4ea89d716d72dac6e28f0f1e160b741ce85af199d2dae300860b0bf2181c0d78b6b1e7e39546ea839d0b6207546084b6b8a7a376c2d6839d1a4527566d58b6b1c3d025604a89d51b0e016c02f806100ba384470a8dab1c3e09cc5e64d8793aa235402a4c27858a4b8a4eac095036206bc6cb8da113aa383c02e817f02fa0ec46c38da3184e1bb44bb86010c0e16e26d1c6010c0e01f427585b8984f39e473a8733000127564ea809500b6017c030805d1b56384470f826f179b38944d28b6b8a7a38b24eacda1012a18043038d871b4637444ea83b10b7202546d08d871b4637444ea83ad11aa365c6f5807d04de367430581ad0c0217e40d784eb09ce14b432c89bd16de14243288bcd184e07bc5b54deb9d2201f425e8deb25a63a626f5c4eb0e663a324eac6010c0e389413789d51c2137460d886010c0e06bc0be8e2504de38441d7930d0b85368e0d881af02fe38941378e1125b638b49608e1f1ba24bf41778da29ba34b6c7168e1f1ba20f8c6d14dd19c3e38b40d981af04ba033c6d1c53d1b55361e0d881af0f3e361c7d5817f1c3e38cc30085f90cb6194c2d58d749b43365c04a81b1035e382c02e817f02fa0ec41d68e351b0e29126cbc03d12d5361e300860716e22b042dc4b718c02181c27685b893e72c744f94ac18d3a1fda04ac095007600fc30085f90cb62b040c8899a958301f46f08e430bf2181c2cb80c909d616140c78e4914a215945b849f3a68e28f24cdc1af035a19849bc40c98c02181c0a485bb0bf2165c7238e430192378204ac09500e5212e4de800085a706c40d9884a831706c40d9867f0d0200a204ac07d0c02266c4688d8700c2017c0c58149084610642fc8607035e2bc44d284f3061a02542dd8659067a0b4c15f89f31b2e372478d8e4901b62b024f9c06113e6108c20c805f061a01840d681af0cc2368429c89d09b4306bc6e28f0b15830b745604af195e226f46c58539188e3a226c5cdcd04de36d2578c6010c1617e4303800127ca4602522ce3704de39324dece8d04de3c4a4cdc18b1b0e266c039805b00be018442989bd0292180430385bb012a0b4c1358002937b2694030805b1379266e0c58d87148a01e46c98223133529160a486010c0e016c02f806110a626943cf85c3000626f41358e8d13ea36d24decead13ea36e2429d31510a5266e279946710a73ac44298e7c8317361c2118419035e1aa4243824512d6090c1bc82c501ce)) (q (ReplayFast.packedGroup 6 0x2f3621c945091c7137c47147c789be1f1a4dac62f13690ebe0fb83ae971f15cca114b71840e516a5b7c21528ad2dae32094628d8b03743624af188924bea574c44f26012b8621a9260845f09d46964033806608ba0acc05702b1245e0178916902700d44094ac1887227424a4c44b129123f621e88fc90a701844294921806e248254dc0591ef1291602e8fe6948310ec9e349fd8c5e4902074c04301d127de139915c93eb11947374889888607321b9c373111109a63558268822b012c08a49e7888a40524ebc4f326210aa623282a893ab4f7415049d18c3e51824e2c61f104a51824e1c6470cb526f60e79459016d26e630c810f087a07023bec44b02661df41c3442f885e0cac23c49b78c3651023c5c61f0f1526d609c89a58ef216624cdc44d26b5265e0ee8fed01ed263e320815103b5262e19788de92e313e430b85ee92d31de49b1416982d211a41de49498ee61e1a4a3c4451277119498b4937860a0c2404392be9263111c923838491fb18840e148e181ea1fe43fd882f111a490c0ee48158e12051a3c5c09b0385071e27c8285102902ee02081c701761e2a444c1010ead214e27584e490971aa416182428faf4abc42087d684d3012413447f1806e1a6c25147c784ea4ce232ac05d01fe067c0c146078b1a4f5c3f844dd80be1b6457043af83de07ec53542e9852e22da073c39304ad021628e870a80ab07545f040039336025404281b1035a06cc17484cd0006015442593810166265c2808527052e19541d7822300524a740738930875f000c02a81af26fa000c02a899b010a265c17484cd2702149c32a81b3035a02cc14b85011096025421181b108320c0c07383af09ba24e449d8028875f025417484cd010a266c00180551096265c9c085010a4e06cc0d680b3052e19543e384c909da262c77740e7928e132447e400385d213344cd8095010a1804303806100be01bc02d805d0b760ebc07388532702265c29387c700050ebe20c8423060606bc5468a4114e22a6c0a888e11c290ba604a80850846180420c860705d20154073806100be016c02e83030b76222454689371d623aa470a83af0b5a2ba249bc09505d20154073841900be108c02d8303151a22240308085131e0ebc54a48e19c220b5c6d543af926e028427083ae91130ba402a8095010a25c4444806111c1222602a805b0832017c2118303129225a2174c99b010a1804303884b132e0ba44d2940500c2017c02d805d0b76000c3e389370d9222223e3c1b3035a02cc14b93810a02025426487c6934b266c4d2807689931a6c26449a593364e0404281b3035a02cc380884b00c2017c02d93431111266e006803900a9265e0d681b3058a02ca3e3c7c71dc5262e3a68ee8899300dc26446559cc23a9401b8654875f0ebc756496981ce2a32444c8890c1618042fc86071e363c2c29c8dd49113108c20c83051111251e77480e51b8123f600080e51b65239601b869b269523867548eb900b6354a444c1af01aa27dc4e8853d1dfd214e42580e68f8f37dc77446c3803a4dc232ac095010a06b40d980b50166140414b82c51cc21a6c264d35325524d2a20fc41f148e043c530441f8226044451e44118d1e4d4a1d7ce8d05ae3722169c04305a5025604a80848403012c4b540e3857e148c05c40c991f2222204ac1af0192038c1ff80951b0a088c02f8d93259e24da0c5c171034d025606481af01c60ffc1d7818b1b2e025426488e51582080474484d509a23a340508e84840310640c58d97075e025426488e501c62434365841f077e0324208826d1cf60e5424084751a31038e1d7818b1b2e032404a81b10c0217e40d982010992239427a86590caa09b400086510336269c4cd806f00e24a7401480e31b6519562fc86010cb23a34328819b1d1a06c40d989a7133601bc038929d005236d4071c0e312a508061d780c90c0217e4100849309d62e3c32c80710336266a100c18b25b6017c1d78d970192214c32a87c70c0217e410086c309ea1962429c0950822106424047c7836606bc17780ce8d871b0c13d8dcd1e0614f479346c38c1618042fc86070f8e460232ac05f044606c40d681b3035e2c7432a807100510ebe0c580c9012a0ebc0d786c311c2214c1ff48e19da2017c1118d9309be3b12429c05f0446364c76286010bf2214c24992c109d62e3c32c8ecd007601c43288df128aa4cea429d2db1db23b2447082ef10a5238602f92db1db206cc0d780cf10a714f46de46c3a5b61a7436784c70dd236f427a84ed13ea3b321d7c095036606bc1d7925b1b790ebe04a818b1b2e13247688e810192108c0d881ad083206cc05f83af00ba1b0c15f8d8d01b6214c1868ed905ba24ec52f8939036e00a401d8df090a71a7430085f927a613d438a86590faa0802361c411083212041a143af8192025470c81d5083e10641de80bf031606b40d983af01b6363401c82bf01650ebe0c580951b2e13247688e81084610640d78a7904960e7453a8edf061a1b2c969418b819202542118419035e0ebc0c5805b00be0c0c3618e191d4236f474080e103aa0b5c53a46c38316025420f8419075e017c1de805b001a0324208847d11fa1b0c0d781d510a6039c07180e110963ab2429ca7b07a229e2361cdb504e236e2169c6a9058a090a0c5c05500720b4ca028c270192106404a841108fa) (q (ReplayFast.packedGroup 6 0x39da795c4470ee6252415d83849e4f026c0df4b55829e0f545aa90729c0317f4053808e81b303647008463263d3c8e21e878a9e270f5468a4e019c024c7a74ac43d24dd38061fa8e009c8f15e43c6876d1c8d380624280d908c2373406c846108ca34946478e951af6380274ac0d908ca323c74a8e01986e339c0608e009de71e6c0cf83869d2b03642308c8f082a111c05f8ce7049639dc87583d50e621cdc3958b7721ce439487482bb0706016c27a812f00ed395622e8dc9106a1ffc72a40d981b24c7a72ac0c31ca9383e22388d51c1d38f630085ba81b30fd406c4e0fa8f601ca06cc7d501b105de1a483bc81b34c7406c817707ea383c0bb8e9507d63bca707ccd318d60c6c60c80c1088e38f47078e3b1f9a0d2499a84289d2b4c7474a8cd302ee036478983eb1c163452789d31d1d2a31aa48ac9150f753c2e15984289d2b0fd40bb4dfd83d2018c92f4ddb80e6235401d81c89413437c7e682dd21f514d69c481e4830701740be4177a63a0364032c183088e11f46698a0918d60c6c71e8e3b1b620d24214853507821b64987806502ee3f340608c188a6b43bc6d8834900d24c3c36790f704f6433411c853516a936c61248dda8307111c23e818319a50dd601c80748307111c23e8a0918d60c6c7058e3d1c7634541a483bd00ba2d540b18e9481b33c4c0c1931d07ea0fac6358cd304924bf49fa806903ca30640608db101b20dd46fe41839e260fac7918f13263a0fd46698d1504960fdc0c18c191e3603047e541839e0e2d6c02e800f00223c2c0c14f239e264c741fa8c6a9e37016c039800f019d1c669d887189e2f1cac3dd481d887a20749374f138682111c2404f0f86de10a2785c6491bed3c1e0f28f0380b64b325aac44700ba2d540394daf84f6432a5aac23916a9036606c8dae9dff01740c14e95888e10a474a812f26f53bde02f93fa9de74bf49fa806903c9371600b80b493c31334371497b92f60f744f044c58c5e3712131c263098a4bf403485be9ddf030407b4ee386920ddc44187b31dc506f608381bc85bf21ec432925f03d202fc0a482df080e0e7a631c0c30c86265a5aac03b07052cbe59783dd07a6318a597cb5507a22cba774c44b244d06f604881bc9dc70d2444184670f6a354a762c16b034d3ae63bc81330711334698e8cd106161dcc6628bdd0132112c4a487bf0de6183c3188eb91ad638d671a882899a34c74225877307ee334409586352862074416285b499a3334498e877304ca35ac1fb8e790f963b145ee809b1dc6349444193811b053b8e3b9826508961efc2fc83371dc6209273ac56d0df2449a668c3f70f9633441a48d790ee6112c3be8af1070e0e140838bdd19ce35c4218831f0c360704414886112921efc37986311ad6026ca138cc5058a0aec7b54cd199a204aca0a931c99a3334498e8773089634945ee8ce71dd2331404c89490f7e1bcc73a8eb89dd30c7c5ee84310ee609946b5878b1002225423c8ee387a2323a76fc5571dbd359e2af8d669dbf37240618e9098ff22346de48e18abe185c4704b9b812a360c5cd809b18fd36769f9878a904b10c46b58d9d10493b662b6855722092096412878a9d7318c43168eb89dab026c9274ed18aae03d2766c0c31e9137f66fe91791f953b2620b82d09d8b1ec46bc442f88f210bc2188ba49d7310c45ea878b136e32e275ac4310f153ac62f985ba823b224c4178dc88233047400281189d5b17cc30185329c7f089c71f4ea98aae43d2752c50f23e10e663da828f08510dde223823b0eee0e120dcc1ab105e21941cc837682cf059c0dc4ea180b601da74cc6f7050a0a8a716c0b11c593a562238429070608e49bd4e91a4f220d2746c0f51d131fa44314e8581aa3f32740d037034d39f622f81dc9cf706c41a592709c9b03347264e79847204bc1c44db58182117c6da4e779f9e4fd48704e75a84e39ae43088289cd31d440644e67a4be021c6fb4dc18c3a1bec6e04e6580460342407c387070a203c2144e5f866e43ba211c41d081e108c1494e558aae03da728c41d081e0e12726c0cb0051392609080289c8f0d343ae40c981924942721c385070e011c1214e3f869600a2436c80908be21b271bc315050a10ec30e86fb013a32bc43188911b790e6616f839903ad38d644d8dbc9c6722343fd4e2d8c66074270ac3051c2a0c22714cfcb1f9209bc7eb4e25a4963ddc0e74293a5060a4c2144e1f88b2030c4cb4e198086045a668c45719a1385603293fa9c23073c92580412641383e6698c6b06363f346358cd31a2a4fd4705c24b0636437a700c24b1f9537f67e48fd704de37347e54cd188aa33425eacbd50f1635826fcc42925060a3c3434df783d2497c03180d29be3496423c4375888e0dac1ba4deb808a12d26f2c01f0305378e198831f18953786291856c9bb7373486f4dd18aae34d42b6809b21ea0afc7b64dcd80be4bf26e4c0c30c8607726e2c13903a1370604e8dbd8a9a4ee2657c6fb195d36e604e80f4920b0a3c4824db58c8207726d9c0c11b57053c0eb4da388d210a26d0c28f0de1367622b845519ce220c6924591808616424fec44913f9364e0aa864103b53636301852a9b1704cc2cd4d878c4251026a9c6871a5a09741df4d2d8f1e1e4c3434caf813a0a9a623c4492495309e04e944e9823117c7f741098d760422303c6c70c0d) (ReplayFast.packedGroup 6 0x262c07a84030bce1fe43fd88bd10ba150c39582a696d7030c5b552a98ee21e9a234c75f08d14a963c984d6a53b187c6de5279888a1efa381c7030ede1e1226bc631028e1efc37e870309ad49be04c8edea4c31b3434349d18ee21e12234c6f30f0905e6234817890f74f3473589d088b7116c673439f88ba21ec417839f03ae092492cc0bf0605235e14288d6a48f010c920c6a3048915d61a8876b0ae9466e42c87fc9b0f1bdc6c3481d807a0912172c10d10390b86172840305c11dd63ba87aca30310d430d811303813e0e7c193a5228d45e601d813c9b2711746c947598eb245ce36587989b0f02643bd8d86878b012c1e2483390ea20ca8b4c05b01a5245604d8914a2bb244c4158ae0a24f004400c8072a20f1dd434349158c4210f448a88fc974b0b3c16580430fc91df60108013016906fe3be910680cb06fc893929b00ca3ba43188ba50ada155c7b6514d9c6a2b02893c1bf1bc606fc0328e0f017144162318767889621a23b1c7670cc61d8a09fc00d027d43be1c38047070943ae00b800d016d43a601c92ec819b11ac06650e18ade44125b2c44916c903366ed80cd00ba079208ec11d08f1437e266892096cb04ac5b293c0837f4c7c1fa931f037e10fc8b450cb87aa41ca81dc46327ed40de22a8478a02b1a8c34f83889fdf03bc7f681d69fcf207c41944a78dee382a11ec4a7258904d609a823d07113de6112822306093dde9a4839e8eef016c9be470d8d521c323b6c3490eee1db46a94f3f8f6a4fc2789c5730c56129c2ca4f0b8186155c7488f0788ba372272fc04100860e2271dc6d527f5383e3188ee8973718ac97a4529801a034a0dfce3b1cbe112c03281bf06761dcc294929b1ed62e9431887be8a5301945cd8e5f0ee6112c06c89490f7e14a405c4ba59c1e2e9404d8cb89db3003c03940d981b250d272fce3b263d390e783805d11a938ee1fa8b9a9c1f02649c64b6597aa2d941c14bd587061ab41c34803900603e25cdcbd51bc62e6a705c43b054e4e7c3dd4da38692368a3d2c7950f49312e6bc8c4b1ad5378e3b994349ba30a144364db98a9a36e26d9c61d0dea1eea670c3850d52390a66ec0912559334e419881f03392bc6578841527ed32566d98d2498330a146254bd597ba019464a8c190896334c45987870f7e1bcc3188bd51989238606088e0992b019464a80991832112c66988b30f0e1efc67086f30c1e18c44db8e3519b92f5621c8099062a0a145ea8cc39cd60a9a60ccc1917b931061e9847882fb018c0be4c1999ce310460c8d78988301946738c411985371632481ec9b630f540ce4d158f5e35e2669c77317372e6c98f4cd188ca497a60cc099050a0c8c60c4c4b887629049cf8cae82f319240bc81ec88b7116c692486d8e3621b25eac439136e2f52620ccc506462f7414280991833361c414886111ad2f0613d919a922b20b448a4b9b80ca2d7619e848496ab117c61b482597ba0264662480f8c0a17dc2cb477b905221841524699850a218415041bf837e0c5418d8c40837f312c1938c9481b30df4a0a406581b23c2c0df8065101e20943798709057e2e6c18783c907ee1dcc3bd8bc11a6a157c30f809b01f21a647b687fb00fa13c42cd8801020e3c9a407c447282a0df4407469996ba2f0469e8d35021e157c04d8f27056b493407c41bf80ca3c2c06c87b7088e0d540df8635282a49544fe929b06fa30642da90fd0e0a0ad20dfc1bf00ca0f2478580d90d321bcc384800318321dec5aa46998d320a2c03280d9088e0b2c1bd878698330cdc19a8c6a8d33019478580d90f6e111c1aa8de3104a1c143848699282a27f494d837d056a43f234ccf0b037e378c06c88250e122d5471d806507921dea15ac297056a0b1479c90cd21e21a6401b8237108a23dc2c1876696ab2f0469a809b1ed62cbe46a8901807237123bdc0d90f621dea412c94901b106fe1fb806581b23c2c0328825120206fc06c877304ca3b62407c63525360afc2da41bf901e2cbc0df8c6a901f1dcc14587b1088e0d242338385101e0aec99141bf96ba06fc7894901920201924bdc45d132d06fe63587b1088e220c2fc81bf0129240606c877304ca3c2c1858cd117820c3c2238dd10f0d20960328f0b06811df613790e08ef720945ee441985720e0a0dfc6f30ee616d2032c065037e10641458e0f00b6017c18144199e16334406c841904ca34d463583350abe15b487a44198ee603620dfc065082a11ac23381bf08322cbc72f44199e1631ac5ae8d1516aa30620dfc4151e1603642238cd106161df46358d3d1782186c3b98265070e34d4083809b037e20a43ff8f0b19a203641858bc101360cd42af80f8856305b49cb40659e1603643d884471bc6106403290ef1c7633444bd8db125060d243b9842907320ddc1c283870ef634b411c82b126460f0494d93308ef7111c21482b3070910667858de301b2105420c90ef1b62334c3bd88b30f62111c3b98949286a0e141c386ff044208e409f9331004e006469687a512020f0a669cf0b1bc643bc6d8846919a2334c60c80c11d0936c66d88cd1165d36c66f18c6b19a634546d88e0a9bc7378c635831b19a53cae16281d09e170fd4795436b888e0dac7854f39896a2a6402282c89e6b19e433f871c9e631b5438f477b888e1dec38287869e57121406c8447090210547954e778496)))) (q (q (ReplayFast.packedGroup 6 0x24c5bb81f7186e033414182e581262f740f88203186e2ddc232932501262f741018b7703e230dc23293f71a220aa46bc8621087a3314412832f0dee0a8c1fc848509021034647816904563494152834706c20f3442f8863020e044c43a88911ae20d8c6de875f1ad61e9c3d68759277d097e172846b269a0dcc0f284290522059a0b6c16d07e227a4696868704be0f0a1a2d21326450b2621a82c885cb505408f934d28890b2630d918485470fe45ae427f845609fa141c33d001109fe21993d083af1a943bf41b98c6604a49ac414d825610649e0414b8ef24bba08ec0cd067903be23293fc812701946888c8f066a10bc61b80931a9610b422c83d70239024e2178c37191e0cd41728443037203bc9e288150de635ac049888923da4a6c80b8d7119ce024499d88e0812720546b5855f278a1bcca1a86350f621edc22181ad186e323c19a80651a222ddc1ed809305160ce42318429273e0d1404880f90ff2052c9448d248297053c1cf4093991e2ddc2af846f186e0cd45178a3319ce2d54060899701ee17a42f287f90ff620bc44681d70a22145c0a6814b0062024c3e989190fa103be0dc82e5088610bc61b8c8f066a01946888d79086e03bc444925523da405c6b88d6b19ce349499d87610dea23841a383cd1b66024448781c910ea4cd2077c0651a22323c5bb83db1af206e41728443085e30dc19a82c9045203bc673828b0672118c94b8d25068e053c1cf87f910ae0a0c13f87490492496407b40ef80ca344464783db088630dc5aa80c101de206c048929707de0aec1518e2d03a235ac31786f5149a35c2151cd11191e0f6c0838381008e0a8c12281510d461e946ba42c980ca34446478b7707b6110c61b83350ffa0a2c19c8463252e0b24692809101620d1c0a78d6b073e157c96747fd96ee30dc6478ce716aa206c1f787fc9037019468883db1a4a32541a3814f04963dda3fecce70182323c0328d111af210dc22183350ffa35ac2af80f7132e1fec320890b1aea36cc3af931c8ffb34446478b7707b638b408382a3029205446ba8a83101650a2151c19d1fce075a077c0c100ca34441ed833501de3fbc3fc87fd029205440a7886510b235d469283ef15060924140c2810e620b820dcc2e5088610bc61b8c8f066a01946888cc503724f1437982a316ee505494d9017020e02441b08d248547323c66280651a220f6c9e286f3286a1d7c31a822b0866110c19a8a31146a1fa4048809d03a235ac083836910ee21e44308821054606741428149029e339c9528d2483730b940dc846327fa01946888c8f198a2ddc3f48cc505ca024404e92ad1ad506e60328d11191e33146bc8d15045610cc1728443085e30dc19a8ce7067a0a145aa8e9901824a5c42d81b91a490b962178c37191e0cd40328d1117ba10d4172881b102a35ac2af878b013620a43ff80c301e9206e5ee806505ca11146888c8f198a08ac412833524264de46b886f30ef626da172cbdd085e30dc64780651a2235e42348cc505ca0fe42208c8f00ca34448f6901719ce349406083cd1ced0b960328d11191e2f746bc8469198a11042178c3716ee0f6c172814f24d63492234c3350456361a217cc8f066a10bc40d8ea908d24c7a40dc0651a22323c2348d4b085a10bc19a8bdd23364c7a234c42f088211a49d1938f24aa47b46b58d790dea18742af8ce707921194647833507f20fbc5bb8d2508b6092c63f8091039e07242f8810703d20b7c40d4c7f81f231fc3fd4469885e323c19a80651a222f7421a8469233720546b58f838abe4e62234c465085e110424083c917ba35e40328d1108ca0fe41f78b771a4a4bec172442f991e0cd40328d11198a08ac21784690686466c98f49d5a53637840004469885e002419e8443271e0fe4066442f80ca34446478cc504560cd44128bdd1b0e35e49d88d4b06860f5c3f48b77085e4b041f88f82885f2f7441280651a223314219842f138a22546b5885d10e618c4152846913a94ec66478335198a0194688822b17ba361c6bc8825128e2ddc3f4c22b066a0f6c3f453a395d20022754c81515d23aa29cfc1d107020b229ccc78b01360ad26d8c0c1132d206e0a4881b1b614e5ea058480a71b2cb45328786a713024494d519ba86a2cb48664cd399a6076a3f4d19b054a217c43188590fd20a0c3a4944ea3371cf43a182832336513a9c0c22b21994a9622283ef254a135c12e83c2a6f311140a3878701722cb47bd874326e315b4000416982d20bbca225363888a4a5a9adc42d06c94d6605781caa69b51647265349857e0cfa9a3d29b28b226f49909452a4af495c99c53438f1a15e42dc5341893647c299ec6d726b14cee22e8d248013110c0045339886e1eea99ac10706c94cc61e78364a6475054a2c8142a63b1e543d34ea98ada3aa26cecd9d1b9127a622789e8a62b0f2c6f85311889e10a2985c73121ed4c06354870a90cf008400d80ce8fbb007c00c80d28bd7110493542e385c62b5443385eb0fb94a869508ae0a5f705240a981e90c9235d25d2c44f0e122e9413252f586a20efa971c46725254b6627580748f071eac3c187ac82bf19ec340871c82b71d7c1b3400782be001c0ad4815889e2052909c62d24254b3e3fc80f88a8713e42a68542a59b00e405a52c188aa3492381c6310e054afe2b68f6c8bcf044c7a842a79dbe) (ReplayFast.packedGroup 6 0x194c8704e999a9617442e58d731aee2fec3ca8d13079a349a705c5d716f137ae6a58d5e9aeb4e3c2428441067935ae03e8d7516252bee32292f895d71e94a1547219c16463a098c6e700fa1e7c242879b0f3e1a8c373869d0d42175474c8deb0d9619b46b5866f0f921c8419c8e5f02622bac2b78093159e2bec75487610a9e4882754c4db0b0648fa390c33d1aea15bc3904e999ad61a8434e86e70cde1b2c03e8e991aea3aa475cc7c916093aa6365866f1ad61b9c34e86a100fa3a647528d75888218946ba93169d4b1f240494e998dee397c3e48e988263166c444813128722df403b4e9981262aba73ec62b0b292bae0498aea9c87024c52a4d6b8dce35ac37a8b130f92390a73bd3550949390e0498af49ad71b9c2b58d6a9c17484413691bc9b4747d413691ac9ad71e6c3cf86a30dce1a742ea807d1bd61b2c336865f0e4247b43e48093159e2bac57a8aaf0a9e35ac00047218e421cde02f930e8e431c846d18e0b04da481c39b920e9c17000439b918c9b4746ec39b91b6991f1e54986497392e64bb22eac6a10d3a1a8c373866f0f3e1e6c3658da31c16323c7218e5f0ba904fe00c813e9cbf189495c833d0cb6118c2fe93fd0a6639265be84e49c87382c3128441090235d62308d749c5b49ac3cc4c8f991e368a705ce0b191f1f246474e0b8baa31ec6418d711bd6322424d8c590dea1d8491245d58baa31ea6fcc43f154612022eacd71191217545984da38f361a746d14deb95464fda6f2c623248935c63118d709b47352c6484c438df2310a6c3d36b0ec535d68c887989ae316542fd865a9ad71be42ac923f06b6481a6a5c4450f0d349631481d09a2b188c92e4d119d2a339e9f981da99bb0d241f492ee998b1b9427b486d818e21b20e0c43503812d560d6836b0bee2d5264ac61f1e4d18be3179422931f07e44c7425f889e097a3bdc45d0ef5324e221938e98ff188c4e14b71886a2dc249bcf79126d0ade02982b698c3052463048ef891223ba4e2c4391389312e3ca85b8987705c4a144c3788a610a25fdc3f71d7101ee111807a8c7318f431c8c3297bb1aac25a4b8f8c7a2a224c7c459131d01a603493949707030473e4b7d802e00340594b778db61a1a43bc52710ed2d761dd85b896ab111c1bc8f2a965b180c2fa859895e30c546564aa3882a102c1c240b7803e004405b42cb84420b2a532c6350b69293672f9382949710fc9b9408b811610a2262c44909890ebe32583ae824f15dc0934a3f835e368a165c225059528ce30986111a6528be354871280071bcc00149e58c6a4a6c04389bc93a32f0c69c809b15cd24e65ec85d3163124ce2e98ce292332a641c243af8cc20ebc3258661147e081c52c43af875e07d451e4903951207ec52b434b81362df2189c34b12720c4c499434b86560c7c4f241278696049a470c6a91f7506fe0df90ce916b0e241c38447048522462238df890f73a9490348798082392243bc6a71bd521c60308863807a01da42fc09d01322e0a42cc03d1d41215e3258b6f0f8a298c1038a4a8ffb206c42c87fd10ae30f242ccc9318920c9c55c481b904a206a18cc31910b20c7c1988be0863329d453d831914e121665fd831b17cd215e188831515250f761ee83d31521206e40d8aa3064a2a32412c32b063e0cc461d4821802e379237dc6fb087644c240dc31306322a2a3fec31b06222a923e8d18127e6364a3d2c019001a05123bdc64102aa077a3b5c76b220d18b631689d08eb7027c37c877b15811d6604f86f910f51b0ea1a93b7278902562fc94130129179638d8ffa8a531a94a0b870a8a2f08ac67a445b8c5e2e3a217c62f039d0a063988fd882fb219c1408686819f033c0be4129815a04a40e4441980b63b64068439f851638521b4c00f0a510d8e0d181e885cb449c77f42df807a01ca067c01f0032033a140c6c30046033a13fd03f20ae09bc819425f8e0a1dbc3c341cd965a29943c2414d81863f82066cf6b04560332077c75b06a503369d290cc8127024c51a8a31019a03bc2288635286a4f14a2c941525361d7c35286f3020e02440a688150dfe029c6b5825f16ee0c2c0e6811f1a2235c4014861704fe352c2168dbd08ea22d40b6887524ee349213fc0ef019a024c0a6825f27662dda12fc20f03ee352c9d18c36829b033404980ef282a5164a1a8451035a1ec45188a35198a0cbc0a68b77023e09fc6a581fd186e097c6a58cc5061634442199415286a4a6c0488107278a1bcc3af8ce7279a217c43a847506d208ac647427f998a03340778093065e05345bb830b1a224a6c0489415020e4f143798451202e34941b08c8e829b4a6c0489415020e4f1437994350ebe114410781f71a9630dc9c783c901b2323c13f8d1081df03340498bdd03e2080c1048c3716ee251c6a540cda63e35e417280cd23da339c19182df01de30dc06091ed19ce323c22190171a4a0d8c92a8d6b0dea18741fc93fd257210540a68d1104964ce41e68909121e219442c828085bf35e404982e5019a47b4673832308862ddc0fb8c37271e323c1e4846519ce110c1f783f51a4a116c688824b086e0d1c72181cf039217c4317810705be35c44388902819b0b946bc8cc5065e1bdc06688891ae218641b1839f050a4ffc673436387f20d8a1cfcd79189633747054363911235c43af876115e23442066c2e50886)) (q (ReplayFast.packedGroup 6 0x1a243cf879b0d9615a48fa916d244a0d6c1f0806b1f5642cc3ca8ef7123a31921f0d21900fa0d041a1818905aa0a5c118883f108a1c9497f8a9b07c23a641c68ef68ad314bc0bb80bb02621a74351879f0f36134428b91ff22ee48dc1ad85690f921f2c1a0834318d6313c1458c768a5f14bc365879b0f3e1a2437386a30d3a1a8409880bb02ee25cc44088410baa3eac3ca8ef700d63194498813102ee1e6c3cf86890dce1a8c34e86a1017625cc44088410baa3eac3ca8c650a5e1b2c77b806b0cda23043c287390b661c7490745b38726450c2d991bc8bab2b943a288f910a6475c8a487b906b61752572cae509a247fc8bb85b3246d2b968fa91d322da4894239835b04620cbc549497382ee02ec09886a10d3a1a8c3cf879b0a2e14bc4b991f523a645b4912847306b60f940cd911492e713448ff91df08e631ba297c51702ee02ec350869d0d461e7c3cd874511f2214c8a491d70f720d6c29745d5a29208cc1188f85052e1752429c4d12296214c8f04931a3ea42cc48ec3932359230646090ab218a16cc84548c18e8a23e4851908110a71ee42b4478591f245448f5909f233a00dc0c988c08e4331dc64645d59c9201f49e2943118ad16ce01b891c8ad300dc2c1835b1b0e2472297cc5912923242252c7cb18dd05de297817702621a8434e86a30f3e1e6c36587cb094a15a48b68da30776017c9fd90b30f2a351c7d585ad243115a63dc872b0e8a45c48eb922904da4b6c8d744a582ee14bc05d86a30f36134425287b90e561d1428b917b23c248ec13692db2369145e37386cb27dd129605d84d10d3a1a8c3cf879b0a2e48dc25287208a2f02ec26881770f961f24297851702621a8434e86a30dce1e7c3cd85830ad245dc13b826d06b6477c8d992ed00fa0d0c01d8e790b3633ca2b4c1310d421e6c7d585b3263e17546a0452f8f361e7c373869d0d4205dc05d8d6b09a2136c365822d27de47fa116c7b9241215a490041778a2e08b40bb852f017604c435086a30dce1e6c03e834106860a2c3c28d491ae231dc69f8cf7079a345c3ca85c71a891e162e885cb1a7e35145fd879519ee0f3468b452f817604c4350869d0f3e214c69b87850a5e2b9401c856311b647c426891fa8f0b04c405d86a10d3a1b9c336879f0f361b2c3c289311a7e35c42b74931926213442c19200926347d4395871d23ed214e05d81310d421b9c3cf879b0a0215ac2ac8aeb23e234fc268859b23f600ec46d4177845a145c05d81310d421a743cf817710a623e20bbc22d0a2e04c40bb8853866a2b920bbc22d0a2e02ec09886a10d3a1a8c3cf879b02ee32ac4988cf7079a345c3ca8d450b8e172c69f8d711a9105de35186a1017604c428b822d02ee33dc11583cd2292345c26887951f56452a0bbc79f0f361a8c5518e51071208b428b80bb02621a8434e86e7007605dc03c8bfb033e34fc42985d11a6e25cc6a448538df2126c8e9417780b6018402e805f060605dc66a8d17049646642689196845b145c1168853198d23e68e08bbd09a215a48e1485391f20ccc28b80bb0d421a74351879f059a323c63391c110a613448e14c678f3e145c6334c8f8666319c5ded1c90e864712575c559268123e60988343177a0d0414586e70afa145c05d86a10d461e7c3cd87cf11f2319c63b92b700fa2bac6f581a698ef1b9c03e869d0d461e7c3cd8389088e50c4097819f05a201dc4b9890098cf0f5c1e88d131cbe349a5dec79b0d42145c3e788f91ae235ca47cc09316051e16373917e8ac300dc11b422d866602ec09886a10d3a1a8c14b85610f0a0d0c05d86a10d3a1b9c344879f0f3608b48e991c909a209b48ef919d094b323c7d5422d845a08ac37c829f177a1d0c8f391cf094a23e43b14bbd977a47047c2826d00724bb48cb4bbd89a2129444f88f70ec647844298f8e8f0b0ccc1a1915122921d0c2688001229615a603092e48ac31e6c3cf86a102620ccc2b084750ad243c42c190fc8ac315842b4c297068515868e585832381145e05d81310d421a7435186e70f3e1e6c9e289490c5a097c38187850c4e145c19985610ad21f3c5de83d71e552ef6681849b0df20d0c8e945698ad21f3c684456987ae08ac8b086f90f9e35822b0c5610f9e32f22b0c5610f9e32e22b0c56107ae1f3c64e4561893615642b491f08a2f145c65385d11951145e194851719e634f46998bbf0456194c3ad45178a2e1be46788d35045615849de45178a2e126c2e88d348a2f45b42e88516817704c434e86a30dce1e6c76c8c771a5e319c9e289490c5a097c3c38703177a33bc6958ca51a52044c115809f0df240e405d8f7a98ef3b6434e86e70f3632c463c87850c4e1f3c63b4cb18f361e7c37386a30d3a1a8476c8f270f9e0f5c6af862d04be1e143138d5519623cae11591650b064562793cd5f129233fa76cc1310dce3aa63e58d309cbf0d241bb4e0b8c4a46424b9c79f0f361a8c55186e70cde1b2c312919112e605dc3cc4d6ba3f21ee48fa45d58c461652098c5d50f361a740988d4b160d25ce1dd89728bab1754365866f0dce1a743508d6b1c1537ae035819f1cbe3aa48fc90530b0e37aa754c4d1240241542c18dea9cbf4564268915a9ad7197c6b58e5f0ad53a668d684d12365382e373807c9bd70d7c68545d58f3e1b9c351869d02621e6c2ea8deb0ac6024c6a58e0b1d32) (q (ReplayFast.packedGroup 6 0x215c2c68e3116b620ec4224857800e229c95788131c0e170c422cedd04ea09f474e8ebf0e1a4b6c79b87291e7920ee30285f70b2a12dc2ff884510ae20ec0a485ad0b76218c460874b1d4e160c6b748c1800e1ae42c688ab25be16b430285f70b2a1c342e1873d1dea25e47014863800e1ae430284b70bfe05242dd87b3083610841de87990da2218c13a82731db6230475148639d063a1c2c187c49077215c42286050bee165401e84130842218c41d898d00ba2644741827d1cfe01cc71c819f070e492c6f3823f06ba0ae45d981b71b11264602e803d0c12104c2fb842104ea09cc7638ea30e1a3b5c0398e41033e0e1c6f9924b047e0ae42998d8f0a1e06dc5e4498d9c2609d470d483b8f6a24a4709827310761ca494a8e2e925300f45ad48638b06161c70e8e871bea09d40cf8a691d8d211630285f70b2a211442bc04d0f45211630284b70bfe0eec2dd8525000e214442b88590b06211242ccec71dea09f45bb48578d721ca43a088570b063be496d8ea690af33643e281911c8121461dd85251c3609f441d8e170e524b6c71748458b5a35ba41dce170e1a38aa3e2c19319b11f0e1c685a10ca9198663c8c730ec231422e1c03d06f206942d8d127028514b639288e703410ebe1788f3085b739fc386873d1d2d02ee0238928809b00f427a924110b201f403b804d00ba06242ff84b70d464f4c00384250836181405d87c3061a0fdc2b5856f0b860ebc32582db21aa3b0a295c6e50d0d0f1e3da87b10e150ebe30485f70e1a01ac299439d8c1217dc29682d30a550e5e2fb86051349035e33083af140e295202ac7c510ae2954571820514d5001e63b803d000e49041e2805510763c1202ac007078a00f4920841b10c6016c2ff805d03da017c06b84d11de2015470e40d798ee001c1e2803d24820914354823f0836218c02d85ff00ba07b430485f7057214cc1cb84d31e4a373c7138d9f0a1e035c727439790763bc218ccbbd0735096629b8dd8800f1334003807c80ab106c21283031d0e370c7538e4505ae09cc02a40078836218c02d85ff00ba07b402f801d18ee1ed421287b3084208840038dc71d16388412c8f050d460e5c34383031d561b2c16b83c71e220e7455b80c317f10966431805d18ee388402f8e8b00b6371c2ff841b084209640f683c904ea0e4c1de8a9101862f92003c4d9000d096663b84cd0bee181441d884514a6121c54e400790c6016c02e805f009a31dc18c83971b9e3a4c71385b105aa001c1fb8ed2800f1b1c0c4839304b221449d68e4f03aa001a2d8ce271d26373c20d85ff03da1ed42108605131a1c7c1a086d107e60f1c79785c31da616c41ca899115ad26366e7853d1e510e5e431805f00b61334212841308361a8c9e9830d262e0d0218cc8630836016c2ff805d00be31dc21286050606323418c86cb0d92170c1fb82db1d7614f46dd42db883610841e382db1c5e14f46d642db85b636dc6df898d1bb90b6e6308e831d3e3a6c2d8839705b6333a630c53d1db63d044c6c2710b62318218cc41b084a0c0c2ff81ed1b9e3acc7498e2705ae26341f98e4f03aa0c624c6ce271d26106c210898d1da5323620d842510c6016c02f8303003a1ed43d982210d0e1a8c11d8eb3250e1ff2431c4cd10c525a64b48a5298ef13344384c6b884a104c11f82450d520b3a633c1b71c9d2ef630485f7040204c42984b778e1a3a9a06bc0db01ad24c611086a3126103267968ef11e5e37fc3a880c895ef1ed43d9849316ed02163da87b127aa2bac57b87351e3a02147994af78f6a1ec475b80851d5d2bae3a687331d7529a60238a6895cb1d3475f4973a53e350a498c7b50f66124c930491d80860ae499048ff85ee1c8a47cc7290015230639488818e1a3b5a429c50f26a51c363da87b105761c32084c0510211211626c8eca90871cd478e483b89b2137c77245df8332177a3c2ce8f00b23c023a1c7b50f66088424886af0d0d1c8639a8f0c8d3b1a3c3468efc8cdb294c2b38a988ccf0a6c9a5460780be218a2eac6ab1a2916ce37c86f715ed072622181c881930d74064456984121e2a297c0c71ba1086e0f483fe817702ec10d45178896189c91343e18c8e11940f440078b5a001a1adc69b1ced09461368606846333642d686670bbe1d9447a88ca845b017401d88fe84371b2c37441778b0e31520abc4fb0a6104c615c811480d70ae470c40338d8e4db2002c00500d614bc05d81310d421a743cf879b0e860d0c12f8033045a13446b5403382ee3242002c51700d614bc0bb80bb02621a8435186e70cde1a243cd872b043600143dc80330686097c636847521a100ce3cd86890cde1b9c35186a1026205dc297806b0a2e02ec395821b000a0d6c1a1806b0f361e7c34486e70d461a8409880bb02ee14bc28b866f0e56086c00287b904be31b462b87cf1ca21c82002d1711dfa486c77d922925b601f41a08343235e062416a82f705ea0a5c02c8a9b200e21344288841275a08c4119934b00660d547cf800520c24f640cf886b223242d41c681d502ad086e39584d107c245ec91d92db00fa0d041a191b503120b5417b8297201a2394028883f10861c9441d8251072642f402e819f09ca44848348fa50ca611d406d81b704350f862c187b90686097c6438c6d153e35c43e7809280d714bc0bb80bb02621a8434e86a30dce) (ReplayFast.packedGroup 6 0x36c72546618f6a1a74757852b1e321ca478e83af1d1e09d4330469d84fa19862438ece878f01341ce86a3078e1a8c0ac80e7009a0e7425b80070f6a1ecc1108f190d3a3c7435f86870d961b3c79087850e4e366c92386610a7a372a393c693093a22649a893de8d7f05640268f1901ce1a8c1ce86bf0b22366c2878a1e8d7f05640268f190d3a3c743978eae8d3b1ed44b341598f6a05644b38159009a0e7423e869d1e4a1afc3a38eb28d7f23fc35f469d809a0e7423e84b70e7e0d8c34e47138f6a109420d871d0e461b5418146bf8a72373a330c05b007a17dc9c1926d05bd056629b804d01ce0e7423e8f330cc23ca40ac87471d750566351847d1e66141c34980070b223694018849d113222749a887ef0d4616446d286090bfe17dc3028fdd052e05646ea80df010202920acc03d2482001c2098421098e016c74d82df0d8e01649ef81591e8238bc3cf8ef28cc314dc026839d08fa1cfc799423186aa39a2073c04d073a1ed43d882311de21a8c07382311de2013477687b50e5a259c77c452b8f6a1ec435482bb0e250d8e01e805b09ee01da118c04d1dda03242ff841b0a6e14e477c8dc305fe3a1c13a82731d8e3a9c01e88d106c635ea073c70b1de9032602680c9073a1ed43d880e726023bd2073c04d01923bb4073873f1de1039e351804d01923bb43da87b304421cb477c86c91e6a1a1a064c04d073a001c3da87b3044208c407386a30192141c2958c708193039c35182310192041c026839d000e0884330880f0f661ec43bf879b0f420d547908ecf0b0a0f7a330c1070f6a1ecc2fb87b10c0a167478f86bf0b1214ac37a8c8681cf08c40648107009a0e742fb87b10c0a039c356859d0e4e1cfc78f85890cc11c9e78a8f2d0a0e162463e40e7846201341ce80e71e2a141c64140e784621cfc1188693009a001c39385911b36039c24e4727846201342e1c7411d5d08c6026839d0f6a1ec411882dba6023c62118c0c9020e013425b80070f6a1ecc110880f05b61ab42c28c7313ba08c216dc0c9020e203c02684b7000e0b6c36f84f70b0a31ca16dc0c9020e203c026839d096e001c2e187270b1231cc27b847d05b5170e08384130bee024428481d118fa2e5c2c48113021e3cb46298b2b07ee170a073d2af11d20682064c5f70c0a03241c0859501cd1c9e79b82d31b4d14ae4ed852a8d7f1ec43dc8c7881cf039c064804d073a11f478c83811e3e1ec42c18661990e1bd463e449d8062214a23ec7b50f624c02073c0c9070201341ce87b50f6211f428380e70d461c2c16dc6a30f6a1ecc1108f3712c61a1c364821b8a6e3cca073c5090a0e001c16d866118e6127400385ff083608b410d80e705a6394a073cd8f1b3e039c6c04661809a12dc27b40e780ae039c29b86611b120bfc6d2469d8a72374a330c5391af90b6e1c0804d096e001c3d880bb06f21aa416d8f368b873b744ed87b50f66106c21082210d461a1c36786cb077e3a747a1839518bd11f6026839d13b6001c63884b70f6a1ecc11084f70d4614aa064c04d073a37ec23e880f019231f42c184871c0d11f628385091c060b4c6bf40c9809a12dc00384130f621084110880f01921ab43518bd51c0e0b6e27b8660819312dc3da87b30bfe181406485b91c1216ac4ef8c750463331434340c99bf61ed429b92951c09013600380c904621ae4026838105b61a3c99b85a511ce1c949a8858d1bbe11f470483bb1bce016412b825500660e3416a85a10e4e1cc4702447d896e17fc30287810b5616e464542db809a1ab43d987b10702203c3bf837b0826001c0648df51d8e06641aa82310d7217dc722924b05b63bd49ea88eb25fe0d7623a83e485b73914763841308360b4c3868d9112363a9a026c2310d720324003869d009a3bf437188e726a2163470e82db0b0e11f46fa42db9dfa18142fb85950826108401e847d1bea2d6c16d8ec6809b18142fb859504621ae40648007009a00f42e1835d119e239c2d293510b1a2d6c6ef435d8d720d72026c04d0f590d762d28e068463032402684b70bfe17dc3028ef1046216547968583108a0d7423e85bb1c4e16b4642435d9da63cb420984211bfe0b6e1c3835d18a908c602687b30f621ab41c0880f0efe0dec11840c9809a03241c0848704621afc16d8df304ea09f46f38def0e1a4b6c70187291c091afe02680c90702121c1188ec710b209d413e8e871d4e4b6c3948ef885b7001c02680c90702121c11886b9101e225c2c2889926a2163416d86bf10a23a0c139873d11023a8a35fc4b70bfe18142dc8ee10b5635ba16dc007009a00f406483810d5a121c3f2835504621ae444b889926a216342c282430c1217dc13e819907be238c32582db1d861c3415c85330ad90b6e13e827510a20b6a118c80f1de237fc2c2823087bf06642d592a3183908c67278ed3082617fc20d85f70902196c32984751a79032601e804d000e1ecc20985f7084218142ca883b1de23cb434b8583108a3b4c1188e2708fa0e1c6ff80c9048a204c0cc8fe306ba19ac44f8fe90b421e6497f838d159a393c10a83de88fb01740cf82de84633b4c2c18697096e104c2ff841b0c0a05242d687c5032616ec36386bf04623a4c79483d725b611f469d48458d2e001c2e18dff1026227c96f89291c4e16b44bc483b8c0a17dc2ca803d000e1ae434e883b1dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41f206bc0d7204a160c81640d78b0e161488c40bb8a723f6a042c27900f209ec8e24079a40a09dc8f2406d806e128a026c62724f1001e3d987b5000e013424886af0e8601b408280bb1d9e01e42be8a99177a3abc12c8f15010a4d9442140858b823a3c13e8f01281e1cd479086d11e3901e6082806d01763b3c02687430d660f141aa80070bfe106c210860500f23c5449886cb0d9e3c0479085b9077e1f141ef8e230caa37ea03cc10500da02ec767804d0e86001c03c83811bf606640428f1d0da61b543688f010f0a3074790408580da041405d8ecf00f20e046fd8199009a1d0c35983c506aa1abc003871701ae3abc13e808515e623aa06bc06d020a013410087291e3101e6082806d01763b3c02687430d660f141aa80071e3e1a3403c8f1d02624cb4394827d01ae3c62098c06d020a001c0268743078a0d5478f868d082602ec21083871d9e1acc47488e711ea4d443b287511e421b5c36c8f011d1e1e143e2827504ae00cc3e18e22817701b4082804d078a0d543a186af000e17dc302837b01763c7c2cc8dfb1532161c5de8eaf02623c54346884300f31b4c36a86d11e021e1403c8f20826301341e2837b0d5e02ec2fb86050b32294c3728742820b01341e285f70c0a13c44b4807c81cf13c452940d784023aba036c06d009a039c3a186d10dae035c082820115d5041610d8f0881cf039c082806d0dbe0b6c02640e781ce04160368547009a1abc24887b50f662a645de810526ca2baa082c547009a2a645de806d15d6013435787430da2151c54c8bbd00da1b7c082815902620e0405d87a8820b013435785c10e861b442a38a99177a01b41e28355000e04cc0824159809a1abc2e0854715322ef403680070b0e2b94099c4870e9a3aac7518e7f02b23b0a098c74d1bdd0416572868d0e9a3aac73f8ec300b201e63a893df26fe1d92036c0d7009a1d0c1e286af022a17fc20d85f70c0a0b7c03c84f31e4a3c1416982011b3e01b424380bb16aa3cb42cc8dff0b0e04143688f2f0b7216ac6338bd2820b3acc39d8f2880db013403c84f301ae3c941008eb305be3c143a186af0922001c3da87b31da60b3c749936500d901e616f8547009a1d0c1e2804b14a60c64118810506c604cc03c805b0e2604c21b1c41308421de41c342cf84e2503c29b8f2f0da23ca2118c04d14a60e6c357860501d7121c07541059e0a3aac364873b1e19035e02681150de6109420980d7059e08c408287128463013408a86f3084a104c06b82cf046204c4082c04d078a012c24884210c0a0884082423185be08c478642df809a139c438423181ae1bcc0268115084a104c167804d0462139c1e2804b0922108430282210a76371c082c05b010e4df403992f702ce21e4082423190e208c212cc04d078a13cc529807d02660e5a098c53904b1035e2a3804d063213cc2a385ff0bee196402683c50262151c5de8a99098a1d0c0258007082617fc20d842101ce052c98387930f220b7ca2682e500b607b406b8e411c1a393c46c8e3885b74c1c1e2415984ea503a075c0bb277d039e02686af009617dc3028a5c80db14dc794404d809a039c49880eb1d5601b42a3839d0e8e11f478440eb81ce0134498806d0a8e0e743da852b1e121cb40ac40e780da01340738f0506c61cfc78440e781ce03ac16d83630f6a25dc799436380da151c1ce847c85b71ccc03640eb81ce124c0368547073a1ed421287b3083608847928ef105a61aa42958d9f15ee1a1c75985091d261b4c0758f29060a0b6455e40e7892601b42a3839d0f6a1ecc2fb86050442039c16d8ef11e52141c36986870d5a3cb42ca85830a8e17fc2fb8e4f0cb219446b042db8e7e01b2073c72d00db013403680e705b6032478242db8d4624c427a93d304623c32073c06d0e7a039a118c03d0e2e001c21285ff0836181c75080771d16371c186805d05ba2aec0f680c317f9039e02680c91dca3c243868eab01ce3c1439088e1052e0b4c6ca803101ce3c14347870d1d56001c23e85010822227495787ef11d251bc6e382ff1d1609cc6a140e78e1a1aa4073415992ce3c32073ceab09ea4f4c39c8f0c819313ac438406d8f6a1ec41ce82db009a3c044988f150d3a01b4767804d1e0224c478a80c91dda1a3c00387b50da605643a0871f1d5e0ae41788d9b1d1e25cc24e406d809a3c044988f1501ce3a3c03687291e3a2d2c2e140e7809a3c040738f1f1dda08c44988f150e521672118c9311e2a1aec10f868f0912124c00387b50c121ecc21385ff0bee088499e80bb0d0e3c846fd86d30ea249443758f1c81cf013478089311e2a124c3da87b304421ab434386d30d3903260268f0112623c541ce80e70191056613e82751d5e4b6c74740e78f6a1ec451740c98e7a3c62026c04d073a03240738159078e3c543308f1f04623c641b183af1b36010c12185c3123a372c29e859da51e3c721d7c04d073a03240738159078e3c543308f1f04620d8c78c87b50b3a42341bc8ecf04ea09f47478eaf0e520ebc78e459d8a1e3c7c2fb87b10c0a37ec2ce8589196a1bdc6b14231800e0b4c354852b1d5e09f41398ecf1d1e00f429280bb18d63c841188dfa8d3b1ca478e436382b2013478c83c71e2a0d8c6cd82b90b850d8e0ac804d1e320a5c07383c71e2a1a3c25b80070062143c24e889d0fde0d8c6e58081014a) (ReplayFast.packedGroup 6 0x113c187945d062521e631391911455051631391911456189c8c889c3028a0fe433d86850f32009400d818710de006c31391910cf64b0c43c81048147028c58d486f8c4e270c4e44843939221bc44086270f620894113865b0cbe500c3008429089e210a0a2c67b0026006c0128685030e1e640d392a90289210e00d802101a21a0433d822300260894110807709ea1c741a1934f061a24bc3fe88429103500c43c486f8792004c00d80250816484c0a292f3034e061c935886f10f321e443ec1f303fa249243cc99503e224f2437c9ff0816484c229886f1b922562437c8311002288c8c089ac90c705c4541485989f224d242bc627002600943b89433027a1baa429c627138521462b3865e908b06b43d884512505210e4e9886710de26ca41dc29d21b20a6487c429d853e0a74866481388160ef2408c01b00e5203e4e7809913111f5e4af809912d91bc62fa86f08f73152c97845b3813a026c5d343038b662aa437a8ab084a70c2412983028f531ebc30c88548f0b11ac73745518c7e15443b6c4b90a891dae07f924a802b11ac00a4765888618a48368765249516f62bd81730b791d961f0872113e91d6604c8cc328911d462cc88a50b2900563238e6f002a07a21d6c3ad1b990b0e15982c3085112962528c908e87024c4a7472780e201bc0144721810e010400a47138cea0fac1a486770cd614d2386c6270c8e1144925906d28b239bc0f4808700291c2e22789e904be4ac437f839e80db1a6c2c2806c837719140dd46eb978a45f2022c04510ee12d435585b4802b00547be46d9802a224236bc0151c7d1b5600a876a82db00540b64167802a059a26bc01509ad1a1e00a876c8cf300547264293802a0a4a211c0150845194600a8ee28c13005449b4253802a094a302c015133514d600a8d52892700546964413802a4b1a1f6c01522bd0f9e00a937a873f00543434029802a00a21cec0ff033e00ec3eb43978a3a421a1bdc37b0dee1bd464c437b9a0a1be464f43638d9e3bda18cc71b19c90a9638d8cda84af10f404f93e6846308ac15241eb84ae08c205accbf0ba62cfa011c3e90fb5005620980150739007629b912a802b257400a80b506c61b641bd40158daa0e5c00a8339073d00564fd8015016a0d8c30280b506c619444e68323016a0d8c2b2839708be03040ee88350ffe03d41bd89b1102a0c6200ac01507ce02d43048362802b0e5c79a80150dd60074011846503d60e5c2328f35002a1bac220801d24964aac0cf853481ef0cd407b43e79e6a0e5c011801d01a202d41b18553092649542b68fd5225214f488e407b88c21b5a013c3e7260900561cb8f350cf20054231833905160fb470a4015804e007400a802300f51bae231833925251a76876913305ba3f6a1cfc39708824a5c79a867908c60e7a1cbc0b506c61a741cb86d9a79e260c2e98a268daf0f9c46e468396c61a0c13b827904d6468a341c68304da2f0236ac9470d391b4e27a8076872f0fe405a8397088a1afe9cb84848d7b500c1fc940c8d3b02d41cb469588e64422341d19504de471a1f6c3ed0fa919fe6f8898e8ce3082c5e646678a12141c7b84661818617da32cc4390eb1194631e89cc8c1b1be45e6460992ba07fc4e6441b8672106a302c605124e07fc4c3460583ea18121a2c45106891816105892c810b113c9584079810a01e22fbc6150416237a2e1c45f1b61170600388108b3f1de46c5432584560c948a3459d813e3d422c3c54b2771125621f84948a5711440e84497887e125a1c3c44b070d148623293f6892f0d241f38386892b1194434449187ea21f2209c0b506c7024c4a940b58cbe02d427a83628743030c7ec436386c602d216fc7451ed50a0632285b8816b0e845098281082602d449f87cb12a902d61408493092213dc2b384130a8e02d4314865b0bfe0b7a05ac67f0ce21c2c00a8023016a283c3e58a191356082404d8f710e7a3dba209c491092613dc31387b10a8e0a0432d82df8c6e191c507895d05be273419b8e1e85bf25745078495092e1af40fe860d0c8e2732140c5210ce21a0c140864708ca196c24086270c4610fc26242818502007400a80230826189c314895d016a034416f89c7143226ac04d80c303e23d2216fc5870502104c314865f05be257400a8023016a26c42958a1e8b0f104c314895d136207c44e644c58efe1eb2209c95d0cb6148432286790d0613142228412898b196c29082810c8a28ec26286790d061eb43d5875f1c5a110c50f89cd136207c448a44c58cf21a0c2c38441082738b43d542818cbe0e8431284c50ace196c14086470825161e37a86f713d50a061d089f513760ffc140452b81361bd47b8428181863f5c79a82808a430fe400e801500e513162b38942893b19142dd447d88ca2c7a16fc67f0ce2148416f442787e6292a20dc46326b9104e00e8e6487bf11cc23a90f2878f0f1c23a847723810f1e880847321e10efe3239436875f1a5433343a78be2492a1d0c015003a133403b439d8f9e283a1adc03706b50e5e51a837b8f9228ea1b1c6710cf21ba218cc09b143d0b7e313870a85b711ac0f441958136462a08cc1b7032a0462167c3a707410966335948084af04440868b98846331545c8810f1649086e02f859e82b314244b741338d261272098c64f1fa9041608290750b5e448a082c5ad0b56)) (q (ReplayFast.packedGroup 6 0x28400543e381ba44bc35c803f0b1a2d6c83e43af84f62ab21bac03f09ce49ca180d3cb21d90ade06e912f09b21384891912b014214d41f1800a843f0374897821f09b2138489180c92255087e10f91230192139c15b421f84d643fc6cb800b01ba44bc10f82d78e7e44aa15bc26b21fe365c01f86af048a1644529839b0c5614c43bc8b2c843f037489786b90d5e09ac87f85911eea00fc81784f11d42181c03b8fdb21da017410f82b720f9022e06981e1011509ae06e874b225d037606e8fdb13b2448c35084f304d50a6e29e912284d74f4c29e913284ab448c29c912a84671cbc00542298a6e039617f913281bb016c590402f8452448c017911b13b244bc1198229224600bc88d89d901b900be01780e5225500be0178fdb0452448c39d91331e7613b443340e5805e3f6c1149123107a037629a912f0e6a44ca017c2292246018401780e5225614d489992e50e6a44ba017c0370452448c030802f22561d34a10912e805f00bc7ba805105ae02fc24c822922460184135830f049213ac29a837522660c1c3608abb109a21041d788e500160a5c2918abd0172126c55f845b230500be028869b0452448c13582990fea0374040883f005e1c9428486c1225614d489942338e9a44aa114c2290466134488d4233845208cc26a912a84670c04363805904d602844a6800b1eea08cc282883e84530c04363805904d60c3c114874f225613d4286911b0142253400582cd1eea0a6c1198aa7107e1c9419182548a1b0c043a7912b09ea12dc13588630f86132c88645058e4a1b0412a93b522650c06897886f0e6a09ac72b8e5b0e9e44ac1808907107e211c3a0872526a24bac00589f70066028431f911b12de1fc428685050f7215c4739486f89b244ba180d12f09b23dd4348826b267e1c9418089f71fb5219e3a6912e8f870e7404b902e873b1b1c02c839d109a229ca2387c30065218e135853b8b7e041463a43e38e5244ca1d6c4cd22360f8c891837921da4b6c89983ad221a09ec86e8d9711f10eb696d91330d7214ec01d902f112e22649a8858d0a7a41f47ed82ef075914eea268b5b0312069483e8cd90b0a40ba1bcc6b904de09d486e910d007a365c2438b5b001644d483e85830b1a3364453818f255e40bc09983791eea0ae457f43e389d644ac1f190ed04de43746cb873f00150f8e96d86db22660f8c29d8fda83431ae40d085a511ce40bc9a888458e1a163483e41bd8bfa17ec99481bd04791dd600287749077187427c85ee903b1bd40ed480f88a229921f6c16307d901e603c800088770fac21d47438aaa21e2161c0070585095e30f82568a5f0c5c29744dd800e1372189c63d06251c7e1f888628e1b00ec47945bd8c9216f2343c8450e19009e23080268ac31a6c2b04569886215a216cc41705b1085e00382168ca31a8c40e459f8e02241229ac4eb169d05b60038e628037006c0b6451d88ce14d221dc4670d0d0dae003836a884b10ec657442387d61942189c1ff1821052e1fb814a85b31094211426597f604542cf40d18f624c4204ac0030a3900be01789992695008622c93151b25000e001895880271dcc13240038026000c437401390761d0a001c003108a118c4fc80131076034400188450e86118c43386810cf61c7c94d80910446272416580c1106a3f2c7ec87ff05b203d42a38130802720ec068874303fe2722001c0d1088a20ec3d8831308c64a0c001887d134d000e18987b10006004c01080b3088a118c9418d83012a203a001c4630672000a189c83b0e8603444e480d113f221f443382cb018220c440089ad28920c4c7a4809b143620544f7487d841607fc4c24879862a03142fb486f8f9e282a42cc4350f15215e2af88439daa3ad241dc517004920464e481f1135903460d787b101a11f5e16580c11d211df6063871b0a96404214ec83b1ee20a6e14e8f6905363daa295c6350a551b4e01287c914610b2e31e81ff170508960fa91808007089411384410596000c21440d188ca111494140258026204406883f9004a147650587cb146d034628e89e312b2034432f80250ce6004c00d86850c461dfc36987ac81a3270c06889ac8c5f07c47ec40d18036008406882230442272406181f11f923f2c1368fce8a3b18a432d85fb2322197c012867b0ce6006c342851d02ba13d4317877f0f5a1e8c1f887988a3b004c00d8076877311640fe8dc882bf188c2b9899f24b905160618ed0804b189c0a28451278a00944e1865f039e148c4e484510c4e006c01080d1137a2ba495c8a0b12b2088c0af830703fa27e418f8a08804b0514a1980252645076e0d5864310b105164ff8013004a051409e851d03b60ee43be8975021a07bc189894b1ea2026404d89ed102a28523bec8430626044c0e987b10036008448f81f12302208c41780d10efa030c22787d71e89210e2e488788efb089411380c31b9236a461b41db8c4e1dc42cc81db01d90ee60a2895f0c4e215c4ce85c9232226820edc3b903b514760a286272322196c42b864712ca26fc2e489c0877318b43b8851d0b350c4e0098021016620543be41db8d0219cc909862d089e1c3a0a2c1452812282c437887d10de11644ff842d0c4e270c421814507e221e400d91910cf6196c96186370c021ec411282270042440c2d685ab20e6076c886882f0772224c214847901a2) (q (ReplayFast.packedGroup 6 0x18a49d440258ee23c4a010c42d0041000e0128003146d009604a8025087e1b4a012c9590d0219ec33982230d0a089c11087c90126025c240846108ca118c50289c913f205f406080250706278c1258ff31f960f54408812b12fd025e1fa8024810711ac068406da61a2d72035c44509ad013e1db83b3085100be07d804f0fa5007600e912f01ba446c26f802e80a302dc9914033874e07a2017c033003a44bc06e911b005e44cc035912b0a6a0142035c01d0e9244ba017c01d225e037488d8033005e1ccc89584eb00a306848914033805e007489780dd0066437413c83ad21fd00ce019800b00d643b402f8051226600748978e591cba365c354803d11c243fc12285c110960acc13e86db221a448c1b582cf0a7a373417e8fda80d70074897826f04e643746cb90fe80a30074897805121fe01ac876826f1b2e4372035c05125b643fa028c01d225e396472e827304f209f487690dd221a00f442582668067007489780dd223600cc87f827304f209f487690dd221a01447ba86c50e5e03947ed4051890e44d402f802f003a44bc72c8e5d01d2099c8998051224613ac16b4051803a44bc35a80dd223623540c481a30b06336483e4033805e037400e83ad225d00be017801d225e00cc89186b901ba446c29d822d0b4a40ba017c02f21da0074897805121ba09ec886821b205e00cc89186b901ba446c44b889926a21634265907c80a300bc30390ec80670c04017c02f21ba0074897803304e643fc06e911b10e20de489140338066002c00e912f005e43746cb874b21fd00ce01790dd007a007489780dd22361d0439f90ff2256032403e8ea122462a5403b8fdb00664abc0998f75057243ac5be8b43047d00ce42680c5153500be00e912f04de00bc4748032805f00bc891806101ba446c01b801d225e09bc9578841082222dc280829700d6239c392806d00160964028912b228213947ba4051849214d41c58fdb00a20562036c01d225e09bc06e911b006e210445b92af0df21042035c01d225e00ce06e911b0d1e350a017c02f21fe037488d8037003a44bc1378e571cb601ac8958a9500da00cc041884d15360b5419e80df05d1020e31f80370d1e4abc42084110fe222dc27c86170ae2063440185ee80db00dc13788a7115e210425088b726362a6a035c01d225e09bc2ab8a94803b01ac817801d034a01f4035902f007600740d288d11fb613d42768254803b01ac817801d21ba033c05d90ed01ba446c886826d00da13b48918251073a41f2036c01d21ba02ec876910d04da01ac81780cf045a213c83e406b817643b400e90dd019e037488d806b221a09b404b406b817643b400e90dd005e43fc06780dd223601b444c935100d613d4276912b224614e40198fdb0b42041429b805b034644cc5ad912705ca05fc17b800f0752078c6fb406b819e007486e80dd223601b444f88f70b0a041c3d091350b360d7c3b18cfb07ea1f2c695401d893e0074817892b01061c342df401d81ba446c2c282170d9244cc05d90ed093e448c363803d019e33f483e801d00d613d475083ae803b127c891803d058213d400e4217893e448c01e80cf017643b406e911b262613d489582171256121c817913524a222649a880330a7204147ed81a311a1085e989849f2246033c05d90ed01ba446c88682170b4216fc01988ab25be087c386902e843f16142ef421789ea020c817806ba21a066489580bb21da01ac87f8271090a197c75e406b81ba446c2c28035019e01ac6cb86671441020e88680bb21da127c89186c71fba194422380cf01ba446c72e8381226a160c3e2907d0caa29140418a3e819f037488d84cd09a245fc891408b80c6022c0674159a1da44cc34e88a281bf211c9758805124102ee06e911b017640bc01a86cf1cb2085c77b90dd02b23dd410f8fdb010208a4895850901be08cc87f92db226609ac052829f00163614276829a84d71fbc44e872d122e002c2668d8484673f6c7ba912b01ba446c284829928de1fbc44e84db122d08a606e911b09ea2434005850f053e13d406e911b00fa51e41f8869f221a44d41ac858906b5087e02f86cf098e0bfc87f9133043e44ac27a890d0465087e29b826a82b3037488d8e59042e437434d805f10fe1b3c77b8467071a02ec81780390452056426382ff05f2182446d92ed00e6448c266816320fa015c10f422989ea13920accfdb00be44ac0ac822904d750848914229a0fa013c06e911b1cb2085c86e869b0d9e3bdc1c680bb205e12dc267821f820a23ba0acc03901ba446c72c821721ba1b3c77b805f017640bc2d4910d1f62448c267809704ee43fc29e92db226502ee0ac80bb09ea086a05dd12b02b2086c2769123045202ea0acc70d00be21fc3678ef708ce396410b90dd0076443411180dd22360f041a78029043e133427a84ed2256448c29c8fdb098e021c87f8f7504ee056210fc03b25d9037610f80dd225d087e15b84f122561d3487f821f21da4b6c135421f856e087c45088ed08b6437434884cd04de350a10fc2b7099a0f8c89186b9108a087a22dc2b709e244ac39f874d0016080487f43e393b2139c15b912e875f14f47ed42b7843e251436f87a284d71ccc899421f843e43741ba912301ba44bc35c82b70d2209ac87f902f075e44341f188a111da1b8c13790ed25b644cc39987292256) (ReplayFast.packedGroup 6 0xf8c18c862f186501d61d682b708260eb432f854707662c041db862119ca35a461986f500e90ede1db80628767104c1d9846300c64ff45ed43b380c6104c1d983f917b6110c92a86be87670eb4031841316020ecc5ed8b0111125074a1b863707c635a418c84111a1e10dc2a192d11b650ece323816708ca2eb45e5931722fa4fdc2208bd3176a0ecc5d1442383e23672209c7cb1a8d0dae2af836a8823343c3b08d6e82531134094435f8672109a180c30106bd10261fc87d4880b17b420443e38186031460143c1a7e651221dbc3f91ae90ece3b08c18875f0ebc04e809b17450ebe65b809917950eb67528b00875304ac0d343a78aca359a1d0c6f50dee32da031cd770f96018a1c3c7b32611011622c8c32802b18a400a402f808a00ba1afc0450cd10c0602287e080c7018c5ba4075813607c41b5406386be351c180838717b6018c58083a11866080c061855700ea110419c92971916348c19a8e5487431894101864713ea02fc8f6865d0a8e01d6310898b1981018e1c38bdb06022c04101806301aa1c8c18c8c33018601d41f78fff074220c440081991d290e864048ce480eb06047e2814f1a45018e312864713ea0f84031865d01a6159c0078074870f2f6c6b4838716010e7e30c876126710e7622e814f021e34421c5d24f11f90e1e10186211e46026c37a8e3486bf0d7c6a3830120fe02442218b01070e118c6198483061e49ac0fb8f0b1a450e1e5808c3303ee0354391831907410de619a8c6886d7030407a87f90ff620bc446924317050d7e1df830086b7188457043018536024c580429b8f9235da03dc0c108be0c6c4cb406980f601a4013420d88d61e140f4816101d102be321871b018e202496a87b880930ce41fa8a4a808b011414d80af040e08340fa8a0d139626044a3804885871de424b40af8536012418080450536185422293cf06b620a4413889b118e28941618a1d0c623ba43df8a010ebe02ba161c0450536156c161895a86b70c049e78a250602011414d9181140225241fa8ee90ee618c450e8ac113e2097c37f85c50f4e0be45164301860228321a8c3511d810c063e7829a85ff1e443d342f98f221e3405d42e988824a5a138c7050b69065638d845f27d902be0228489091e044c2c540a987ee1e9a022c19504e226bc17c87c9147228942e985d10b8a26045088a2d015e12fc2a9863b144a18440ca8489091e1234a0a929b023e024405482e9008a15b44588eeb1dce2212057d3c50912122c94d88770ca6443a054c0a9015e00a217cc7c9286628e20f1c64908fa119494d941503c607a2174c489115a28720f2c46b01d2079216bc00908ca110c0d693c527460abc19e8429020203a2024c7c9147101162288635008a14ac0248269096a1a9c407429b832a09c2128c3eb04a109c60498950832b0654138829b0b8e2842167d28b0cb509cea08865e832b09cc0ca8a0c84e70b3c51289af0cbe151c0d48623091e122c246917d279e270c31b8a3913961ebc310888b0fce09ca167c29b144a222413889810b9e284214dc29b14590b0e244848d0136187c289429b8c8a50dc0ca8a0d0c8a382c14d8a1d135e0b0c1598a38858706a41388a110ab21224247848d0f5e1bd421e85111162226c9f08885122228943218db313961d8424a8a00853319149e440cf819e00a42558596832b0a640ca8a1d056f18944e1429984e20adc4a0855705310ade4ad856305330a640fe89ca8533272c22c8298802b11343e080a7249602b400a429981860b0a0cac7cb14720a640ca8629286628942e3919114590a661388a10832b09c44d78a110ab206544ad427184e2191c14c82b38c4e196a14cc2990f9628e2138c27113950a664ad865f04e2151c2b3829910a6272a14cca0d143a1224245848d139627d414c80bf0c3e026c28988b1117622f4416853f0c7e28b451c82a91e46080c4c0429982ce26ba138c65f0ace151c15982cf12b6189c0d5848904e2283450e8643080a279c14c86f3117e0adc44689af0a2a02449554195891212342b4861f03290b0e245848d0c864b5c0ee427184e2122c24685470c860b0a167c45904e2122c24686430cbe151c161c95b01864b5c6e4427184e228340fe895a84e30acc31386430f6e214432f865b143a151c322829912b622fc46181f703e2030c446883904e10b062af8512856f123c246861f013624d2159ca390cbe21442a38643143a1ebc0d58489091e123430e888511624d8214fc62525950a6e307865a8533122c24682738a7e030c4ad427184e228a44d4897d0ef6110c80b8a0284e312244f384450de61454048907f134625843bd9017132509ae2a3865e84cf10fc9b441ed81d207b2032c0651605095604d8b8301820c8c748425186920e1a124c4510c6a4d1a121c63d186108fe04e8285062a3a34212423388a22792114c3f5279e0502113c5af0b56429a111c291011d04f6014813d0286029c2174221808e49020e7c44d039d087e145830c843710549424217a14e16ac857406b8d960014a3c4003800601aa0f1c0030e4106860018726831b000c3854015800600520bec0030e25059e001876482b3000c36a41338006059a07dc003087503a6001867881cb000c21140df8006147206ec0030925033e00184128193000c30240bb80060e7a014c0030051025e1618242812b)))) (q (q (ReplayFast.packedGroup 6 0x17cc2f885110dfe16e4016813109d9022e00f8441009207141fc83f504be1ec407792970f461da408480d50fba0da40d784650eae022c1cc80d10b7e02ec26083e68213012400f8441102a192c2b6855501de4a5c131825f279e194c24184171e7204220e2c78d0389056606180c5180d04c625584150905012600f80ef0092121203dc64b230d012600f844101de4a5c02486530c960fd41fc82630b121c8c2b6856f0b3e04c40a0847d0906035420a807b0f3e1e8425584ec80f716d42a3934f09e2121c0e780d700f6338a098c59f1e26056426587a10ab103be00f84410ca6192c23e80ef279e205439180d50ada1554098828f054a1b940c682dd0f0e133c3d342dd8bea1da43de8da109d90a96391828f102a15b412f93cf095a1ba436691292222447426882a48263155439183ef07f2098c872813122520b74155c933168907163c8879d038903be23e801f0c961c8c07785890ada15bc2cf815909961b9425e87ab0dba16fc1fc8a1681df11f406a801f0e461104329864b0b4a167c2da85890ade03bc155926b04c613d42bc8e2885570aec15c82ab0d4613b427484ef05f24d0ca0d85f10a650aae3d5858d0f5903be325801f0b1215bc39185a50b3e11f422083ef07ea11ec1fc84f509e213ac38c91270a7616fc077878d0f3a0be428686b1000e0aac15c84291d5a38f22c4c47d01aa194c2c445a588fa16922c4c5550b1117063c880050dd106fe0df85c104ea36ba2e0d0d704da439a2dec03f17b907160e2878682b33c4c2cf81588b6b1f24648447d803e1194220847d09010a3e12f87ab0eaa1e4417c81c5031a0a3c378447d803e192423281e908fa0da45ad45a98fee16fa084d1252222439487a81091fa912fe0d888488637431c1664049809250d431a93c50a2a1da40c686ff063613b425e87ab097e16fa18dc01f06364ae403e431b80924e7400f407b8636174c32685a900f63fc41258c0e8b53174c0628ce2898b1d542624049a4aa01220e4c7c91a4d012600f81c907ea324c02485a58ca6192c2aa856d01aa16220e4d2550391163635682f88393007c329864b0aaa15b48f6858901aa1f7432482a9039116267ea85798f920314674456385f21eaa250c25b02f62a0a213c347021a4cc200fc01f01531f3c573401f803e2054033c7cf0ac5007e3e7801f0826158a00fc7cf0ac6007c72387730a861e440548d410ba62d8200fc5550f9e28cc329801f1a72274429f88290ffe226c6de874501f1007e3e785550c9615b42b186530a2a18d40c6801f1a82306c06180670a3a16fc25e84a080cf505494d8fd5084e4df200fc563278a1bfc31a8515035a1ec43248067003d158e3e48d4c8ab312f436e45498be636322a1c1c51291132e3c884ca8a7f350467c91811785020e14580828a7719dc33587910efe1e8a138c44f0ede09c2263c4c7015600a229cc41f14ce29440868acc8a6f294c9c982d08a3b05bc0b2851c803f007c991451d875a4a6a28ac6350f22063225fc4bf16b50d4e1a9867727f5144e61d93cb0e3d14462f987d88a1b1c1c38080ba898f131c014450586620c6c66b44ff800e3c3a276c6e50dce02ea0f6c46b03d913961e983d919d9135e1e287e50b29133e3c681c4899715cc0ac82f9095239f2263c3e709f912fe056803b0a5512d60a18029014e14aa255c5790eb9007e00f857b09fd008e0b8802289431744698448f82de123a1d6c0a70759126e1a780d0892f018496c41738c9211ac92f81e902e603a2249c3f30ece1dcc4a492b905762a8a247c165005112363e48c388917152457c44898f922c1a0e7c7c916f107262328dfd089a034c733800f027a0722094cae70f9a2c1a033c129288605ac2df85bd274e019c2f98029010e073a1d3c3a714de081c52b43a78416084458c4255808a47b4580843b00c612245ed86391866205432583a71ad20954672448980c601144a393cf1ade174c5ba443b8876018c022845ba5722ba435e443b808a018c2228de3282a10be9e78ddb084f00640068142875f00ec2d842d7a8b218d46ac87b1279e378c16b932301fe29f2022c045075e2c046a381fd186510960d08b1286f318b495486fd01b901166a3837900c610941d78815008a2c0419b8bdb1982026476f8c32875f018c42983ae86f3018c1d78d47160210946b4837910a601121bcc51706f22f6c6ce8853186510966a38063075e0efc0228b01066e30cc9c48ede8827113c90943b388d61a1a1d7cb0102c2024a1d6c0ad00510de6218842d17690c661a980b70a5507961f587da838b1c1437f80ba82c31f3c6a340758e361ee2031c075061e018c95c807516020cdc1bc403388d60a2c22681290066079407481331c02497a019c161023e00ca065c441127501d66bb80cb082601d41d983ad06320ebc0e244118cde20621dbc05d030d07163128463036a018c32f83f90cb6159c9fb85fb0bfa0f8c724875f087a18840318b01082210942cb8533020e1bcc3dd891310563a540e281f1076d109625585931d011046a178533007e499a1f1c7a700d61eb21d7c41300ea118c9928062874324049be43198196104c03a83b3036a018c58083f90faa02e41d7871107423dc40f88c328197018c20983ad00ea0f840b089f50196197c4e18625034215aa03ac3b300ea0c621dbc09917e50c66580872301aa) (ReplayFast.packedGroup 6 0x2cac52781130b1908fe4f38259009a1a9438786ed0dde11f4187802d0172145c9e784ef16322d4411f8b3089df18e40a08b0b166a179c59d447d88c64d8c70a42f190a62c2216cc38b05e22db416c8b3e87671be458684ef08f90b661d982d9168a196458c43b385b20efc5a280af16450b665b08b6d05b22cfc37c86391632295c30f914c85b34f1412c94350ede1da416c845128660ecc28b86270f6250548c89323097e119c5918b3f16a22dd45ab832d004113be414861f013e1812178c38b05e2113c9098517075e505225ad35f0969126e145846709350bc61c5862705e2196c391864701aa2d1438d84ef1fb10bc61c5844f2426145c0a0862713d24ac437f87bf0d4a0a2c589865f09da15e415d8b7316620bc4278863a85e3192439888e320564074178826f203d18ee88990d10e6209bc88b82f121c515e679c8b730af218ec3a586498b0a40a231dc585204115e6878874b22250e2e7218b6d0aba0e2c3888b790dea18ec314844302ce2c8c8c8926b16ea06042bc8b568c7702e47b886398c72027404d8b0a8c7328f404f8a4287172db45bc861d0dea0e2c83f8167012247b41b58b22871718e48f68b23168a295c58c89f50646157c04d80bf071518e637a861d23da0dac52b809b16310dae5a28a5706460daa308cac1013e20a4302c89b0b0d15e60aa90788abb2d843e58b78897b2f3c37b8ba08943054c0a88c0c8917159455e444988922ec40888bc8889304340878d0087fb04d41fe85cd0ba605849e78d6e87fb04d42e6829a86ff10fc935431186221a62128c579129108c61fe878a8427054c0a88a7883cb0a4430841e3897e050a0bec77304a100b6231802c82eb0ca411841358f9e01440f18d3881f71e5423381ad08920fac0be83491c8e07942508f3f017605d407d8bd5026a00a41c2829106fd078e0288b6d00a21f243028d6c80ab0ca49c040518aa6014402a80b58f9e2d8202ac0510426007c0e78b3f03a61be452b86710915014632580b5097a007c2b680510c9602e402a853b1ed902d6109801f0c9615b431c81e3279e02e431d82110aba02d231dcab314de081c30646398c96007c3888489042239d418c462f995a1f34663455d813a3db2114c32904564542109c2290426192c00f8a57167e15740e787cf16c2118c2228767271a2d44598822b26e1098e1938230845308a40fd8211151108a611482ab0452007c1098463091a4f3c3b3862f1512027460587e917d908a600f864b0452157413184bd0b3a027420f80b9257d107e228863525365164a0a9213083d16763e78cac84c708a400f821308c616749e787670b4a1be413185ef8ba63222131c55d04c6174c68645a58ba632fa2cec2290aba007c18c859d0b4a309c2da45a58c7a1fe441793270391167600f83190aba1e541f785b5184e1fec400890b15821e9c3af8a4127d22f7a18cc64b0bdd08a6054801f1566084c24484450f62118c31c8229035a4f14a1a8de304b21dbc3b4829310d60c62114c445279e02e424087670452169429c859c8c734a04244402da79e1d9c016462f8ba62fc2308c46726d10e9e52c809f14e50aae3e78c1a847f08ac3ad421384260e9c308823f03c6073a11fc611055608fa308c213074e08fc108861103c61222308c23f0422240a1d3c3a7047d1826587820b148d0aae48181ff164508fe11f82130c124f3c1554609847e181e3e48ce884c702741938c271d1208c211fc26316da08fc1098605a79e174c6b24263847e084c13186070626181432c848a8c0b098c109823f0c0e0c4c9e78605042608fc9e786070cb224e2303d3cf003e02d2131c23f003e084c27f81e304c518160f185d31861122e59181e3163108fe2f6801f0426192c24584890ade123432485ef0cb208fc1418bde8bdf3a94663456f86261f24663423f8ade08fa2f6c7c91ad9177e560809f1985163604c858c8b4b174c533458d84563d4a1a5c09d0695162637a86f917e915e620a8ce08117022c2dc448b8aba122a2b7c0bf19a1156632c8bf68a7716cc537809f156513fe5378659156513be0628fde85bb056416e42d7928e0b5a267c20910ad132e3d7883a812f1aa404b415f8c8a057a213c435084d0dfe1bf84fe87530fcc1d4426788c2099a114c3f9045112f6033931e84ab007c12a43518f1e0d420bec46702f9006e12f801a895b07fc3eb44ab8c461baa243c4390eb107ae0c481ea823709ec08d445788ae116460342138f9e084a23ecb3315822c321ccc7c919a9084e03380511a72335c5e18213073219646564399889e2d8490985d31a81084e23e8399042601443e68b7888fb2dbc1cc441f9dd202dc0a1439980ce0e64028d29b08a218d47749213003e01421cccb61040e2f0a123c6f5198d011e5788cd68087091c02380430a5500b6028929a803f007c8f6802c85bb2b1c0638a88854b0a94563402d803e0b74154802d0ca6098c40a848885bb0b74016801f279e122216ec02d0912007c01684410ca6192c40a856d0aa6098c57e846503c6125420f84810452409a152c8091511098e1318ac6851f1e5c97a4263951202bc57c41c584963fd2098c5f30be216ea084c28d011d03be01f803b0b2d034602e806125f1022e5c485ba805b007c8f6801f01de00b42424049978e17445ec402d803e110402481c501de022c3d087bf0f0e)) (q (ReplayFast.packedGroup 6 0xe760f7839c850f18fc1434047904a011a267c1f716d5126e19b84ce851b116430241af8362126a041c1af010507ee1aa81fa815702ac14643fd83120ff231dc71b175d18e622280030e06051c37e86e50ac518c631e81f519ce0892317c0c315f1184637b8d6c8b2f147c2cb46098e36301a302c45f19ad048e0b18122864b0f5c19245e79d5a4b122efc53b15f116c684d85ad23b5166685f85ad245d161e66b82a919c9085610582151785099e77485f91c1e25243b987b10f4e1eb400282590e1e19f437782670f310f061e08db4848f091c65d417d87ee112c3d8812102f9008e3ca802286970d2c42f8bee8af30c9c46f412186920ac409081e5836607922add3fb060d061e9e08b43016e43ac0c340138af2156c1aa801323da02d22bcc3fd0b1a156c1aa91ed002515be22e8b568ab7156c1aa801300ce10fc9f5455b86aa004c3b991051c1e50d41fe87cf16b22cdc3068b108ab3492438e44ad865e3112200c33306522a921b5c6f50b0d0a0e1b583788027004c14181cf12921dcc1fa843f0ece121420a8aa321de25aa164c66f0cd61e6214dc4390bbd0a0e009843f24d6032c1cc81fb050616840c0848d091203040a8872301aa1c6c7e2401383f60b2405a829b00260ff214dc1fb05360b262e687cf162d0a6e1cc8de31c1e0ff43e78b1116b2196459b41fb80a2032c61981fb03fe2c020fdc2550732032c0288c3303f60b2414d830b198219645ed42c98a020ff459e8313160107ee028829b1c1e35a2028c0cb03f60b2420081ff03ea14040288a6f061607fc244440188022a241058b8a880314042008050859307ec1cc82c9003e12b42b78488895b1404028830b0ab613fc29d832309590b260fd839901961234280805108020b242ac8b8a88030c2c24641fb880207ec2bc81ff03ea2be45a18e0f0a5d15e60fd84010732007c2bc8af90b6216645e845b1861617b22ccc63d170620c44009449197515e600f863d1686383c2448b83063220c440094490a5f1f245ef41fb83f61002290c7c91ae507ee1cc852103f607fc52b4521803e1484244852f0631148670781348803032c6158e0f091900c606380308733333406583990c0e378c20043998732032c29085990af2124c67445798af216663db86068917156c24545798af22b1c2b281590c2a262c64b4579975e378c67445218f9e335a200c40103ea07fc52f440196fe082c53a4399999a2d1430382839c1e0ff2065c7cf01960a0c2008cc9128e0e62200c52119ad0e663e48cca8507032c3e78ccd073212541414399892a383c1cc428387fa2d02094c7cf19f1032e141840102521f3c0658cf8890f18541058486880304a432582830af220541fe8b5085071f3c0948cf905060b5c2008ad08af312247528d12850704a42bc81290f9e0a0c67c457988021222103c609040e084453044878aca262a094c5790a4215e43e7812915ce082c1918067116625246a086f3090e32b4095c5c504a904a62908bc306162d0c09581291a7218bc71b8d4c8b1b019c31884ee8af315e424a8ee90c62132a2bcc49500cd15d618a84868a871f2c5db441d888e1072277cee900cd132e1fe80b4851b0a3427e43ab80720eaa243c285090d11f63c78574883b0fdc3bc814b19ba1eb43d3834d22e504ae09593c1188e02b405385f1026645a40f3440199421d0c5dc430188b20c021bcc45f2569033e31580ce869f0d1c1258d9302aa3dda0bac1751cd6070a180c1f90cfd0036008800d030d0bfe17f830104f609b48dc4301a31209d48a142ffa416458413791a485c33efc29e90a681130dcc0444289881a204a091c34f02464cca128c3f5088a1d9c3b98250850f153c3b6424f87e21c0c1bc424d818e1c6c3bd88372735010e228863527b6010a0efc415083a0d3412940fd87d20bfa018c31d0e36152c27c86f50c3a1ebc0d5864308be1ee456a88bf118610041438289111a242c42a88390fd6161c9ba8db303be0b8401886970ea603f4126824f060110be96a877a87a30f4423b869487a343e423a91c885ff0d245b2412f818e01d2090c121025e00a2164ce470ee60fdc17f8542805b00b4721842f16da11f41e8816725e6295c9f09191092a2c645bc8b730c1e2d4404d86f5059111f6265941f07a32db4277847d00c60f4463f84ca87a341fc22183d10122295c5bc861d0dea49ac5ab80c30b0e4c0c3bd44ef88fa13bc0b3849516f2187437a8a5716e62c642bc8b5089df018c27784ca8af3026c164c76126724a3416444efa0fe0f440488a5716f22dcc2af87af03b7187437a81da88fb4f3c429847d0997295c58c81f1164511f602691bf28b21dcc2d841db8ae2076a11cc239005110be721802d085e2d8459181fd14ad10be217885316f110be3db855c883f10d421143d182ce2c8a18bc331062d0ece1d983d125cd0ece59383d7168d0e2e311859886d720e4265431787a211e216cc40f0522389211fc61f0df21842016ce4307160b645b693cf0a2e08fc01691ed13ce1bcc222862724d64644429836b062e2c621b5c181028214e45249018862f2c8c30f809b06d50bc6178873926150bc687d874b225908fe4f3802d20fe0afc24280d9237e1114217402d805a107c5b68b3f07660c5c32c828510da0bc2016d3cf0a2e01344f386a5048200b40a080b9047e2ce458a8b4d16d2) (q (ReplayFast.packedGroup 6 0x163469c8de31786026c0ff801307ee25243b9844b0ada18347b6859d149a0afc12f82c503be0e12012c5c503f5008e00480a8803f06ac14140098012007c0118e0f004a12543024025803e0024249801f04a20022011c553003e00244a48e0f004607fc009802506be0fd40be843f08c611fc1878de30de6010c5d3814517a1010e021809b03fe08fc7858ca2808732ec31785f6804b002401181ff0026007c001805109260fd413340238012008c00f8de314de07d4009835f04a1008e004801f1bc629bc0fa80131c1e2be400183990926378c27f401f8012007c24a848c803f0024011848903fe004c00f841d00860952011c009091207fc0098319004a118c13293fd0a4214bc4db8823105e0154031802304790156004848903fe004c13280438b8a1482012c009091207fc009800303f60e641e083130a5e2d0c2f64009800601540128009102a01ec1fe894716a100960128055001201ec2aa82d7004a010c41487ff0012015403d89470006081c5dc8c5919420264a27407b8006302a02ac02503fe015412a85c500124f3c0018d0c80ab00249e7800300aa0024222807b08c6009400183f927fa11fc1878bb90aca1984650407b80124f3c00182a300ab34342e98b508087000c5dc9449194100960018ad080131934001c00300ce00242ce801f082605843e786488013000c3e78009016a132c03385cd004a0112004c7cf000631bc00187cf15ce159414b80670c960d541158009278a010c4ea40098456000c3e78ae70aca0024155843300ce2f0c10a86150132262c0ba8311017e1bcc66b862d08d6192405e80448013000c3e78ae706aa0a5c0338009008631bc1a181ff00a9012636783c28013000c3e78ae703fe2f0c04c8ae7065e0a5c1aa8343019a31ba001c003009200241fe8815279e1692001c049000601ec59f801f028d012609585d3013e04ac1088355009200249e7800319121fa4048811c8257000c03d812b026a051e2e28b748257000c598822b013e0d540248009052e010c9e293cf0aca0004291811d875e14aa024c009279e012408e83fd102a169208ec09f00062c64105807b02562cfa03dc009279e000c5b94049813e0124108800900924f3c08e8355000605042f7844500f50126219809f00124f3c0018b1901325124414882710c221d459883270092044c5b9411d821a04445ec409f80124f3c0018afd0ba6295a03dc355052e08ac9c6901c801301ec2218003039e0ff404f848d0012495408e409f8006073c2448211013e0c642e68254813f12242aa807b0886000c0e785b509120c9c31e8211013e0fbc0e480c312f5027e1aa81cf07fa18cc14b81d10b6a08ac1ed84891bb6016c0a6407b8006073c297807b091a11942da8b71104e207c0868615091208441ed819d0c9e17340a4806304aa371418c80bf0af101ee00181cf0a5e2dc441487ff104620bc24482110596181c8f68319013219cc2da400380f6116c04f807b000607fc10589471715000e03d940700050126115826305421bcc203815b1a95000e04f807b00064f3c4a38bd900922ebc5c58bd10626171412a8ba68093000c03d93cf17b20fe402485c50c722f6a001c09f00f611bc9e789470006051c0b481c102562fda0e0d181104620bc165812b192d05a61218ce31aca2164411882f170630c20a3c14702d217142178659185505a6a248823105e0b2c245861502b2262a0a3d449104620bc1218ce3170615d437c8c22800701ec4a393cf07f2111440a8003028e1c0c37e8169197e171466082f90f560cf4366847f0b7e114c0a4863117ed05a603d8445028e1bcc9e783f9013e15d467185c50ba2336c31c8ce4813f01ec22283f9128e2a2404f81f5257212040b48a6e813f01ec22d809e82d3118c574833c813f01ec9e78afd128e2e3c1fc8a6f02d21f5455981c115f202e404f864b0aa615b46cc81c2838301ec2228947151229bc9e78afd07f2000c0a385c5160218e43c887ab1b0a1b3438f85bf029218c422e8ada82d329bc03d894715124f3c57e8225104620bc152407b89120fe403d844327fa4ae4649901708c612340e4860703fe4c6418c8255069e16d203dc3f909120d54297820b257201ec23191ed09020c642da840d045607040b481c9079a2bfc86741c1838214ba03dc52f09120fe4303807b271e11043a18318847b3c1c0e441c189120fe403d87d506321014246407b891a18f430a84890416181c5c18831100221640e09449230217b408383190a4209542e5807b047a15dc06a80ab034119ee78383b91a3119e61a984288baf0f2c2eb43118c2a510404c8311105107469d2908d03a119ce327944e8ce30fc406e87aa8cd3031c5624667867e1ff47e6465d818a3002329c0c302a23ef2309c0c301eb03d47f681d8890f01740bf4145865e07fc309809d1b7a38cc0a244058186121a171c0c5050a0c5420282e28ca310b41eb833108f1175e216903688db4e9484681ca838710e4309809f038620a444d882d035211b22bfc6f3179a1672012c5d70ba634c40128d4088db15fc4b8408988da0222326c7c91a2519262e28d40825f04bc96a8378869f0f3422f834e83cf04cc0f3460587fa2c8a0b1c163227116362c68cf88b0f46046b2414b888e052a2bfc57f115910be2c38c06850f10bc14343c183ea0f02090c3e90241) (ReplayFast.packedGroup 6 0x50cc0a141f583e219042e141ed855e10a20f2c2e7009d077e893917883b7013428b877108b64c8a0e8d1911601073e7ab81991f2d07269698558838714ec04c8bd08383091c37c861082c316245f786f7185104ce18189e702c21be409941b9879e0d1c3b0925682cf059c03341ab869a0fdca36419589ea15aa0c3c4f3007e12ca0bec19902d105d626f92a7112d00b62d6911e8007000c01641698006238a0b0c00315e9056e00185da829b000c2ee4147800617820a2c0030bb104d600185e28267000c557412f80063572095d07f012209ac0784129825204ac13790a90b5a47f2096c43d086e2982095d1a10b5a4242094c8cd22b504865448b8b0412306a08fc08725990476321812e81fb191414f40e98f661ed405d40cd87ba0f5456940cb84960c748ce409d81962e3404e8b968197026404d8c3e8193189c0c640c18816086205ecf7f036e40f205ac7cb185d029e67f8d570fa2346a04fc7cb17bd024e00c843b0113507c03a40338a3e2b7200dc0190876507c00180330812006421d92550552024c06a801a8067006421d941f0006006421d80330a2a4c7a019c003003210ec98f851d282a4a6c2df811f00660eb200dc7230ada006a019c6350982063200dc00315862bd43be8a848033006c00c903b0065019600d801900660d7c07e85a1030e0ea2019c0030032507404980030032507457187cb01120064a0e8355003601940198b43278211ac93685f12776497a044c30b0033006c9ff808900ce0064139809f19f100660448019014e027e3e58d128033019c00c809f0191029e67c808980364ffc03386290112270ca1b865f0bf602f492a94110182029c05a40c18c5204b42cb8816816b34645738cad183635046a686f7018602d41cf40bd80ce022405e80c9018218a44e180a78f96029a060c067011202f431489c30cbe151c06040c980364a6c9e286c3046643ac12c83430ab5030669c8d1915ce32b460d832f013a030c3bd88350ffe03ca05ec0670033006458940b5921220bc3bd40a7960e331c19580a68153191c10640a79a4e30e405480208113019c00d80a724aa06e442883431d420222054cb0703fa30e2053c06707e218a45898019013e1c442368343014e0f442528325048d029e1a18711014e12946568d390dea08a204fc01b08ce1b0c1a1824881130fc4044809e814f1c446558c6d045232ac37c8d36803303243e080a70032068204fc1b900ed0226233825b28320ac2041c42910d60d4c948821a80f71bdc1b040479d423f9200dc047283a006c666804700f64ae418794370c6e110c98b846120fe024444481670106507400d8c0b1a1a33b416e857102aa1dec00f88311a0e217492a88d71941020e023941d003601ec22d8d1280f7011c31489c300f6011ca0e801b1816027c67c407b808e507400d8ad0808f006c0238de300f63a9475c407b800635e2032c003186a019403d80031a920c2c67a407b83fa2c0a023c00301262b3a00dc01b077e01d402386291386006e00d87cb00f6301c03d8067010641fc04888890036197c2a38ce3011221442e38cda81131ebc67181db19bd020e66b807b8106019c03d80a90112110c00d84370f5e197c98b90170a8e114c38d8bf718260d1c17140a9983601ee04180670036030403d8443111241fc8df8091020e4ae418790170112117c0548cbf049a3482054c7610c3202a432081ab19461c6c3bd828710620d1c48588c510e610dc2b887610c321ea41cf858b06ca0d9c28183cd099102a614284a680f7020c033801b01520cfc3fe80c100f502a69648d410c3215c43e0809124aa1ebc69c855f1039020e5448ac700ce117c573844325720c3c80b8083011346fc08f907f24aa029c212404780062c1200dc01b19d2006c61c8089008e027e0fe80c10e4603549324089960e006e023801b0112115c228906d01222b1c603833703fa3b7a044c00301262b0a00dc047013e006c228906d08de2a2418f93c526921c8c06a82dd0c123fea00dc01b08a241b423780c1063e07f49e293491d09006ea0a845120da1ec423781ad003650d404493c4803711448368091085a0c849e286f300362acc9e6885b10ca065200dd3c50c6a032437f801a813f000c023809f01262a1204fc00300ea027c56c8155068e0f2ca0a9435020e1d7c1bc883326b5027e190846f25364f149a480d51bc2031c38d8ff91ff63f343a483f10e2a11d48e340758006024a023c075008e110c92a809f160e331c61c8ce908be0c5480b824d1a4d027e139806681072acc5448ac7049a2b6a023c07524aa2b9c0238c1b19ae030419f807b81aa1c8c2f2407580f601d422d807a80eb222406a863f187233a46b680751ae501ee6a693c301aa18fc60d8cd71a8234e403ac2dd0e4606ac38d85710c2e13e403a8dd71ce5019e00180931609015622383e903ca04841a488b9056208e2028c65d1501010e52c80c516fd009654380c51809008e061866880270cdc1968aaa8013031c52f40038006002403380131bc604a2009c7cf0006004c00482ab019611ac03387b119f2163427787731292132c2f885f507ee008c12f8083051639ec73c834d03da03a41298133057e023a011c0091786000c2c68d390046082c0338cf90afe2522011c00915cd004e3e780030046002467c864b00ce15944598d41004a))))) (q (q (q (ReplayFast.packedGroup 6 0xe663e58b9c8463019c0d1812081e3026c061854d01e21fe43fd882f100207f61188dc88243191432f865b09d63ac205ec0cb017a0e641ea812103fa2f0a1eac0cb017a0e6418b8a5887670ecc5bd437b8c8a0574273837a87a33d842d68fa087330e640f880cb062d0dee07685ba86330dec18c8a8086f707c41bd43c1977e2e140fe8a66844b191411243b394b607f45ca41f383e207cc54943ad8b5e3d7a1d4d175069645aa1d3c65f00cd089611285ba854717d4151439f9eb616b47c34399817a032c090437b8412305a1b4d1d106964772125c3532399074609081fd03e22f0a065c0670183024c0e840bd80ce0efc12580670c8e068c05e81e908d60d04060820907ee214c2a140c18346019c32381e908d603041fb8ab4818306140d1806724ea191c750829f2706019c32381a324ea3a8414f926903d211ac6e683f710a603041bd8ac9151e1c44065424b8346019c32381e908d60d040d180670c8e07a493a81851d420a7c9c1824b07ee030218ec36915260c7455c4369866a0c8c624424b830a068c0339275034a191c750829f270649a40f4846b1b9a1ff40f4846b265e08548268f8d233e06dc5ca8bbb04962eaa0c2c1a300ce191c0f4846b06d249d205ec1a300ce191c0f4846b24ea0d0405e836900ce068c93a864703d211ac42983551d420a7c9c180c110361c440e081c31f1502f603392690346191c0f4846b1b9a49d40d28c6f15ce34645e18cd70a0a092c1a0903d017a044c01c93831a82061475040c1882e102c060402d805a41da1cbd1990696465a0adc4cd02b5051e266814686f313342514145899a051209ac4cd02690dae26684ba80cb1b84032436789be01921b2c54f00c90d862e7806486bf171c032435389b201921a7c4d500c90d36269806486971344032434789c20192180c6430c25091e1238300838714ec0e1410181fe0402099c6f30265007e321801e85b30a2c16c433f8c3a0daa0c3c6a1030d0cae28b8066864f03a436c42498766092459442a1a0d60a847aa4025808a4f3c031402380460092192c4db00c90c862a285e90a810c7e022940100c50c6653381f315bd0c5e53781f315cd0c562d685ab21490c4e2b38066862342642d791e286171894166866d0a610c0685c85af24690be6391860b1b410bce0b3941f27d20602173c0c3018a2f82126c60903e218ea0f6c0a91ae901ee03d855714ad01ee173838d02ce2c8c2b7800324aa2cfc52b8629088646fc0d6807b0f62279c026941127520dcc21d8181065e030c0aa824d21363f0c5a282f303d901ee5bc8b310006495459f907f14ae0b9c04891bf020e0c9c17c807b16a10be6001925508860fd435f42e7a7d22d5a171c55100c90abe38882af02c23dc216bcb5f2751070e0e18cba83f32c740fc8a7b03de298a165c71b158d0b167da818f1f7d095612a916282ff017477f8e7102fd0b06285887a8563189c03340298c0615ec084802884ff0ac43a5827e85634284398909c8537001434f87a6840b12e403241f5821a043c64d41d3847a3e442838f9480ab39ec02a412f81364a72032c12f03a6189403241d3962604ba053c9c508060a6a032d19103a62f1c0fa806513fa33fa032c12f03a62f1c03283bf184101960e98bc703ea50cc6af8ea900ca2d9c6ad81510c8204bc0e98bc70c52029c6ac93e9020e346c22e83cf19a507d66ad8065040a2d9a0e9c06516ce356c0e98d5f03ea08162e48d5683eb081409741d3814e01945b38d5b0f9634c40e98cff07ea1254610815118f60dfc68d81812195074e097835b104620bc2e48d5718fe30842678aee814f0ffc0328b67014e34c40b38bc704062bba053c20f15dd019603280a71a6204bc4299424814f01946988d5b18420ffc00c8aef178e116419b81d31dbe1f2c04c8d5f102a32ca032cd5b025e0ac41ff8c210cbe4ae41fc854700ca2f1c57781f51abe50249e78517014d07d618781f519b6118c3ea8c7b27ee32cc2348cfe856304bc32f928b1385074e0e98d50855f0d2c1d38a7e855716cc5e48099196903360668a92854b0f5467542a38bfa196a150c50f0a1641720e9c1fd08b2074c3e582a30006024c5e384310ad2200444a80750542189c7748cff0ca231ea151d42500ea0cdc23786270a2e33fc21683d90602464402242a19a9e307c2118aec840b1dc431684ab1ae20e5c32f41f983f2081452c429389621754257401380262b7a039c07300fa018427b40c1a6560302143d2a1084d0a1633c830c850713e4160427f8e72430211cc2390942347203fc62300fe45f213cc6f9097909ce074829284e309c46218c8084e31bdc37a8c3e84cf099c138915104fa4622138c27b04ee47a2133d1c9241609e48b041c3852e070c2ef426595ce1f2c5834263841e080c5e141758b0a05d212dcf87036e411a12cc71b19d10956906826f234d094e83d81932215049e0cd8191215904061348101024e2462076c5f301d909460df8197033609fa124c3b316a62d22113c2272405091e2d585ad2185090e2058ec8847b47d490385091f2d08e6250814f184908ce3e58c38845319142dc82258be6464210cc71b19bd085638d8cd6842314449d4404f809e4162106c455062d0746314801903a101261f8818d04e219d43c980490ce1082e2b9857b0285081e8be814083ff12e45e341fb8a2e) (ReplayFast.packedGroup 6 0x13c4033801f15f204749e7802300fe35c4083875f04a504b60f78a88803f007c57e411d803e019c63f8afc803f019c00f811d00060fe4193807103d90476033801f092a214c58381b5021e2be430f812d0dea06e4568401f823a10fc1fa848108c6007c001810f0e460b2c06a812505ba1c347db42539566095c583401f823a0fd421f931708c6007c1c687230596035416e90051ffe16147db870d1f8a37341c98ff4823b0e340338af904a64ae41fc836f0c4e5004a0192f31626118c58087230596373419e80c905761b941bb8255079a29dc08e8ab486ef29c4546811d82aa04721b7c25307f2019c32f857d071a2be401181330e222bfc0e28a9f15162b2c54741c5832a131417f866b1ded008e1c691ed1b9a1c8c165802312ae2a2456380311541008e06a8ac5153e008c0e243279626019a18ac3f900ce0f8c32f42538006094c00180670b924bcc580425395a210d457c861f04a60a1c21381ef10ea2a1c4878db284a71d8458341db88ba36aa0a5c377064d04e63e58d26820311dc1ef91c2803f04e400f843f0296076c1348aa302024fdc9b341db8b7a0e220a5c139029609a46fc414b82721de41c4413980ce2a641cd813906de0dc41c584f101d904e654c806727c204543ea806715320dfc39182cb0272052c1ea4139824a498c0014125824e094a045c80b0115007e033941d00062be403391bf02722bf40b38a89024a10fca0f81db07ea10ec58384810ae20544231801f158d0c4618a8310819b0f7406643bf877e019a1ffc33306390ff67b181931f2d0fde13c81f102c10f068e0834b23850c6618c83c087e70d2c91e43f1a17616ac86442c18c8a4c34036849c847b507c03341d3847a0b040e9427984f22e9a086cbd7021a0fae685810f176d07d60fa8ba687b70fac3bc931c87ab060441084650c8e37da1e7d1dd0e7a477a0f1c28b08ce220c0f14369813203d2125c36906ce092a1d8c20521e50df6033865f0006159c03e4329865208ac000430b8b5a41c2167c64518950b362cc85af0b5642da14ec29d054b16bc2d58fc0853b403c2d68fc68493092414e8c5b079e313a14ecb5305490a461458ba50e121992116c335045908c6379812e845b0cdc6374227844e40041b39008844f0d2c1a99002844b02f49d7421783663e841a58f9a83670d4c1b38f9882e7006421d40b385220a2c059416d866a0cbc19b8c3c828b00fc1f440fd8956019a069c0fd00cd015e043937d02e6034a000c3a7000213d427584f1229e452c8a48145228e05f481880570b5a1c348404057800213d48a78145228e13c48a484eb22961ae40b6822f226e05f4818803b289a1c340c49081028e015c10b416d800205148a388eb25be05b40a34145844a40c400084eb229606cc113800109d6452c05e8225028a40c2113c5a10b5a089a112c001017a019c2b38225000506ce00080bd00ce159c00181b3206208960cb90cc83670004275914b036602f40a2c4f5229e1ae427891490076513489b805906d622ac96f81450afa160c11242278caa42020d9c5ab0b5a06cc8ab4225a2aa0df41d740018002019a0b6c19b21990006112914b06a6453c1a5914913ae061c315834f0002146c050816d1cc208b4113831e845b19145cd4227844e08948a58353229e0d2c8a481870b56455c3cd84aa844f08948a58353229e0d2c8a489d7069e00040c3862b0142163c116849d210216b418f4225a7de0894000853522a61b348a78367229202843949150844b0c941a3914913b2453a10bd19306d506ce1d89080834b085c2d68226834710fc1f986be830b02643f4405588ce01520afc567265103c6220901681d72f8c5478c53172207c407840bd87f202d603381a3036602d493a81851d4102d60d980bd00ce068c1f880b5007e03ac259866f0cd64fbc112879907fd03ae05e8067034606940af9183004a0f5408240b580ce069403f80bd01d6019c0d181a5046202d406b879d27f2011205acc17185a4bcc05a4231817a06cc11883e90b42460a0d9c23101d602f40658067034606940388121008a06cc428865f09e213ac03f81050f3a0a7406b8b851502308c21883371f050abe8b78306853b191c054932f06820bc20d9c3f7036629ec5c08be718120cd421a8f8310a230520d9c64701524cbc1a0831d042a43ea0d8c1b30362068211dc0b9055d08c6033823109ea197a118c0bd00ce068c3cf82310cb614447d583fe8463191447883fe81d7019c0d283fd01d61e84255818681d7019c32f80bd04620f6c1fe9183007e019c0d180a11d4215ac9768045059e147c28d81050bf60a74201840506820b3418583c5047603aa202c03f05160c342058467048614dc16480ea88070fc48b7429d8686045414e934f18890b3e11882cf00cd0ff61fe83db017a068c7d5879f07ff041402243fd87b608c405e918307d30fa488f834b22250f6e0d1806704620f6c8c84293807e0a4a1f4c35306ce443a1edc5f30a2244fc24e43d98b5a3ee21eac79d095509ae7e9834b1fa108c606583d91786019c06580bd046201141ea864108b20cdc13543d980ce032c05e823107aa011432083d910a2197c2a3843108b20cdc7c1862f132d0f6603380cb017a08c41ea885101e234e21eac04514de2b9c550843108b20f241998479112620bc6c983f115b509ae061826b132d)) (q (ReplayFast.packedGroup 6 0x39e0c485a1017a00cc0cf80dd02e2039c03b41218fca0d541ae40e78d1e05d40a388a911da08bc8208ef71c761acc83380c10e5209f413d9065208e25ac81a40dda3de47f40ba905481a3022490b869724650226347868d2435011e090807680670644019813b01a20572019c03f00661abc07382ba8067061c0c88375007e02f4019917522b6434c1b78513001e3a8403b8047091e079c02f9085227a075413a82f8806702241b7849903220dd405e80dd220600fc0078ea100ee0d1c24781e71ffa017c8fd90a703aa4684019826f1f26036c5384089830e06441ba803f0112447c0bb8513001e3a8403b848f03ce402402f90b903aa46c413682f987262f920bbc089030e06441ba80bd00de13c414482f901da16f40cf817100da0e24919906302ee46c2044c18703220dd401f80bd0b420624348827b070e3a040c581a709e2051c07688a900da23b4044836c870f06441ba819f06e70b842f9816686df13c41d3436da362410489e87e325d2051a0bbc35904da05da060c0c1028d0d3e2e0829b0b510c96192834706d90c961b7834f064a485a1b7c36f243d005e1b98d6c801f003c00b8076870b0e141a5836720c50e1682f835320b50dee61880c315990dde1a991ee86e71f2c69c436f869648b21b6c35306ce48521a4c585063100260048a5883fb04bc45888bb105e20b40fe43458a96155c57c433f8ae60b5a18bc31715110c5618a834f064a473218ad1db0696473a13bc6ab0f59021e13b827d0751019e043806680d301a403342c18582019a149c29300cd0486090806685f30dec03342f395f6019a170c49d00cd057e0af806685af4dbc03342cf859e019a15bc2b700cd0b461798066858f4acc03342c38716019a15fd37700cd0a8e1518066845308a40334095812a019a103c20700cd01fe03f80668423084403342bb85ae019a076c0ed00cd0ace9798066825704ac03340a98152019a157c85300cd0ab6a1b8066853f4e8403342998566019a144c29f00cd0a0686d806684f3270c03341bb8376019a139c85100cd09a63c2806684af37940334253a37e019a124c3e100cd01360268066848f27d4033423398fe019a110c9e700cd083e9d4806684174e1c03341fba0fe019a0f7d19100cd07b69f0806683c745f403341c9a4d2019a0dcd27500cd06d67368066835f2d7c033419ba70a019a0c8c64500cd060e311806682ff191c03341678cb6019a0a5c65700cd050e3148066827b1894033413ba756019a099c0670c4a1b240e4412580ce188c26b40d98502019a064c0d90595030697089e08163008c52d40ad84f2080c18140898d76278200ac44d0036376c02f801480e704cc132401580e6006c22680ad0162376c02d806100ce006c8f6807307f60114044801524aa000c060916f024a0324066813304260b82099c1f70145033683985ad22050326272824881830fec0d28105019a083c12440b180ce01cc056801b0c521914058803b041616ec24b93a88163019c2269344815b019c00d844d002a18a43b581828113019c0648675278a50cc03991ed0036113400a80ad07f601f41d786e5011234943d582bf055d02b6a2c94330036016c25a4073803601cc0d7834480e7019c226862900e6492a051c233183501ce03380ad08ce006c22681ad0146030403387c100ce01cc051862922fa197c2fd894d0b2a1e6c38683c280e7028c09d81ad0516119c226838700361eac3d687930eea164c1398073076a04cc0588003092e47b43d58795008a1294094819b037d04ee11083810f5904ce3e0806681ff04a413d826d2129028e03391ed035a006c226813303c60a2c1d2846708520e8c14c8045097e03fc92a8003027a35c43d087e500c2041405182470322050c2d5813b212d050e849813b84de1292099c067003617fc8be83ae81ff019c00d844d0c5206b407f81e30bfe196a07fc06701fe17fc8be40ff80ce495407f86a7111e4b8c15f87c081ff0a2c22681ad074a0f1413482d100ce1e8c4a6865e815b02b43e040c183c64e2c21083bc812708148ee4089858e158a03dc091067d01d61e0826d072d010603a80930082022403d80c106c2018a041c1531825010603a8629232204cc03a907f01060ab419c809300f646fc020844302ce06b407f847b286e17fc1b693d9097e050c32f91bf09e235c49f48372826701d483f8083057e0ce4049807b018207dca0f82f30e46018c0a890790e5641ea041d3e9010503fe39180d50c12049407f817e81070cf42318075237e41fc0208629088606b462e8851286e4c8405b90eb05b217fc1b6808281b307dc30440c180ce030406c941528b24a6c32f9411016e07ea06cc075237e006c574848501b20386a1983ae811b041418880e10539021e04680872575045e15a88fc8227405c976828881bb47f40c391ee8047007c56d80670046197c2a393cf036a2be41f7926b088204cc06e8ab30386044c27c80030df61d7c18a40dd80464f3c583406988fa0fbc2308c7f087e1de41a4908f05860f6c09d80690f5a0e143c9877512d6045c0a580dd0faa0be208ed15d0f75044e05c87110386073c38683fc8047007c56d8023023a2b440898afc823b04740789409062a1d7c1298af8823b008c0da81410a722be49359281088202e409987110a763d5a011c37f15b6007e0338b130cbe) (q (ReplayFast.packedGroup 6 0x2c60058341020a069418884710639023e01481ef096e04c2018c7ab1f560412011c3e9128a1eb2005c3a700464ae4187803102e602f42a3800b2812088422282af1b2e038c240845308c61c8c06a86bf1b9a20540ca808f049a02c40f880c31ffe02cc5cf40b1855e11142408463049a1afc40a80d50e4602c412a82dd01671c8c073827b1fd502c61738b7b17d2026c7a6408f8e4606fc63182e70c123f62005c023257200c40b980bd00c602c418984f109d613d40598441087e0cf457f82d50382070c05c87111f4616b404785ab1ec60eec00540b3816213d427584f100de00c40318023257205cc05e86bf202e4e3c19c92fd01aa02cc0cf80c1049a0b7439180db0b5a3f12060c7ad070206fc17383d901b502ce05e938f25721afc19c80d50062008c0b980b305ba06240738faf02d23f42059c0d50e46093416e80e7200a3edc0be8ffe816315ac09e8279018215ac0598031230649ec06780b1018202f413b40cfa51e00c48c180c100464ae40b980bd0672392404e803f0952294c355815d036a4bb43d2821b05f502ce0678031018215ac8c1813d004605cc077827924f60274113803921d2034c36882dd08c602cc18640ef856e4ae401f92ed018202f493d80ef0672034c368811a81df49ec0189183004605cc16e80db06a6039e3918fd7049a404a06dc723201609347e940cf818215ac09e8031017a09e493d878302ce0dfc06d85fb098a03bc091811300ba067c06782d7021613f206dc417081e4c5a069c0bd0f55030695c80bd00623eac14d80e728f1027611383e901b6085a047c2ff013a3ea47d18f9d1f0214b454d402380624ae40b9808f2806118c5378023102a0cf2047c3a7257200c40b980bd011e0304165408f874e4ae40188173017a023c060c46306724c5c9fb840f01a60304139810081a70e9c15b80a900e215aa060c2a30ad6392409d83e324f604f429981670822075c35285fb01de4a64976830c81630b74113408f8e4600c4580817314de008c15b827301aa0b748c180f08077079443f40318076034c11182b30552025c01484b7017a07b41d3823d0f561eb461d81ef0f2216f42f98ef705c2067c018871103462bfc02381c5018206fa023c0b90e2209c4058809d1f3a3ea47cb817d1ead00c601d8071017a00a425b81ef0be60b840b281a105520acc0f6819f02de0e9c04b87ad257230ec307875f061e151c151823d08821f541f3931701aa1c8c018808f082a114c023809101c60e0c13e80eb05ce06cc07987fb121609a499c427d8e4603540e282dd04d31cf4395901281b3138c06c4223832a0e9a10fc0bd034d083e81090f702fa43c2102c32b028107fe38881cf015a04347a841f9973e320c04d8aa083eb0e8428c80b8839b04f45f68c39065620540e68c0b06860ca45fb41119ae61f2c6a040c78e460bdc134405180a2043c0888043018e2ea208ec621023907ce22a8c4083cf188430e8bd083ab07542d583ac83ab3d9c2d68fa6835f1aac0d787e504021644298829483a31bcc0fe41bb86761ff41cf40c5818a2ffa0dac03f1d0106ce6408b9d17d6107c62b4177813a2a5a0bac2b1041d025604a817282e30bbc134410d821a1bdc0fa410d87d60d54088810c80a3030c028400980460022041c151010505361a1821f068104b60968a6e828b07dc1018b86821310ec5ed4101804629ba078c2052015037e29e91d481a31bd469c403381a200ca027c3b3009e042200dc1990541003e0fc89f2801b0e9c2b5813d01ce1b3c36486cb0cea19ac33b83410686006c1148279008a0374082800f017a496c006821b01bd039e1d383f90d9608a407386cf0d92065415b927b023620548f680f100c60404006c05d001a01da080c2dd0549039e03e810101ce04ee01f80bd1d0225141f1410181ce15ac365807d012e05cc364813d017a0404367827924f6007406e801d023620548f680630c120b2c0f882dd03fe403a08dc33d0d7e118c93f410983e62f9a080c3f32455039e1b286cb245e0d2c9118187164206ec012805d059900c6154819105320a2457c82ad004602c44918a6d14b200c452f40d181a20d2c8f940dd83a20c5a068c4b7069a0dda01dc03b074d00ce01991fc81830fdc18140978322022609e8166807707bc09e856a805300ec01483a6808f0cf415c81088077064402e806106e500ce1b391ee805300cc05e8189005201c401d81a7008e168404486df01ba16dc3d54089811216dc2e091fc81131eac24f8228808f02f4014803b034e011c2db849f0f55013e1049356808f011c0358228808f02f401d8ec5007206d4038803d006616840c48145008e06cc1c28367036e459c13d83b308de046a023d2170752418c7d083590b0a046440388cb029900a601980bd0b42062403b84eb09ea011c0cf80dd0052485c88f90630b0a00d40ad88cb255e201c1bc869b01a21a4c8ba87e524620d5416981191f4100a60c485a1017a00cc0cf80dd091e05c40b2819100ee06c4073905b028e232c42087e322ce00a413a827d235247340368ef71b9a0bbc301866b0b22088a014c5a1028e232447d8ee5032204042dc921d0d6e0304331868901121a2c3c48fbb048a48641ca83e7088e0dc416980972352013c17e80288203051c4698887221e0eec8d486bb01821a24345824524320d544b5810107c9) (ReplayFast.packedGroup 6 0x41d38005862601f2000c03100020034189800509ee00d42764005801a0c4c00080310d5e012c1e28115005e02ac0158037006602f4024806f03621b5c45a8005000e13743688307035e17f41444007822a0f142238005000e49c4005803905220064116826480730bd417686dc805700043578591001600aa019c4f3001900be09e800d0626066c000800b00de1ddc96e8531040200ae00c822d06662b9a006c001007a02f40248e80800b002c1a083ff0031000600580310002025c05e8049008a05cc006805f06c61b3c59081c900564bb4374890d24f600e480a80050bce002c1af8319003a09ac2d5837b1a820f5c881402b800200341b181c900be2c84367804900160c4c038803300560d0c28684c70a92058a015c001001a0d8c0e4805f164200cc03883130d9e1cdc2338049003200ac145850d0156131c184854907d90036000800b027a003400c83ff00560a2c017831309e6066c0198133060d00ce033925a805f3d2c183830508d649ea006c00100620e9c189802f001a2432017c313027a00bc13c927a805f0c4c7a5800b068601240a68225048500ae005816d08010006000800b006204f401c8097017a01240b9802300ba089418984f703620a240cd85270bfe1ddc015801906820d0c15e84c702060bb406e81be80570c3c03c874704cd0046094802b002100061398000805709ec13a82612279004600880ff04da16b48d84011a2ea16b484440018062012405e80970016140402b806500a6017c03b8011005600fc10b8033064a0e141d480870a8e0d6410e800106820d0c0278b4b05de0a5c2cf8227010202943f687f3005e211c11b85610d1242c405d825d076d014e0188049017a06d4029803280af00c402480bd036a0274019832524f6021c2a38001009e014e029827b04ea44f41a6913a80a70ea413691b1069646aa027c00b02e20d0201bc13d017614340ab4035827a13ec92482d3058d00c61398097230500a606180c4802f0e9c00b8d6d0016000c57c8037040600d401881e71856125411980291a0e3594220876124d60a1c68f403780622f4201acd6d0016000c57c81f70062151c5e880351a0e0d6c41487ff006e347c1f7800b00062be40fb804f05d21f541878eef19bd013e5e88af9038632ec1978116806f2be40fb835b104620bc31781da806b190c1fa8bd10016000c57c81f70a8e00d4034908f1aca26e44118829105e1ffc5c18cdf0672320c0e1944f197500d60018af903ee347c22e839d029e34446b281070ef21eb44eb859a8063005c1df80cb00062be4020844305a24fa411e84830472118c39182dd043203547e240298062050c06580030052059a018c0b903861c447b8872b1ee60b7c57c8031047635ec76640318172070c3888f710e563dcc06382de8053062457c817f0322005c014804104a607ec22190eb09064e54230846304721c8c10c907a80530644031817f017208ec0a881c30e222be42a38f710e8a0c0200cc0b10003012403a806b0062083c0118029017a023c275807100de002c0c4803500020114762818b006e4744825858502b600644654037801601140c881890d72051c464935106d60164029804f02fa465c01b8ff6809f0644005903d1f6600de03680570be6072c06e4035a3ba411c0be91cc8003012403a806b0062083c0148071031200048e8904b0b0a00644658134803300d4957880706f21a2434d8693229e47a412282d306aa04647c440018b560064024807500d600c41078023005201c40058001208a47641dd919704ea013c054800b009e05fc01b8e671f0a06dc5ca82af073100de0f0872301be3fda000c0310b4e168c2d5804900ea01ac1078023005201c40c4817d1bd237b482883bb207a09d4117805911d2239c47587c7255e210439292ff25be0e441c78a9b026a160c2c0904f006e048400040378d1e00dc11a88b721be0d5c0e34031817a01ac0248075031200c203ac36f005301ac0058029012e01141d39183012601ac04b9183049602841a9806b079d00a605e806b009200a42b591e5011e0d4c01f84b123b619ac261402980d601240148293096e092a035c049001602f40358045012e3b144eb833f016206540058095239e41241a490f480d702c42d08fab00ea0c4403585b080eb02cc2d08fab0762006400580dd00ea08cc0c34075816616847d580bd0092002c1af8075239a16ac8ec879b01fa0f1c6a0407581660d7c2d08fab00320124005834b21e601d40e4807f063101d6059834b0b423eac1b1839706c616847d590f3017a02cc1e0831500ba0064024806b00ee08948f1803d04b60e540008075172502ce27a83a68163151c1d3408fa39e47948e2817d209101260cf8022806347048e38169208500b62af809b056a3252011c031004605fc16d4023874e008c047831309d613d405e805b0016011401680cd043e032c00587ad0702494c13d84a518de0ac419580eb079602c41a1804918c902c6239830b07bd008e1d3805b0162023c8c180bd034e01ac01140b18016032c0479183008a0374082405b8196002c06e403180b6002c065872301ba023c00580b5074e0d04022803100d60bc202dc2790372016c0bf81e9081607246e6800b068202d4047804501960ac409e811f074e069ca1584eb09ea02c416487ad07020c6c34181770375)))) (q (q (ReplayFast.packedGroup 6 0x121491c80070022106427883af011a1e742ca4001801e00041d3801d005e002c0bf86010bfe17c400f80210192006423191ed03f6110c62e8869000e0c4c70880b705b243ac142402180260644007802f02fe007c109800b030200041d3801d0be217ec093800707ea0044278819707e2406c3ce8595075d007e0078001001605fc9f48018803b003c0178013003a09cc1b0401d801e007c00e8100803f003c3918463252218042ff825308864fa4434848310d60baa00ec00f0e46118c006804125790036007802f02fe0034000401380020644007802f02fe2c0421d8144802306442759182800305fc0008a890322003c0178b0100222b6c6c983610b9220c41398afd111a2be400f93cf14de2c1c03d81fa80230e9c000800f005e0dfc935928107de4fa4568842b08822c1c5378ab30dee04743af83e28003003c01785fd0aae004c06180010022133c0a8801d106a0c043ff809101ee0d842e481fb1912057c0fc401183220044084401d86460cd4007800123da3132000c01d00260644007802f001605fc0008181004200940a89070804b004c0c88cc1004a0422010c013001e0644020802117b63304012cd2308ba00f2000c00f032217ec9f480250042018c5ed8cc119160d4411f80011ad100862ab80130186003c01784cf02a220d43ff80f700422e7a012d083001d007619a84ac8027155c0bf801317da0cd40bf8bed001e00940c88c33005e002c8f68bf7003a0fd41f78c0b03020b24609822b0482054c837402582fe0354391860902b23f6200ec17f001e12140208b8b17ee1afc04c8445022e30e2009c01d0f02004c0bf80251716003c0178bed0066110421f8bf7030a302a019c00f24d605fc0c88c33001e002c0c083a7001e002c08284eb00f900960c8817f1866003c00582d1088600cc0824013801e155c0c8802f0186004c08484cf106a1ffc07b812b173d004e06185570322004c01b8cc1004a262c30d8d6e806f004c0618557001e00bc31b84cf02a220d43ff80f7188a0cbc1b440218c6e0c3c3ef80f48027030c2ab800f005e05fc2208011099e20d43ff80f700260ce406a872324ca3132009c191001e00bc26788350fce030c3c08557001605fc94b8181002605442ab87170e7209fc84d8653107a0c42009c5ab064100460c885f100c60c7c40a86f303fa35a2007c00f02fe0044051819102e617c4009802101ba2e2c01b8c2b0ad208fc4148bf7113608c4042403782fe004405187b703990086008817f1835004e008817f15110046010817f0322003c0b980dd00260a3431b82dd03ba20d43f3801105961ee4132881515f100460bf801305ba0644007817301ba1c8c06a80110c763f62008c013006e05fc16e8191001e05cc06e872301aa004201bc037004205fc0c8800f02e60374009828d0c6e0b740ee88350fce20c44008569009a05fc16e872301aa064402287cb04b233a41718313272100de010817f0322003c0b980dd00260a3431b82dd03ba20c4400803f102a15a4026402182fe0644007817301ba004c16e80d50ccd004e0c8800f02e601140bf85fb01ba004c5738a6f04ca0cac568803715660cb411f802115f22b6c1a88001154100de009800f04ca0cac568819102e629bc0bf80dd008a17c4042818d04be104c37f8afd0fa22b6c01b835e802705fc0c8800f02e6037431b80c30aae01245e18013195a0cbc04c8439054d004e0c8800f02e601245e1817f01ba17c40098d3903fa1bcc37a80851a99004e02480c302fe0644007817301ba18dc40a8d4d009600e400981d88073064400781731786188421e817f01ba01142fd8831106a200448587e71d2a14fc083803905860b8c3af8f168097012440a8d4d001e06440b98bc302fe037402286370bfe01542238d1902aa11746888107035600046374049818605fc0c8800f02e603742ff845907721f2c418882f1002224c024804b0862126c0268815009e0154693820d0949013e0bf8191001e05cc06e804b0936013440a87cb1a261944252404d802e0cac20985871a0d012e0bf8191001e05cc06e804a809311640bf8191001e05cc06e8337077220bc4498edf0f96070c024804b80620cac5dc8651173d01261dc882f112620c4400833708b200f4663832b1942175c8c08ca3049e32fa01fc191001e05cc5e18ae702fe03742f88815010a074469c403d865e49ba01cc313037900de3728670802705240114011842a3f62007c00f0322460c27583a6801f0df40c8804502fe003c01b8011074e041401e832b007250d4140820b0282408c05080070f3e035c1898c31002602e40a88f58807300f4195800f0322011401b810500220df43ce9023028206440078045006e04141be879d204600e401ec191008a00441be85c9022100461d3837d032201142f885fb00222034278836080230df401b800f007a408c0ef800f0322011401b803d06fa408c2fd89b5286604dc1b084f5289a049400884a4807b003c0c88045006e04142f885fb000e1e742788594806f06440bf8034801f0df40bf800f006e01cc01cc32b01c100de0bf941500e5004e14086f3057e113ca1a804d05561eb45558af915be004c53383c9014d00d68938486806701846ed4031813e2f0a017c00b06f900ae162819903263eb200cc37d001b04b40fb82031715001e05e807c8003) (ReplayFast.packedGroup 5 0x1e0038010801300240084041845a004201fc263002100f6097801080770a0c00840399b72004201bc301002100d633d8010806715a4008402f92f60042016cdc1002100ae3c5801080530cc4008402781360042012c0f9002100861048010803f0cbc008400d835a003200ec0d11a99006e061801080270cdc008c00500320992006c0e50029002e0b58022800300040b340098412210a003c1f103f90016005800507de002400382e50491001e00081e300020a64000801b002600140038289002e0024031800b08320ab459783ef0302000c8b7808300220b740068f47013618ea00dc001000a004c292800900c60e9c00384eb09ea002c20c8289055a2cbc1f781810006106c8b7808303863d9439883d0802700040048063074e001400384eb0016106414482ad165e0fbc0c0829d03aa0b748f681c28013000400582ad000a0fd40098141000e0a24001800900360a648f680b903861c447a880ad1ead006e000800900160ab400283f50026001c144800307de14e422481eb165e0e9c0b3829923da13d42f987110b662bfc08682c11f523e041378f7a8013002c00f80010026002c00280070512000c1fa82ad0036002402882e700520cd40618043040600b200dc0d5000a002c1f7871900020014003872300160ab41fa801302820a24001801d0c760864165809b165e006a00ecfc5031e3eda00dcf47031e3d12009c001000a001c14f801327920bcc3ce84e304ad004e0008573053e060c00283f5000e0ab4005870d0ea20cfc3ce80d8800b00040f18001055a002c00d8013000a002c00e8719003f3c0c123401d8016004c01782491e360b740154013803a1eb400f86ad00021f5400c801d0f5a004c144802f000a0ab42de801f0cd63bdc1288046803f118c00c801d0922131200ec0b30025006e09f93e28033000414c4013864e003e0008088800b00bc005807d000200143ca87ab001e05ec14d87a72896118415682890e1a1b940748019053e052c0ba80ed0bf20b3c1a2801313b21dfc294828f2522005c04581f50036074a00cc0050f2a1eac2748228802710fc847803b004d003e2df821109d20d3a002c0010016003c09e80050295003e0078001055a002c597400f8bd6003a008c001055a0402007c0010022003c01782ad0026006438881c303820ff200cc001055a002c9e7820480270004008800f005e0ab414c80630e22070c0e7816102a23d3c0cc8f5c802300040178461055a002c12382b704660abc24a8481040e11041d581c303fd003e0058034801b00340a885c91861003616e8fc480030034000800f074e004c005817f0be217ec020825305a2)) (q (ReplayFast.packedGroup 3 0x2e00280a30c86006c07d802f1a3100260018005002602c400480a308b20042004c005008a02c4009800b00060efc0188097002e00dc00480bf0036028c1df817924fa00c409c8149004e187c01983d31052209c44d881f007612640ce8107021e0cfc0884037800a01140098017068a002c00180330012200405f82dd112a05e401e81388047001404b804480170014005855c800f0074003400b800a01140f7813d0082032c0188017004e02c400580a30006008c0a480368017001400580448007001402281ef027a050c01f80030016016a01ec43103e500960138033249a0092015c02b228a00f2008cc630021) (q (ReplayFast.packedGroup 2 0x1ebc49a4007856200140078017068a050c01884a5004200a401240038032001402280030012001c1df80310046005c005802b087a3532005c0050039001e04b80050146190c00d80b1002e001c057803119ae002c00f8739195a1ee400688c3107200d2005c0051a9a028c00d800b002a32b401c8e330059) (ReplayFast.packedGroup 1 0x40078345000a000c15881430c1e060c00b8031022206a401385710c7e13e40038d4d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33779 : (runProg 6 (evenMask 217) (s33779,get4 s33779 0) p33779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h44 h56 h63 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7128,(R u1 Z3 1)⟩,⟨Z787,(R (R Z4467 u63 63) u127 127),Z7702,Z787⟩,⟨(R u29 Z1470 29),Z5228,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,Z7308,(R u1 Z195 1)⟩,⟨(R Z1014 u4 4),(R Z4777 u72 72),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5388 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R Z7434 u80 80),(R u65 Z440 65)⟩,⟨Z1193,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1193,Z1193⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨Z2770,Z6572,Z2770,Z2770⟩⟩,⟨⟨Z561,(R (R Z4119 u63 63) u127 127),Z7541,Z561⟩,⟨Z1353,Z5062,Z1353,Z1353⟩,⟨(R u44 Z2147 44),Z6040,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2999,Z6966,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7190 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4652,Z7745,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6260,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z268,Z3639,Z7339,Z268⟩,⟨Z1116,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z1116,Z1116⟩,⟨Z1735,(R (R Z5442 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6450,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,(R Z3975 u72 72),(R Z7458 u80 80),Z488⟩,⟨(R u56 Z1210 56),Z4932,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1964,(R (R Z5692 u63 63) u127 127),Z1964,Z1964⟩,⟨(R (R Z2836 u103 103) u120 120),Z6624,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z594,Z4166,Z7579,Z594⟩,⟨Z1388,Z5093,Z1388,Z1388⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z7003,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7218,(R u65 Z66 65)⟩,⟨(R Z931 u84 84),(R (R Z4735 u72 72) u84 84),Z7810,(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5322 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z6308 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3684,Z7384,Z308⟩,⟨Z1138,(R Z4820 u72 72),Z1138,Z1138⟩,⟨Z1811,(R (R Z5498 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z6486,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z508,(R Z4011 u72 72),Z7495,Z508⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4968,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z2000 39),(R (R Z5737 u63 63) u127 127),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2853 56),Z6696,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z694,Z4230,Z7633,Z694⟩,⟨Z1409,Z5143,Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3206 u128 128),Z7059,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,Z7254,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z983 u84 84),(R Z4755 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6354,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z361,Z3763,(R Z7412 u80 80),Z361⟩,⟨Z1171,(R Z4853 u72 72),Z1171,Z1171⟩,⟨(R u44 Z1835 44),Z5567,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2647 56),Z6528,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z539,Z4051,Z7517,Z539⟩,⟨Z1328,(R (R Z5011 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z5797,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6926,Z2965,Z2965⟩⟩,⟨⟨Z767,(R Z4296 u84 84),Z7657,Z767⟩,⟨(R Z1437 u60 60),(R Z5194 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6174 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7139,(R u1 Z12 1)⟩,⟨Z791,Z4536,Z7709,Z791⟩,⟨(R u29 Z1483 29),Z5236,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,Z7314,(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩⟩,⟨⟨Z460,Z3873,(R Z7439 u80 80),Z460⟩,⟨Z1198,Z4904,Z1198,Z1198⟩,⟨Z1937,Z5633,Z1937,Z1937⟩,⟨Z2780,Z6584,Z2780,Z2780⟩⟩,⟨⟨Z565,(R Z4126 u84 84),Z7552,Z565⟩,⟨Z1357,Z5068,Z1357,Z1357⟩,⟨Z2156,Z6052,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6976,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R Z7196 u80 80),(R u65 Z34 65)⟩,⟨Z883,Z4687,Z7763,Z883⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6274,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z282,Z3645,Z7347,Z282⟩,⟨Z1121,(R Z4804 u72 72),Z1121,Z1121⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6458,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,(R Z3981 u72 72),(R Z7464 u80 80),Z496⟩,⟨(R u56 Z1214 56),(R Z4941 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1970,Z5708,Z1970,Z1970⟩,⟨(R u56 Z2841 56),Z6660,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4183,Z7588,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨(R u44 Z2196 44),Z6102,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7022,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7230,(R u65 Z70 65)⟩,⟨Z936,(R Z4739 u72 72),Z936,Z936⟩,⟨(R u93 Z1532 93),(R Z5329 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z6318 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z321,Z3725,Z7393,Z321⟩,⟨Z1142,(R Z4826 u72 72),Z1142,Z1142⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6498,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,(R Z4016 u72 72),Z7502,Z512⟩,⟨(R u93 Z1281 93),Z4980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2032 39),Z5745,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6886 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4250 u63 63) u127 127),Z7638,(R Z718 u80 80)⟩,⟨Z1413,Z5158,Z1413,Z1413⟩,⟨(R u44 Z2246 44),Z6138,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7068 u80 80),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,Z7262,(R u65 Z128 65)⟩,⟨Z988,(R Z4762 u72 72),Z988,Z988⟩,⟨(R u93 Z1591 93),(R Z5367 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z368,Z3794,(R Z7418 u80 80),Z368⟩,⟨Z1177,(R Z4862 u72 72),Z1177,Z1177⟩,⟨Z1850,(R (R Z5586 u63 63) u127 127),Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),Z6538,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z544,(R Z4058 u84 84),Z7523,Z544⟩,⟨Z1333,Z5022,Z1333,Z1333⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5806 u63 63) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R Z6932 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4334,Z7673,(R Z773 u80 80)⟩,⟨Z1442,(R Z5199 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6185,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7148,(R u65 Z21 65)⟩,⟨Z795,(R (R Z4587 u63 63) u127 127),Z7724,Z795⟩,⟨(R u93 Z1487 93),Z5252,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6242,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3613,Z7321,Z247⟩,⟨(R u93 Z1082 93),(R (R Z4787 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3877,(R Z7445 u80 80),Z475⟩,⟨Z1202,Z4910,Z1202,Z1202⟩,⟨Z1945,(R (R Z5646 u63 63) u127 127),Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z6596,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u44 Z572 44),Z4136,Z7559,(R u44 Z572 44)⟩,⟨Z1365,(R Z5075 u84 84),Z1365,Z1365⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z6982,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z7203,(R u1 Z42 1)⟩,⟨Z905,(R (R Z4706 u63 63) u127 127),Z7782,Z905⟩,⟨(R u29 Z1503 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6284,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z293,Z3671,Z7356,Z293⟩,⟨Z1127,(R Z4811 u72 72),Z1127,Z1127⟩,⟨Z1761,Z5468,Z1761,Z1761⟩,⟨Z2574,Z6470,Z2574,Z2574⟩⟩,⟨⟨Z500,(R (R Z3988 u72 72) u84 84),(R Z7481 u80 80),Z500⟩,⟨Z1218,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1218,Z1218⟩,⟨Z1974,(R (R Z5716 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6674,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4188 u63 63) u127 127),Z7599,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1396,Z5118,Z1396,Z1396⟩,⟨Z2209,(R Z6112 u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7039,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7236,(R u1 Z100 1)⟩,⟨Z957,(R Z4744 u72 72),Z957,Z957⟩,⟨(R u93 Z1536 93),(R Z5342 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u44 Z2453 44),(R Z6330 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3730,(R Z7401 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1146,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1146,Z1146⟩,⟨(R u44 Z1820 44),Z5527,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),Z6510,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,(R Z4031 u72 72),Z7507,Z519⟩,⟨(R u93 Z1293 93),(R (R Z4990 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2037 39),(R (R Z5760 u63 63) u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2895 49),(R Z6902 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z722,(R Z4256 u84 84),Z7646,Z722⟩,⟨Z1418,(R (R Z5164 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u44 Z2253 44),Z6150,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u64 (R (R Z3287 u60 60) u63 63) 64),(R Z7072 u80 80),(R u64 (R (R Z3287 u60 60) u63 63) 64),(R u64 (R (R Z3287 u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3563,(R Z7295 u80 80),(R u68 Z182 68)⟩,⟨Z994,(R (R Z4768 u72 72) u84 84),Z994,Z994⟩,⟨Z1623,(R Z5373 u84 84),Z1623,Z1623⟩,⟨(R u113 Z2509 113),Z6371,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3823,(R Z7424 u80 80),(R Z375 u4 4)⟩,⟨Z1181,(R Z4869 u72 72),Z1181,Z1181⟩,⟨(R u68 Z1857 68),Z5599,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨Z548,Z4082,Z7528,Z548⟩,⟨Z1342,Z5037,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),(R Z6941 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z779,(R (R Z4367 u63 63) u127 127),Z7689,Z779⟩,⟨(R u124 Z1449 124),Z5215,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),Z6190,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3376,Z7095,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7173 u80 80),(R u65 Z25 65)⟩,⟨Z802,Z4616,Z7736,Z802⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6250,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z261,Z3632,Z7334,Z261⟩,⟨Z1107,(R (R Z4792 u72 72) u84 84),Z1107,Z1107⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3887,(R Z7450 u80 80),Z482⟩,⟨Z1206,(R (R Z4920 u63 63) u127 127),Z1206,Z1206⟩,⟨Z1950,(R (R Z5662 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6612,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u44 Z581 44),Z4150,Z7569,(R u44 Z581 44)⟩,⟨Z1374,(R Z5081 u84 84),Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z6071,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3051 u127 127),Z6992,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z7210,(R u68 (R u65 Z62 65) 68)⟩,⟨Z926,(R (R Z4731 u63 63) u127 127),Z7789,Z926⟩,⟨(R u29 Z1508 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z6300 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3677,Z7364,(R Z297 u72 72)⟩,⟨Z1133,(R Z4815 u72 72),Z1133,Z1133⟩,⟨(R u39 Z1770 39),Z5476,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),Z6478,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,(R Z3994 u72 72),Z7490,Z504⟩,⟨Z1229,Z4957,Z1229,Z1229⟩,⟨(R u39 Z1984 39),(R (R Z5724 u63 63) u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6682,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z683,Z4214,Z7618,Z683⟩,⟨Z1405,(R (R Z5126 u63 63) u127 127),Z1405,Z1405⟩,⟨(R Z2236 u108 108),Z6122,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3169 64),(R Z7053 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7243,(R u1 Z104 1)⟩,⟨Z962,(R Z4751 u72 72),Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6342 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z352 u103 103),Z3738,(R Z7406 u80 80),(R Z352 u103 103)⟩,⟨Z1155,(R Z4844 u72 72),Z1155,Z1155⟩,⟨(R u44 Z1826 44),Z5545,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2616 113),Z6518,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,(R (R (R Z4046 u63 63) u72 72) u127 127),Z7512,Z534⟩,⟨Z1321,Z5003,Z1321,Z1321⟩,⟨(R u56 Z2042 56),Z5774,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R Z6917 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z746,(R Z4274 u84 84),Z7650,Z746⟩,⟨Z1425,(R (R Z5177 u63 63) u127 127),Z1425,Z1425⟩,⟨(R (R u44 Z2263 44) u60 60),Z6156,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3320,(R Z7078 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3569,(R Z7302 u80 80),(R (R u68 Z191 68) u84 84)⟩,⟨Z1002,(R Z4772 u72 72),Z1002,Z1002⟩,⟨Z1627,(R Z5380 u84 84),Z1627,Z1627⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3848,(R Z7429 u80 80),(R Z379 u4 4)⟩,⟨Z1186,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1186,Z1186⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5607 u63 63) u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),Z6556,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z557,Z4102,Z7535,Z557⟩,⟨Z1347,(R (R Z5056 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),Z6951,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z783,(R (R Z4418 u63 63) u127 127),Z7694,Z783⟩,⟨(R u124 Z1458 124),Z5223,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,Z7110,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7131,(R u1 Z4 1)⟩,⟨Z788,Z4507,Z7703,Z788⟩,⟨(R u29 Z1474 29),Z5229,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3585,Z7309,(R u1 Z206 1)⟩,⟨(R Z1015 u4 4),(R Z4778 u72 72),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5389 u63 63) u84 84) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R Z7435 u80 80),(R u65 Z446 65)⟩,⟨Z1195,(R Z4896 u72 72),Z1195,Z1195⟩,⟨Z1930,Z5620,Z1930,Z1930⟩,⟨Z2777,Z6578,Z2777,Z2777⟩⟩,⟨⟨Z562,(R (R Z4120 u63 63) u127 127),Z7542,Z562⟩,⟨Z1354,Z5064,Z1354,Z1354⟩,⟨(R u44 Z2150 44),(R Z6042 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3015,Z6971,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7191 u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4670 u63 63) u127 127),Z7746,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5278,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6264,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z269,Z3641,Z7340,Z269⟩,⟨Z1117,(R Z4799 u72 72),Z1117,Z1117⟩,⟨Z1736,(R (R Z5453 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6452,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,(R Z3977 u72 72),(R Z7459 u80 80),Z489⟩,⟨(R u56 Z1211 56),(R (R Z4936 u63 63) u127 127),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1966,(R (R Z5697 u63 63) u127 127),Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6654,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z599 68),Z4167,Z7582,(R u68 Z599 68)⟩,⟨Z1389,Z5096,Z1389,Z1389⟩,⟨(R u44 Z2191 44),Z6086,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7004,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7227,(R u65 Z67 65)⟩,⟨(R Z932 u84 84),(R Z4736 u72 72),Z7835,(R Z932 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5325 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6310 u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3688,Z7386,(R u39 Z309 39)⟩,⟨Z1139,(R Z4821 u72 72),Z1139,Z1139⟩,⟨(R Z1812 u103 103),Z5501,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6488,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z509,(R Z4012 u72 72),Z7496,Z509⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4974,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z2001 39),Z5738,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6704,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z695,Z4234,Z7634,Z695⟩,⟨Z1410,(R (R Z5147 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨(R Z3207 u128 128),Z7060,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,Z7259,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),(R Z4757 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6356,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z362,Z3765,(R Z7413 u80 80),Z362⟩,⟨Z1172,(R Z4854 u72 72),Z1172,Z1172⟩,⟨Z1845,(R (R Z5571 u63 63) u127 127),Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z6534,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z4052,Z7518,Z541⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨(R u56 Z2049 56),Z5800,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2969 u60 60),Z6927,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z768,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7658,Z768⟩,⟨(R Z1438 u60 60),(R Z5195 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6178,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3326,Z7085,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7141,(R u1 Z18 1)⟩,⟨Z792,(R (R Z4550 u63 63) u127 127),Z7718,Z792⟩,⟨(R u93 Z1484 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z6234 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,Z7315,(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z4784 u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z469,Z3874,(R Z7440 u80 80),Z469⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨Z1940,Z5636,Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z6586,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z566,(R Z4128 u84 84),Z7553,Z566⟩,⟨Z1359,(R (R Z5072 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2161,Z6054,Z2161,Z2161⟩,⟨(R (R Z3024 u60 60) u63 63),Z6977,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R Z7198 u80 80),Z35⟩,⟨Z894,(R (R Z4690 u63 63) u127 127),Z7764,Z894⟩,⟨Z1500,(R (R Z5284 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6276,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z283,Z3647,Z7348,Z283⟩,⟨Z1122,(R Z4806 u72 72),Z1122,Z1122⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6460,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,(R Z3983 u72 72),(R Z7466 u80 80),Z497⟩,⟨Z1215,(R Z4943 u84 84),Z1215,Z1215⟩,⟨Z1971,Z5710,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6662,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4184,Z7591,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1393,Z5104,Z1393,Z1393⟩,⟨(R u44 Z2197 44),Z6106,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7029,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7232,(R u65 Z71 65)⟩,⟨Z941,(R Z4740 u72 72),Z941,Z941⟩,⟨(R u93 Z1533 93),(R Z5335 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6320 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3726,(R Z7398 u80 80),Z340⟩,⟨Z1143,(R Z4828 u72 72),Z1143,Z1143⟩,⟨(R Z1817 u103 103),Z5519,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6500,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z513,(R Z4022 u72 72),Z7503,Z513⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5746 u63 63) u127 127),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6887,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4251 u63 63) u127 127),Z7640,(R Z719 u80 80)⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨(R u44 Z2247 44),Z6140,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z7069 u80 80),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7267,(R u65 Z129 65)⟩,⟨Z990,(R Z4763 u72 72),Z990,Z990⟩,⟨(R u93 Z1593 93),(R Z5368 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z369,Z3797,(R Z7419 u80 80),Z369⟩,⟨Z1178,(R Z4863 u72 72),Z1178,Z1178⟩,⟨(R u68 Z1851 68),Z5587,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2682 49),Z6539,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,(R Z4060 u84 84),Z7525,Z545⟩,⟨Z1335,Z5024,Z1335,Z1335⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5810 u63 63) u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z6934 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4336,Z7679,(R Z774 u80 80)⟩,⟨(R u124 Z1443 124),(R Z5206 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2305 45),Z6186,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,Z7159,(R u65 Z22 65)⟩,⟨Z796,(R (R Z4588 u63 63) u127 127),Z7725,Z796⟩,⟨(R u93 Z1488 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z251,Z3614,Z7323,Z251⟩,⟨(R u93 Z1083 93),(R (R Z4788 u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3878,(R Z7447 u80 80),Z478⟩,⟨Z1203,Z4911,Z1203,Z1203⟩,⟨Z1946,(R (R Z5652 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2785,Z6606,Z2785,Z2785⟩⟩,⟨⟨(R u44 Z575 44),Z4143,Z7562,(R u44 Z575 44)⟩,⟨Z1368,(R Z5076 u84 84),Z1368,Z1368⟩,⟨Z2182,Z6066,Z2182,Z2182⟩,⟨(R u124 Z3034 124),Z6983,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7204,(R u1 Z43 1)⟩,⟨Z906,(R (R Z4707 u63 63) u127 127),Z7784,Z906⟩,⟨(R u29 Z1505 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6286,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3672,Z7357,(R Z294 u72 72)⟩,⟨Z1128,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1128,Z1128⟩,⟨Z1762,(R (R Z5472 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2575,Z6472,Z2575,Z2575⟩⟩,⟨⟨Z501,(R Z3990 u72 72),(R Z7484 u80 80),Z501⟩,⟨(R u56 Z1219 56),Z4952,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z6676,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4190 u84 84),Z7600,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1400,Z5120,Z1400,Z1400⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7041,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7238,(R u1 Z101 1)⟩,⟨Z958,(R Z4745 u72 72),Z958,Z958⟩,⟨Z1553,(R Z5343 u84 84),Z1553,Z1553⟩,⟨(R u64 (R u44 Z2454 44) 64),(R Z6332 u80 80),(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3732,(R Z7402 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1147,(R Z4838 u72 72),Z1147,Z1147⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6512,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,(R Z4032 u72 72),Z7508,Z522⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5768,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u49 Z2901 49),Z6903,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z724,(R Z4258 u84 84),Z7647,Z724⟩,⟨Z1419,Z5172,Z1419,Z1419⟩,⟨(R u44 Z2255 44),Z6152,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,(R Z7073 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3564,(R Z7296 u80 80),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z996,(R Z4769 u72 72),Z996,Z996⟩,⟨(R u64 Z1624 64),(R Z5375 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6372,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z376 u4 4),Z3830,(R Z7425 u80 80),(R Z376 u4 4)⟩,⟨Z1182,(R Z4870 u72 72),Z1182,Z1182⟩,⟨(R u68 Z1860 68),Z5601,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2734,Z6550,Z2734,Z2734⟩⟩,⟨⟨Z551,Z4088,Z7531,Z551⟩,⟨Z1343,(R (R Z5041 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),(R Z6942 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z780,Z4386,Z7691,Z780⟩,⟨Z1451,Z5216,Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,Z7184,(R u65 Z26 65)⟩,⟨Z803,(R (R Z4618 u63 63) u127 127),Z7738,Z803⟩,⟨(R u93 Z1492 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6252,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3633,Z7335,Z262⟩,⟨Z1108,(R (R Z4793 u72 72) u84 84),Z1108,Z1108⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3935,(R Z7451 u80 80),Z483⟩,⟨Z1207,(R Z4921 u84 84),Z1207,Z1207⟩,⟨Z1951,(R (R Z5671 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6614,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u44 Z584 44),Z4156,Z7572,(R u44 Z584 44)⟩,⟨Z1377,(R Z5083 u84 84),Z1377,Z1377⟩,⟨(R Z2186 u108 108),Z6072,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),Z6995,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3471,Z7211,(R u68 (R u65 Z63 65) 68)⟩,⟨Z927,(R (R Z4732 u63 63) u127 127),Z7791,Z927⟩,⟨(R u29 Z1509 29),(R Z5313 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6302 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z298,Z3679,Z7366,Z298⟩,⟨Z1134,(R Z4816 u72 72),Z1134,Z1134⟩,⟨Z1789,(R (R Z5480 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6480,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,(R Z3996 u72 72),Z7491,Z505⟩,⟨(R (R Z1248 u72 72) u84 84),Z4959,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z1987 39),Z5732,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2850 56),Z6684,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z684,Z4216,Z7623,Z684⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6124,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3183,Z7054,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3527,Z7248,(R u68 (R u65 Z115 65) 68)⟩,⟨Z979,(R (R Z4752 u72 72) u84 84),Z979,Z979⟩,⟨(R u29 Z1564 29),(R Z5352 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6343 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z355,Z3739,(R Z7407 u80 80),Z355⟩,⟨Z1158,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1158,Z1158⟩,⟨(R u44 Z1829 44),(R (R Z5550 u63 63) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),Z6520,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z535,(R (R (R Z4047 u63 63) u72 72) u127 127),Z7513,Z535⟩,⟨Z1322,Z5006,Z1322,Z1322⟩,⟨(R u56 Z2044 56),(R (R Z5778 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),Z6920,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z747,(R Z4280 u84 84),Z7652,Z747⟩,⟨Z1427,(R (R Z5182 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u44 Z2264 44),Z6162,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3321,(R Z7080 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z3572,(R Z7303 u80 80),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1004,(R Z4773 u72 72),Z1004,Z1004⟩,⟨Z1637,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R Z7430 u80 80),(R u1 Z408 1)⟩,⟨Z1187,(R Z4884 u72 72),Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z5610,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩,⟨⟨Z558,Z4104,Z7536,Z558⟩,⟨Z1348,(R Z5057 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6954,Z2990,Z2990⟩⟩,⟨⟨Z784,(R (R Z4420 u63 63) u127 127),Z7697,Z784⟩,⟨(R Z1460 u84 84),Z5224,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z6204,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,Z7114,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7133,(R u1 Z5 1)⟩,⟨Z789,(R (R Z4510 u63 63) u127 127),Z7706,Z789⟩,⟨(R u29 Z1476 29),Z5233,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3586,Z7311,(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),(R Z4779 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5397 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3866,(R Z7436 u80 80),Z455⟩,⟨Z1196,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1196,Z1196⟩,⟨Z1931,Z5623,Z1931,Z1931⟩,⟨Z2778,Z6580,Z2778,Z2778⟩⟩,⟨⟨Z563,Z4122,Z7543,Z563⟩,⟨Z1355,Z5066,Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z6046,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3020 u60 60) u63 63),Z6972,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7192 u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4671 u63 63) u127 127),Z7760,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6270,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z270,Z3642,Z7341,Z270⟩,⟨Z1118,(R Z4802 u72 72),Z1118,Z1118⟩,⟨Z1737,Z5454,Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6454,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,(R Z3978 u72 72),(R Z7462 u80 80),Z491⟩,⟨Z1212,(R Z4939 u84 84),Z1212,Z1212⟩,⟨Z1967,(R (R Z5701 u63 63) u127 127),Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6656,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4168,Z7583,(R u68 Z605 68)⟩,⟨Z1390,Z5097,Z1390,Z1390⟩,⟨(R u44 Z2193 44),Z6088,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7006,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7228,(R u65 Z68 65)⟩,⟨(R Z933 u84 84),(R Z4737 u72 72),Z7844,(R Z933 u84 84)⟩,⟨(R u93 Z1530 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R Z6312 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3708,Z7389,(R u39 Z310 39)⟩,⟨Z1140,(R Z4824 u72 72),Z1140,Z1140⟩,⟨(R Z1813 u103 103),(R (R Z5502 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6494,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z510,(R Z4013 u72 72),Z7497,Z510⟩,⟨Z1254,(R (R Z4978 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u39 Z2002 39),Z5741,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6884,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z696,Z4236,Z7635,Z696⟩,⟨Z1411,Z5152,Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z6134,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3208 u128 128),Z7064,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7260,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),(R Z4758 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6358,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z363,Z3773,(R Z7415 u80 80),Z363⟩,⟨Z1173,(R Z4857 u72 72),Z1173,Z1173⟩,⟨Z1847,(R (R Z5576 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z6536,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z542,Z4054,Z7519,Z542⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨(R u56 Z2050 56),(R (R Z5801 u63 63) u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2970 u60 60),Z6928,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4314,Z7661,(R Z771 u80 80)⟩,⟨(R Z1439 u60 60),(R Z5196 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2297 45),Z6182,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7142,(R u65 Z19 65)⟩,⟨Z793,(R (R Z4551 u63 63) u127 127),Z7719,Z793⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6236 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,Z7316,(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R (R Z4785 u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5410 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3875,(R Z7442 u80 80),Z471⟩,⟨Z1200,Z4907,Z1200,Z1200⟩,⟨Z1942,(R (R Z5637 u63 63) u127 127),Z1942,Z1942⟩,⟨(R Z2782 u120 120),Z6588,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z568,Z4132,Z7557,Z568⟩,⟨Z1360,(R Z5073 u84 84),Z1360,Z1360⟩,⟨Z2170,Z6058,Z2170,Z2170⟩,⟨(R u124 Z3028 124),Z6978,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7199 u80 80),(R u1 Z40 1)⟩,⟨Z895,(R (R Z4691 u63 63) u127 127),Z7770,Z895⟩,⟨(R u29 Z1501 29),Z5292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6278,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z290,Z3649,Z7349,Z290⟩,⟨Z1124,(R Z4807 u72 72),Z1124,Z1124⟩,⟨Z1759,(R (R Z5463 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6462,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,(R Z3984 u72 72),(R Z7475 u80 80),Z498⟩,⟨(R u56 Z1216 56),(R Z4946 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R u56 Z2843 56),Z6664,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4186 u63 63) u127 127),Z7592,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z6108,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7037,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7234,Z88⟩,⟨Z942,(R Z4741 u72 72),Z942,Z942⟩,⟨(R u93 Z1534 93),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R Z6326 u80 80),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩⟩,⟨⟨Z343,Z3727,(R Z7399 u80 80),Z343⟩,⟨Z1144,(R Z4831 u72 72),Z1144,Z1144⟩,⟨Z1818,(R (R Z5520 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6502,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z517,(R Z4025 u72 72),Z7504,Z517⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2034 39),(R (R Z5752 u63 63) u127 127),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2859 56),Z6897,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4252 u63 63) u127 127),Z7643,(R Z720 u80 80)⟩,⟨Z1415,Z5160,Z1415,Z1415⟩,⟨(R u44 Z2249 44),Z6146,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u64 Z3280 64),(R Z7070 u80 80),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,Z7285,(R u65 Z130 65)⟩,⟨Z991,(R Z4766 u72 72),Z991,Z991⟩,⟨(R Z1604 u127 127),(R Z5371 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6369,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z373,Z3799,(R Z7421 u80 80),Z373⟩,⟨Z1179,(R Z4866 u72 72),Z1179,Z1179⟩,⟨(R u68 Z1854 68),(R (R Z5597 u63 63) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z4062,Z7526,Z546⟩,⟨Z1336,(R (R Z5028 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5816 u63 63) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6938 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z776,Z4342,Z7680,Z776⟩,⟨Z1445,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z6187,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7163,(R u65 Z23 65)⟩,⟨Z797,Z4594,Z7733,Z797⟩,⟨(R u93 Z1489 93),Z5259,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6246,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z255,Z3615,Z7326,Z255⟩,⟨Z1091,(R (R Z4789 u72 72) u84 84),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z479,Z3879,(R Z7448 u80 80),Z479⟩,⟨Z1204,Z4912,Z1204,Z1204⟩,⟨Z1947,Z5658,Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z6608,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z577,Z4146,Z7567,Z577⟩,⟨Z1369,(R Z5077 u84 84),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6068,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),Z6984,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,Z7206,(R u1 Z44 1)⟩,⟨Z907,(R (R Z4708 u63 63) u127 127),Z7785,Z907⟩,⟨(R u29 Z1506 29),Z5305,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z6294 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3674,Z7359,(R Z295 u72 72)⟩,⟨Z1131,(R Z4813 u72 72),Z1131,Z1131⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6474,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,(R Z3991 u72 72),(R Z7486 u80 80),Z502⟩,⟨(R u56 Z1220 56),Z4953,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,⟨(R u56 Z2847 56),Z6678,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z671,(R Z4192 u84 84),Z7602,Z671⟩,⟨Z1402,Z5121,Z1402,Z1402⟩,⟨Z2233,Z6118,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7042,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,Z7239,(R u1 Z102 1)⟩,⟨Z959,(R Z4746 u72 72),Z959,Z959⟩,⟨(R u29 Z1554 29),(R Z5345 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2455 64),(R Z6334 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3733,(R Z7403 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1148,(R Z4839 u72 72),Z1148,Z1148⟩,⟨(R u44 Z1823 44),Z5540,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6514,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,(R Z4044 u72 72),Z7509,Z531⟩,⟨Z1307,Z4997,Z1307,Z1307⟩,⟨(R u39 Z2039 39),Z5769,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2921 113),Z6909,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z729,(R Z4260 u84 84),Z7648,Z729⟩,⟨Z1421,Z5173,Z1421,Z1421⟩,⟨(R u44 Z2257 44),Z6154,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3318,(R Z7074 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3566,(R Z7298 u80 80),(R (R u68 Z189 68) u72 72)⟩,⟨Z998,(R Z4770 u72 72),Z998,Z998⟩,⟨(R u64 Z1625 64),(R Z5376 u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z377,Z3843,(R Z7426 u80 80),Z377⟩,⟨Z1183,(R Z4871 u72 72),Z1183,Z1183⟩,⟨(R u68 Z1863 68),Z5603,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2748 56),Z6552,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z554,Z4094,Z7533,Z554⟩,⟨Z1344,(R (R Z5046 u63 63) u127 127),Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z6944 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z781,Z4388,Z7692,Z781⟩,⟨(R u124 Z1452 124),Z5220,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,Z7103,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7188 u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4619 u63 63) u127 127),Z7739,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6256,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z263,Z3635,Z7337,Z263⟩,⟨Z1111,(R (R Z4794 u72 72) u84 84),Z1111,Z1111⟩,⟨Z1729,Z5438,Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,(R Z3973 u72 72),(R Z7453 u80 80),Z485⟩,⟨(R u56 Z1208 56),Z4926,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1962,Z5674,Z1962,Z1962⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6616,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4162,Z7573,(R Z586 u4 4)⟩,⟨Z1380,(R Z5086 u84 84),Z1380,Z1380⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z6996,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3472,Z7215,(R u68 (R u65 Z64 65) 68)⟩,⟨Z929,(R Z4733 u72 72),Z7792,Z929⟩,⟨(R u29 Z1510 29),(R Z5316 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),(R Z6304 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3680,Z7367,(R Z299 u72 72)⟩,⟨Z1135,(R Z4817 u72 72),Z1135,Z1135⟩,⟨Z1799,Z5489,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6482,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,(R Z4006 u72 72),Z7492,Z506⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4960,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1996 39),Z5733,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6692,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z692,Z4220,Z7624,Z692⟩,⟨Z1407,Z5138,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6126,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,Z7056,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3528,Z7249,(R u68 (R u65 Z116 65) 68)⟩,⟨Z980,(R Z4753 u72 72),Z980,Z980⟩,⟨(R u29 Z1565 29),(R Z5353 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6344 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z356,Z3741,(R Z7409 u80 80),Z356⟩,⟨Z1167,(R Z4849 u72 72),Z1167,Z1167⟩,⟨Z1830,Z5554,Z1830,Z1830⟩,⟨Z2626,Z6524,Z2626,Z2626⟩⟩,⟨⟨Z536,(R (R (R Z4048 u63 63) u72 72) u127 127),Z7514,Z536⟩,⟨Z1323,Z5007,Z1323,Z1323⟩,⟨Z2045,(R (R Z5782 u63 63) u127 127),Z2045,Z2045⟩,⟨Z2942,Z6921,Z2942,Z2942⟩⟩,⟨⟨Z748,(R Z4288 u84 84),Z7654,Z748⟩,⟨Z1430,(R (R Z5186 u63 63) u127 127),Z1430,Z1430⟩,⟨(R (R u44 Z2265 44) u60 60),Z6164,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z3575,(R Z7305 u80 80),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1007,(R Z4774 u72 72),Z1007,Z1007⟩,⟨(R Z1653 u80 80),(R Z5383 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2515 113),Z6402,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R Z7431 u80 80),(R u1 Z421 1)⟩,⟨Z1191,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1191,Z1191⟩,⟨(R u109 Z1906 109),Z5612,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6560,Z2768,Z2768⟩⟩,⟨⟨Z559,Z4115,Z7537,Z559⟩,⟨Z1349,Z5058,Z1349,Z1349⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨Z2991,Z6955,Z2991,Z2991⟩⟩,⟨⟨Z785,Z4422,Z7699,Z785⟩,⟨(R u29 Z1468 29),Z5225,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3394,Z7119,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7134,(R u1 Z9 1)⟩,⟨Z790,Z4520,Z7707,Z790⟩,⟨(R u29 Z1477 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3587,Z7312,(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),(R Z4782 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5401 u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3868,(R Z7438 u80 80),Z459⟩,⟨Z1197,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1197,Z1197⟩,⟨Z1936,(R (R Z5624 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2779,Z6582,Z2779,Z2779⟩⟩,⟨⟨Z564,Z4124,Z7544,Z564⟩,⟨Z1356,Z5067,Z1356,Z1356⟩,⟨(R u44 Z2152 44),Z6050,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3022 u60 60) u63 63),Z6973,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7194 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4672 u63 63) u127 127),Z7761,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5280,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z281,Z3644,Z7344,Z281⟩,⟨Z1119,(R Z4803 u72 72),Z1119,Z1119⟩,⟨Z1749,Z5457,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6456,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,(R Z3980 u72 72),(R Z7463 u80 80),Z495⟩,⟨Z1213,(R Z4940 u84 84),Z1213,Z1213⟩,⟨Z1969,(R (R Z5707 u63 63) u127 127),Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z6658,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4170,Z7584,(R (R Z614 u80 80) u108 108)⟩,⟨Z1391,(R (R Z5101 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u44 Z2194 44),Z6092,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7007,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7229,(R u65 Z69 65)⟩,⟨Z934,(R Z4738 u72 72),Z7846,Z934⟩,⟨(R u93 Z1531 93),(R Z5328 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6314 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3710,Z7390,(R u39 Z320 39)⟩,⟨Z1141,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1141,Z1141⟩,⟨(R Z1814 u103 103),(R (R Z5508 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6496,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z511,(R Z4014 u72 72),Z7501,Z511⟩,⟨(R u29 Z1255 29),Z4979,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z5742 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u56 Z2856 56),Z6885,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z714,Z4248,Z7637,Z714⟩,⟨Z1412,(R (R Z5156 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u44 Z2244 44),Z6136,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3209,Z7066,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,Z7261,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),(R Z4761 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5363 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6362,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z367,Z3793,(R Z7417 u80 80),Z367⟩,⟨Z1175,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1175,Z1175⟩,⟨(R u68 Z1848 68),(R (R Z5580 u63 63) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2668 124),Z6537,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z543,Z4056,Z7522,Z543⟩,⟨Z1332,(R (R Z5020 u63 63) u127 127),Z1332,Z1332⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨(R Z2972 u60 60),Z6930,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4330,Z7664,(R Z772 u80 80)⟩,⟨Z1440,(R Z5197 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7143,(R u65 Z20 65)⟩,⟨Z794,(R (R Z4552 u63 63) u127 127),Z7723,Z794⟩,⟨(R u93 Z1486 93),Z5251,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6238,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3595,Z7318,Z244⟩,⟨(R u93 Z1077 93),(R (R Z4786 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6420,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3876,(R Z7444 u80 80),Z472⟩,⟨Z1201,Z4908,Z1201,Z1201⟩,⟨Z1943,(R (R Z5642 u63 63) u127 127),Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6594,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u44 Z569 44),Z4134,Z7558,(R u44 Z569 44)⟩,⟨Z1362,(R Z5074 u84 84),Z1362,Z1362⟩,⟨Z2171,Z6060,Z2171,Z2171⟩,⟨(R u124 Z3029 124),Z6979,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7200 u80 80),(R u1 Z41 1)⟩,⟨Z904,(R (R Z4705 u63 63) u127 127),Z7774,Z904⟩,⟨(R u29 Z1502 29),Z5296,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6280,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z291,Z3651,Z7351,Z291⟩,⟨Z1125,(R Z4808 u72 72),Z1125,Z1125⟩,⟨Z1760,Z5464,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6464,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,(R (R Z3986 u72 72) u84 84),(R Z7477 u80 80),Z499⟩,⟨(R u56 Z1217 56),(R Z4947 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨(R u56 Z2844 56),Z6668,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4187 u63 63) u127 127),Z7594,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1395,(R (R Z5114 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u44 Z2199 44),(R Z6110 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7038 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7235,(R u1 Z99 1)⟩,⟨Z943,(R Z4742 u72 72),Z943,Z943⟩,⟨(R u93 Z1535 93),(R Z5341 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6328 u80 80),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3729,(R Z7400 u80 80),(R Z347 u72 72)⟩,⟨Z1145,(R Z4833 u72 72),Z1145,Z1145⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6504,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,(R Z4030 u72 72),Z7506,Z518⟩,⟨(R u93 Z1292 93),Z4984,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5759,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6901,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4254 u84 84),Z7644,(R Z721 u80 80)⟩,⟨Z1416,Z5163,Z1416,Z1416⟩,⟨(R u44 Z2251 44),Z6148,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7071 u80 80),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3543,(R Z7293 u80 80),(R u68 Z176 68)⟩,⟨Z993,(R (R (R Z4767 u63 63) u72 72) u127 127),Z993,Z993⟩,⟨Z1606,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z374 u4 4),Z3800,(R Z7423 u80 80),(R Z374 u4 4)⟩,⟨Z1180,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1180,Z1180⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z4080,Z7527,Z547⟩,⟨Z1341,Z5036,Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5842 u63 63) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2983 124),(R Z6940 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z778,(R (R Z4366 u63 63) u127 127),Z7688,Z778⟩,⟨(R u124 Z1446 124),Z5213,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),Z6188,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,Z7093,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,Z7165,(R u65 Z24 65)⟩,⟨Z798,Z4604,Z7735,Z798⟩,⟨(R u93 Z1490 93),Z5261,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6248,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z257,Z3620,Z7330,Z257⟩,⟨Z1095,(R (R Z4790 u72 72) u84 84),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5430 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z481,Z3881,(R Z7449 u80 80),Z481⟩,⟨(R u56 Z1205 56),Z4916,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨Z2787,Z6610,Z2787,Z2787⟩⟩,⟨⟨(R u44 Z578 44),Z4148,Z7568,(R u44 Z578 44)⟩,⟨Z1370,(R Z5079 u84 84),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6070,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,Z6987,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7207,(R u1 Z45 1)⟩,⟨Z908,(R (R Z4730 u63 63) u127 127),Z7788,Z908⟩,⟨(R u29 Z1507 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z6298 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z296 u72 72),Z3675,Z7362,(R Z296 u72 72)⟩,⟨Z1132,(R Z4814 u72 72),Z1132,Z1132⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6476,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,(R Z3992 u72 72),Z7489,Z503⟩,⟨(R u56 Z1221 56),Z4955,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1983 39),Z5723,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6680,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z682,Z4212,Z7607,Z682⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3158,Z7049,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3508,Z7242,(R u1 Z103 1)⟩,⟨Z960,(R (R (R Z4750 u63 63) u72 72) u127 127),Z960,Z960⟩,⟨(R u29 Z1555 29),(R Z5350 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6341 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3735,(R Z7405 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1154,(R Z4843 u72 72),Z1154,Z1154⟩,⟨Z1824,(R (R Z5541 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6516,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,(R (R (R Z4045 u63 63) u72 72) u127 127),Z7510,Z533⟩,⟨Z1318,(R (R Z5001 u63 63) u127 127),Z1318,Z1318⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z5773 u63 63) u127 127),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2928 113),Z6912,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z745,(R Z4272 u84 84),Z7649,Z745⟩,⟨Z1424,Z5176,Z1424,Z1424⟩,⟨(R u44 Z2260 44),Z6155,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3319,(R Z7076 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3568,(R Z7301 u80 80),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1000,(R Z4771 u72 72),Z1000,Z1000⟩,⟨(R u64 Z1626 64),(R Z5377 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3847,(R Z7428 u80 80),(R Z378 u4 4)⟩,⟨Z1184,(R Z4874 u72 72),Z1184,Z1184⟩,⟨(R Z1865 u108 108),Z5606,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2749 56),Z6554,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z555,Z4096,Z7534,Z555⟩,⟨Z1345,(R (R Z5050 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),Z6950,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z782,Z4396,Z7693,Z782⟩,⟨(R u124 Z1455 124),(R (R Z5221 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2316 109),Z6198,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,Z7108,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7189 u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4620 u63 63) u127 127),Z7742,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5275,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6258,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z267,Z3637,Z7338,Z267⟩,⟨Z1114,(R (R Z4797 u72 72) u84 84),Z1114,Z1114⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6444,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,(R Z3974 u72 72),(R Z7455 u80 80),Z486⟩,⟨Z1209,Z4931,Z1209,Z1209⟩,⟨Z1963,(R (R Z5679 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z2835 u120 120) u127 127),Z6620,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z593 68),Z4164,Z7574,(R u68 Z593 68)⟩,⟨Z1381,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨(R Z2188 u108 108),Z6080,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3087 124),Z6998,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z7216,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z930 u84 84),(R Z4734 u72 72),Z7809,(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),(R Z5318 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6306 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z300,Z3682,Z7375,Z300⟩,⟨Z1137,(R Z4819 u72 72),Z1137,Z1137⟩,⟨Z1800,(R (R Z5493 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6484,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z507,(R Z4008 u72 72),Z7493,Z507⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4965 u63 63) u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z1999 39),Z5736,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2852 56),Z6694,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z693,Z4226,Z7625,Z693⟩,⟨Z1408,Z5141,Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z6128,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3205 u128 128),Z7057,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3530,Z7251,(R u68 (R u65 Z117 65) 68)⟩,⟨Z982,(R Z4754 u72 72),Z982,Z982⟩,⟨(R u29 Z1567 29),(R Z5354 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6350,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z357,Z3756,(R Z7411 u80 80),Z357⟩,⟨Z1169,(R Z4852 u72 72),Z1169,Z1169⟩,⟨(R u44 Z1832 44),(R (R Z5558 u63 63) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,Z6526,Z2628,Z2628⟩⟩,⟨⟨Z537,Z4050,Z7516,Z537⟩,⟨Z1327,Z5010,Z1327,Z1327⟩,⟨(R u56 Z2046 56),(R (R Z5788 u63 63) u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z750,(R Z4292 u84 84),Z7655,Z750⟩,⟨(R Z1436 u60 60),(R (R Z5192 u63 63) u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6172,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3324,Z7083,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3581,Z7307,Z194⟩,⟨(R Z1010 u4 4),(R Z4775 u72 72),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1654 u128 128),(R Z5385 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),Z6404,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R Z7432 u80 80),(R u65 Z434 65)⟩,⟨Z1192,(R Z4889 u72 72),Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R (R Z5616 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6570,Z2769,Z2769⟩⟩,⟨⟨Z560,(R (R Z4118 u63 63) u127 127),Z7540,Z560⟩,⟨Z1350,Z5059,Z1350,Z1350⟩,⟨(R u44 Z2138 44),Z6036,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2997,Z6959,Z2997,Z2997⟩⟩,⟨⟨Z786,(R (R Z4466 u63 63) u127 127),Z7700,Z786⟩,⟨(R u29 Z1469 29),Z5226,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6212,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,Z7124,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33779 ok33779)
