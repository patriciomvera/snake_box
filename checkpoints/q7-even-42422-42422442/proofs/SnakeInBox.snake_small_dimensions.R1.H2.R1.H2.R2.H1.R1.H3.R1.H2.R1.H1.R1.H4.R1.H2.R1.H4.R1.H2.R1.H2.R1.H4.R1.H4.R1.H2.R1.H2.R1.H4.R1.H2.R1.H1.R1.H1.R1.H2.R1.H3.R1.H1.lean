import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 1116998271978962984) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 138005084799032) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1135043455203901456) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 9371810776238875213870) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 891787498916200456) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405158271937331240) (lf 16644472884) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 104576584825608356753915930) (lf 1117010368754532424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 130852890460196) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551816850382935736334) (lf 94568939520044) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 1116985077168144414) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130538756333289492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17114800369))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 1080956277062631464) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1130533262130511942) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454789) (lf 3277175) (lf 92918464454789) (lf 92918464454789)) (node (lf 8929043885775664726162) (lf 138549069316126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 7896026217641687826484) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177961) (lf 82472901722126) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 117660629778496) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1144030862041153620) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 134151559610406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 7896026205547059920926) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 16845668388) (lf 15906676933) (lf 15906676933)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 9371729694952907980816) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 819749696624312364) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 81372987424776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217674757) (lf 3473791) (lf 42334217674757) (lf 42334217674757)) (node (lf 1098981675319574676) (lf 95669054717996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103366625961301253300994070) (lf 864791190456238134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 738671706507608084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 17046986878) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107765) (lf 13690994764) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 137997836550152) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 108864805060676) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 136350045831198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663)) (lf 3375377))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 9371846788543219826704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 9371900847131911159852) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 107761266884616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 11275624488) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 112161863598126) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 1117002671636152384) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461525) (lf 127553416003606) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 954855490918711336) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 16107044960) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 10403037198) (lf 942147) (lf 942147)) (node (lf 16980484317) (lf 891820483057057848) (lf 16980484317) (lf 16980484317))) (node (node (lf 88859811084653856798556166) (lf 139651063988320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 1116988376374165544) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 16846258284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260709)))) (node (node (node (node (lf 548871) (lf 3211577) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 1116979578670399504) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 8855337967672552390696) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063144) (lf 107762542116932) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 94568603549726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 9371864819434403758126) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 81373255860236) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956877) (lf 13422362691) (lf 9731956877) (lf 9731956877)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1144050658216755272) (lf 2056413) (lf 2056413)) (node (lf 13798732086115580952630) (lf 90165859516452) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 86441664369572064459407374) (lf 878307492130979886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 6715398556030482104350) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181)) (lf 16980582593))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 1116987275251908624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601153092) (lf 1144050656069271592) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930605) (lf 138004279394392) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 64325255864357) (lf 98967321215016) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 9298023803242437673012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 90169483231246) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 1597536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 138551351017536) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1144050659156279382) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 1062940778772758566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 136351656992822) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 7379562407478526738462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130512369127571492) (lf 15369543845) (lf 15369543845)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 1958091) (lf 7379562415175108132908) (lf 1958091) (lf 1958091)) (node (lf 130307497500845) (lf 90169080578056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1117002670965063734) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 108861583835156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84023517546408279781031942) (lf 810737553727979550) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980123837) (lf 139651667968076) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 1044920334828765192) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 127556637229126) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 6641602578033813061672) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (lf 3195157))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763625100) (lf 9371864802941729341456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1974477) (lf 7084369475098456277038) (lf 1974477) (lf 1974477)) (node (lf 13503521126143666995246) (lf 129751499767816) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956875) (lf 13087637548) (lf 9731956875) (lf 9731956875)) (node (lf 855784546461073558) (lf 131953073193006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346977364) (lf 9298077853035035983936) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9298276040563618513108) (lf 1107967979624529942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782145159) (lf 1080956280485314600) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 16644964464) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1130485979774369812) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 130849266401336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 96218610196615) (lf 94567664025616) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 7822230227550390878248) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 16846323828) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 7084306408210998558736) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 918826689403387944) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 1130533261996294212) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9740205152082650513412) (lf 3342703) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 9298122879135705120814) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713644) (lf 9395699724) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1187981) (lf 13691805772) (lf 1187981) (lf 1187981)) (node (lf 1007679) (lf 12214599734) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 8855401037858544992332) (lf 2056415) (lf 2056415)) (node (lf 140204444672231) (lf 891802892078989348) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14966841503) (lf 819754099167117364) (lf 14966841503) (lf 14966841503)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549)) (lf 139654890193088))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 6715398548333900709904) (lf 3154485291) (lf 3154485291)) (node (lf 13758980293) (lf 7379508371979579588652) (lf 13758980293) (lf 13758980293)) (node (lf 110016382146554406048989228) (lf 138005219033176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 112161460944936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 900818887963639860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662515) (lf 108861181181966) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 16107724912) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 117661166649416) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130484879457419272) (lf 16980353229) (lf 16980353229)) (node (lf 9150697582724241866934) (lf 13153894456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078370853) (lf 918839888039215168) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 8855337962174994251806) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 11141341222) (lf 7986815079) (lf 7986815079)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 7527136352371890192400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630351) (lf 1116998272247398444) (lf 1630351) (lf 1630351)) (node (lf 8855504637150434525356) (lf 9002749773083725561864) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774698310208405636) (lf 878297594512916496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633258023) (lf 11543511084) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 1117009268034928694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576181) (lf 7305649325995941199894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 1144021518340046878) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898681516) (lf 16644735060) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 1130537656016338952) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 15838576728) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113757855906) (lf 117660831187030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 774711501327269928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 16845930564) (lf 16577781959) (lf 16577781959)) (lf 3293463))) (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 9298113855443775946768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974417) (lf 819750796135940142) (lf 1974417) (lf 1974417)) (node (lf 16175194343) (lf 882780298319167496) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 13087653934) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220062870) (lf 100067638165556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 9371909865326282195008) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 8707610890496253411364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237129) (lf 783720904101576748) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 17047683198) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 16845537300) (lf 1990887) (lf 1990887)) (node (lf 17114783983) (lf 8707755023276515573828) (lf 17114783983) (lf 17114783983))) (node (node (lf 127004935774343) (lf 105562780467216) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964745) (lf 7084369471799921393704) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915945) (lf 138001863180344) (lf 136904835915945) (lf 136904835915945)) (lf 3309867)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 10920724715757726105608) (lf 1116985076228620304) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328511995280900106) (lf 9298113868637915480104) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726091) (lf 108862053744710) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 3195253) (lf 11342520455) (lf 11342520455)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 9372026949020989390894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 129751768203276) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 14228676692) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 139650191573046) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 9298122900026426048596) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 107763280150566) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1581201) (lf 1080962877555081268) (lf 1581201) (lf 1581201)) (node (lf 1630403) (lf 9371729702649489375262) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130537656955863062) (lf 16443580645) (lf 16443580645)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 7822203192758487072784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 9297969755648862617644) (lf 13758931085) (lf 13758931085)) (node (lf 130307900154029) (lf 76974940848136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 131952670539816) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 9371846808334429126708) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 130851414065166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 2031811) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1130494775062216712) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554793) (lf 15838576696) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274414891845003001860) (lf 1080969474624847936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 1117009266424315934) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 9371810759746200797200) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 954857685445673004) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574827) (lf 747672310840082440) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891447050372) (lf 1135014318145765392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1080963973644025910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028021) (lf 7305658333195195957270) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 131955757547606) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802136) (lf 16845471756) (lf 193520556802136) (lf 193520556802136)) (node (lf 114852565098911132447113276) (lf 134155988795496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 16644333664) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 7084333443002902364200) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 2056280) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 136349106307088) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174882961) (lf 7822284274044454305838) (lf 16174882961) (lf 16174882961)) (node (lf 16175194287) (lf 1098953083654176776) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 116560312827956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007711) (lf 1117004871196311624) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 108862657576996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 7379454321087469649950) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 1107993268392230980) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6715398561535624495238) (lf 117657408552976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 9297978760649094119464) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 16845045816) (lf 136904835899593) (lf 136904835899593)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 139647641436176) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 7822320299542938452008) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 138005219033144) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1144050654458658832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 900815589428756526) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 8560181037701221892104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 149534722342924) (lf 12885450816) (lf 149534722342924) (lf 149534722342924)) (node (lf 1405158271937314856) (lf 138550545711156) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827037) (lf 9298122893429356281928) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390070) (lf 134151425392676) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10551960965571011592206) (lf 810743601377476654) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 9371702681051725103134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (lf 17114800321))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 7084324422609508073488) (lf 92919873962120) (lf 92919873962120)) (node (lf 1663115) (lf 136350716919848) (lf 1663115) (lf 1663115)) (node (lf 68726792478765) (lf 1130537660177088582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11342520453) (lf 3309943) (lf 11342520453) (lf 11342520453)) (node (lf 1482805) (lf 139648580960286) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 819754094670823476) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 7305586271203111387150) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801122323) (lf 786467) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564843) (lf 12885688384) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1117024663211212884) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323415) (lf 135251071254566) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 819742000042917918) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 137999715598372) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 7527082309176361648144) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 8855256905078282829868) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 666607515399782408) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098977826827436180) (lf 98967589650476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 8855301946572114755638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 64328208916533) (lf 91269397528596) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 47832447049751) (lf 17046683715) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1130511267736879112) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 13154058308) (lf 1040507) (lf 1040507))) (node (node (lf 99517145063557) (lf 1144024269602144328) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 1144001175227203614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1130533259983028262) (lf 16040927463) (lf 16040927463)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 8855355968876922372112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 9371909854331165917228) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 108860778528776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81604190059559036492267526) (lf 13087604776) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015642742935) (lf 116559910174766) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 7822338327135587500096) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461493) (lf 135249997512726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 954870334661230632) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 2031712) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980484285) (lf 107758045659192) (lf 16980484285) (lf 16980484285))) (node (node (lf 88859811120682653817520134) (lf 139654621323390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 9371729708147047514152) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 15973179502) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 9371657637358869921808) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 1117002670025539624) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 138001863344196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9740061023700435124228) (lf 3244399) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664227982) (lf 95668115193886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 954858784957300782) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 8855392030659290234956) (lf 1810587) (lf 1810587)) (node (lf 140204444672243) (lf 1062939679261130788) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671546511) (lf 95668451147822) (lf 10671546511) (lf 10671546511)) (node (lf 1581247) (lf 7084333437505344225310) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 85222217941014) (lf 7047258149) (lf 7047258149)) (lf 16980517057))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 9297933711458680799248) (lf 127554691580040) (lf 127554691580040)) (node (lf 12249124496039062568972) (lf 6715398563727063498796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 138004547862616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864341) (lf 100066832859176) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 7527172400960118521908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 91268994875406) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 16107044899) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 139650862661696) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 136355548889184) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363734) (lf 1071947978161717286) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1400995) (lf 136352529563702) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 7527136360068471586846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 137999715860516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 7084369458605781860368) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663119) (lf 7822284272944942678060) (lf 1663119) (lf 1663119)) (node (lf 139104127393965) (lf 7231862342004387381256) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787525) (lf 9664225296) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 9371846809433940754486) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 9932832788) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 1130531058946473992) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 130855172161606) (lf 2056435) (lf 2056435))) (node (node (lf 125905692565637) (lf 116554675683363) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 6715389554328785485864) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1269816) (lf 16577847527) (lf 16577847527)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 7896161305839299887120) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 7379517380278345973806) (lf 1679505) (lf 1679505)) (node (lf 13503584176538450182190) (lf 130851011411976) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96216999387271) (lf 11677319203) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974220161190) (lf 16644423726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549287205854937160) (lf 1117009268706017344) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9298276040563618513076) (lf 91270471270436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026205551422750854) (lf 136352529449000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 138554572243056) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529086) (lf 135247849783352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 7896017203845363302440) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 16510050422) (lf 136905372803303) (lf 136905372803303)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 7379454313390888255504) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 1117004869048827944) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083120300038) (lf 3375473) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7717969971) (lf 109961766567966) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610133) (lf 1080959575597514798) (lf 64327403610133) (lf 64327403610133)) (node (lf 202317723713640) (lf 107761535320076) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1187977) (lf 14227767331) (lf 1187977) (lf 1187977)) (node (lf 417835) (lf 131953610063926) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1117024662674341964) (lf 1826971) (lf 1826971)) (node (lf 140204444672215) (lf 9076689887159191650340) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140077751713934) (lf 864790095440904244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 783713203023888414) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 137998776336406) (lf 7852564517) (lf 7852564517)) (lf 139654890127552))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 3020251147) (lf 7084333429808762830864) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871749) (lf 7822230229749414133804) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1130537662458789992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025198314593337364) (lf 116559507521576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 9530179598) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 2031651) (lf 14295408773) (lf 14295408773)) (node (lf 2056347) (lf 13422559304) (lf 2056347) (lf 2056347)) (node (lf 138553297895628) (lf 1130485978969063432) (lf 138553297895628) (lf 138553297895628)) (node (lf 9372063017957162926262) (lf 13288128568) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29140078338053) (lf 918841539252813888) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853765) (lf 1117002669354450974) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 16845684774) (lf 7047274567) (lf 7047274567)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3211609) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 8855301925681393827856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1958111) (lf 9371810775139363586092) (lf 1958111) (lf 1958111)) (node (lf 9298240007368015970476) (lf 91268592222216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918813498284261508) (lf 810737552788455440) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258007) (lf 131952938975276) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 8855401025763917086774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 134706483601589) (lf 738672808166719510) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282224791) (lf 774711505823563816) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1130538755527983112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347516) (lf 15972810840) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 136353804738646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 1116987276862521384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 13288824902) (lf 16577781927) (lf 16577781927)) (lf 3326231))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 9371900831738748370960) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174915785) (lf 1116992774823395374) (lf 16174915785) (lf 16174915785)) (node (lf 132507192058031) (lf 891787497708126216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 105565196386356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1135012667535917120) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 9002758795676143108132) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220745) (lf 878297596391964716) (lf 1220745) (lf 1220745)) (node (lf 12819292319) (lf 139654889193596) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 85222083723284) (lf 1892547) (lf 1892547)) (node (lf 17114783967) (lf 9002902928456405270596) (lf 17114783967) (lf 17114783967))) (node (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 108862053597240) (lf 128108608430249) (lf 128108608430249)) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 9297915697060171284496) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 963862685677174824) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 138001997561926) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3277173) (lf 13490004103) (lf 13490004103)) (node (lf 12282388627) (lf 10603986974) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1135043457217167406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 130851279847436) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 14362001443) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 109964048269376) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 9371909876321398472788) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 108862791794726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12886196368) (lf 136351522775092) (lf 12886196368) (lf 12886196368)) (node (lf 1663171) (lf 7084360459103108497438) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130538756467507222) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 8855220860888101011472) (lf 11745468587) (lf 11745468587)) (node (lf 15906611405) (lf 9371756731943835041836) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 78074452492296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 16644374568) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 136351522226228) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 139651399532616) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 10402988040) (lf 6510338079) (lf 6510338079)) (node (lf 16712130793) (lf 15972810808) (lf 16712130793) (lf 16712130793))) (node (node (lf 88255274414894044026257412) (lf 136352328081472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 9371900839435329765406) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 7896107262643771342864) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 8855392013067104190508) (lf 13624729743) (lf 13624729743)) (node (lf 62129856929839) (lf 8707610875103090622472) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 136351656443958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 10066788374) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 900812295390167080) (lf 14429905047) (lf 14429905047)) (node (lf 8523358271) (lf 16644751446) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 85221546852364) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 135255768875116) (lf 16980549869) (lf 16980549869))) (node (node (lf 30239724216359) (lf 16644595808) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 7379481348182792060968) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139051561) (lf 15570526312) (lf 57731139051561) (lf 57731139051561)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1117024658647810064) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955087179920) (lf 7896071250339426730030) (lf 131955087179920) (lf 131955087179920)) (node (lf 17114718443) (lf 7305793433487435923464) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 12214362166) (lf 11745353871) (lf 11745353871)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 9298077857433082495048) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 11006574628) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 7822176178857304195102) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 137998642118676) (lf 1925283) (lf 1925283)) (node (lf 17114833145) (lf 1044943972181147718) (lf 17114833145) (lf 17114833145))) (node (node (lf 8486322024707362447522) (lf 9664462864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 7379562412976084877352) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899561) (lf 127553751547960) (lf 136904835899561) (lf 136904835899561)) (lf 3359023))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 6420178585559972954128) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 7896107275837910876200) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 891820488761327684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 22541129293831) (lf 3195245) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260774) (lf 9372080975723843518480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 9371846805035894243374) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 8707754990291166740488) (lf 16040911023) (lf 16040911023))) (node (node (lf 149534722342920) (lf 13087801408) (lf 149534722342920) (lf 149534722342920)) (node (lf 516157) (lf 139650057355316) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1144024264971386952) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386258998) (lf 135250937036836) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10551960982613777399830) (lf 864786790262095907) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 6420241643651337650206) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437)) (lf 17114734785))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 127554691580068) (lf 7527046280379342618640) (lf 127554691580068) (lf 127554691580068)) (node (lf 1679437) (lf 1144006672785342504) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 1130538759688732742) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490004101) (lf 3342711) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412517) (lf 94569274638376) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 7379562419573154644020) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974509) (lf 675618015336906766) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122309) (lf 1335392) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564827) (lf 131954281152576) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1135043459767304276) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323383) (lf 882796790993584166) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 1116992773749653534) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1130511269615927332) (lf 16443547845) (lf 16443547845)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 8855247882485865283600) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 1116992774689177644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 6124994647185017716744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 100067101294636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 9298023804341949300790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936101522781798484) (lf 747678905762365460) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256632915856606773254) (lf 17047249022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 16644669516) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1130512367248523272) (lf 17114587351) (lf 17114587351)) (node (lf 1007723) (lf 127556503011396) (lf 1007723) (lf 1007723))) (node (node (lf 125906229469349) (lf 112163273048140) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 1117024659587334174) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375)) (lf 3457297))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 1117004867438215184) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 1080958476085887020) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438291503) (lf 9127526408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448974183116652550) (lf 11544059948) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505322663) (lf 117659421818926) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565960) (lf 918839883542921280) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664330421) (lf 891795194289520662) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 963862690173468712) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 16912449632) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130512367651176462) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 108857557303352) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 6715425583125804515368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 16846274670) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 6420223621556246741008) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 9298059825442386935848) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1044942876092203076) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 9371900848231422787630) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 8707601870102859120652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 13691543628) (lf 9731940489) (lf 9731940489)) (node (lf 516139) (lf 116560447045686) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9298113888429124780108) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 1098968476816965668) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095703) (lf 107214061436974) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 7379481342685233922078) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 137998776074262) (lf 7852630117) (lf 7852630117)) (lf 16712081601))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 127554691563656) (lf 9371720687753653223440) (lf 127554691563656) (lf 127554691563656)) (node (lf 12249124504285601153036) (lf 783720899605282860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792429613) (lf 138004682096728) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490266249) (lf 3375485) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 7822320306140008218676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 9529917454) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 16107462768) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 112163608428616) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 139654620758112) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363702) (lf 1098969576328593446) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1466531) (lf 1144014371850010678) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1116998271307874334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1130537657895387172) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 7896026197850478526480) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827015) (lf 7896071249239915102252) (lf 1827015) (lf 1827015)) (node (lf 9298240007368016167116) (lf 738665111585325064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552868493) (lf 13087408144) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 918834385984782390) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 135249863294996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 963877533244899358) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 14227865684) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 135253218738246) (lf 2056427) (lf 2056427))) (node (node (lf 125906229436549) (lf 116561319559252) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664485213765386246) (lf 7084324435803647606824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 2056248) (lf 16040911047) (lf 16040911047)) (lf 3162391))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 8855391997673941401616) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974473) (lf 7822239238048180518958) (lf 1974473) (lf 1974473)) (node (lf 16175194347) (lf 134149546344456) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 11678277678) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220161174) (lf 138550143057966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054346977352) (lf 8855401031261475225664) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9298276040563618382004) (lf 7231871364596804927524) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237141) (lf 1134999476013858856) (lf 1237141) (lf 1237141)) (node (lf 12953575583) (lf 139654083887216) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 891820484265033796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 98965710602256) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 810740298346299432) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 16846340214) (lf 132506789404841) (lf 132506789404841)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 7527028265980833103888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 7896161319033439420456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 1130537660042870852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9740205152083120300036) (lf 3457393) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282405043) (lf 112160789856286) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 136351119573038) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317723697256) (lf 9395961868) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 16644489270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 9298239989218691383372) (lf 1728715) (lf 1728715)) (node (lf 140204444672183) (lf 1107975676206186532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302673) (lf 954862087988478004) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 8855220868584682405918) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549)) (lf 139654621692096))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 7181017131) (lf 7379481334988652527632) (lf 7181017131) (lf 7181017131)) (node (lf 14832738501) (lf 810742497369554988) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639757) (lf 1130538761970434152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 117659019165736) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1117002670830846004) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 127552879132686) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 2031779) (lf 14295670933) (lf 14295670933)) (node (lf 9224227824150015983770) (lf 131954818023496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 720952) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 55528894341157) (lf 954868685058244672) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 7822338308443889827870) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 91269867438118) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 1116998270368350224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1826959) (lf 1117002670293975084) (lf 1826959) (lf 1826959)) (node (lf 9298240007367613317292) (lf 7231871349203642138632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046280383705464964) (lf 878307490117713936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 16644407340) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1117010367546572854) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028069) (lf 9076536757075279380502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429708439) (lf 810740302842593320) (lf 14429708439) (lf 14429708439)) (node (lf 4362592311) (lf 139652204838996) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 738675560435449868) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050675216444) (lf 16375513176) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 131952334995552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 9371720700947792756776) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 16845946950) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 8855401004873196158992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758963857) (lf 9371765740242601426990) (lf 13758963857) (lf 13758963857)) (node (lf 17114734831) (lf 74772696727560) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 9298239982621621616704) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 11006312484) (lf 2023543) (lf 2023543))) (node (node (lf 10067542152) (lf 810742501865848876) (lf 10067542152) (lf 10067542152)) (node (lf 17114325175) (lf 6420223629252828135454) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 137998641856532) (lf 1892515) (lf 1892515)) (node (lf 17114783935) (lf 9076689904751377694788) (lf 17114783935) (lf 17114783935))) (node (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 819747497601056808) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 138001997414456) (lf 136905372803301) (lf 136905372803301)) (lf 3391789)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 9371702673355143708688) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8855401018067335692328) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1044943975603830854) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111943) (lf 3309941) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1144050656471924782) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194345) (lf 134149814779916) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 112163071557696) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1080980466318442580) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 11140792358) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1335331) (lf 1135006073083625524) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 7379508364282998194206) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130494776941264932) (lf 15638241445) (lf 15638241445)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 1116988374763552784) (lf 11611234443) (lf 11611234443)) (node (lf 14832738445) (lf 7084369473998944649260) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 6051198663690790535176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 846776247694688404) (lf 138549740404776) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426780905495) (lf 1144013269855109172) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 6125057704176870785044) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 16845438984) (lf 8523604055) (lf 8523604055)) (node (lf 16712114409) (lf 16375513144) (lf 16712114409) (lf 16712114409))) (node (node (lf 99517413531813) (lf 1135012670153392192) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 1117010365935960094) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 137999850078246) (lf 7986798663) (lf 7986798663)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 8855337954478412857360) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 1117009267363840044) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574823) (lf 9002758780282980319240) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1144014369366736950) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205941) (lf 108861718052886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100615985488019) (lf 900827139132686376) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 138552827412566) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 85221547114508) (lf 942183) (lf 942183)) (node (lf 16980549853) (lf 134156391448686) (lf 16980549853) (lf 16980549853))) (node (node (lf 88858040197222780681601030) (lf 138551552344160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 7822203205952626606120) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 16846225512) (lf 62129453998121) (lf 62129453998121)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 9298239956233342550032) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 864786792409727022) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 882780299661443080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6420178585566483398790) (lf 13087719478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511056563710617616424) (lf 12080382004) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 680011) (lf 7896161336625625464904) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 127554355527716) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 756691605259616286) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (lf 17114833137)) (node (node (lf 8486285992611741450374) (lf 131951059927056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098123534404) (lf 7896071247040891846696) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108474212521) (lf 138004279394360) (lf 128108474212521) (lf 128108474212521)) (lf 3408175))))) (node (node (node (node (node (lf 286727) (lf 3178809) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 8855148803294062952464) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 900812290893873192) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1130512371275055172) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 40133315338247) (lf 3244397) (lf 40133315338247) (lf 40133315338247)) (node (lf 1071952929991475342) (lf 92369580261406) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 918829987938271278) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 1044909887320686600) (lf 17114718383) (lf 17114718383))) (node (node (lf 149534722326536) (lf 13423108168) (lf 149534722326536) (lf 149534722326536)) (node (lf 499755) (lf 105565330604086) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1135043458961997896) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 882795691481956388) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399822) (lf 864786796906020910) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 7527046288075924013086) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 10403102742) (lf 7852597349) (lf 7852597349)) (lf 16980582641))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 8855211853688846254096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 1135043456814514216) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 127553751547992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638464533) (lf 95668786282536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 864790090944610356) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1974505) (lf 9076473702282449567758) (lf 1974505) (lf 1974505))) (node (node (lf 1243039678052057092) (lf 786499) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056383) (lf 16644571200) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1144050659022061652) (lf 8389402717) (lf 8389402717)) (node (lf 140204310192311) (lf 91265371144230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 100066497658934) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 9371765731446508404766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1116991673298485264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663175) (lf 9297978762848117375020) (lf 1663175) (lf 1663175)) (node (lf 139104127590573) (lf 7305586267904576503816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 10939531331) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675319459988) (lf 105564659515436) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724904574675183108148) (lf 9932570644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044238822162438) (lf 774708756708950046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 137997836812296) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 13288276038) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 963886879429279828) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1144050655398182942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (lf 3522833))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679561) (lf 1135001672419639340) (lf 1679561) (lf 1679561)) (node (lf 13503584177088541573222) (lf 127552476479496) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96216999387275) (lf 11543273516) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 11677728814) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 1117004870659440704) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134705544077493) (lf 82469278122006) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 963877533915988008) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 17046683744) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1130533258372415502) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 1107994367903711288) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 92368640737296) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 16375832692) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 6715371526736136437776) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 9371846801737359360040) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579047833768) (lf 1130531062973005892) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 963865984212058158) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 91268860657676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731940489) (lf 13690830915) (lf 9731940489) (lf 9731940489)) (node (lf 516123) (lf 117659958689846) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 9371900864724097204300) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 7305793448880598712356) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 7822203200455068467230) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1130511268676403222) (lf 7315693605) (lf 7315693605)) (lf 139654890193136))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 6641611572038928285712) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 7084360466799689891884) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792233005) (lf 138005084799064) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93089501971846011145191444) (lf 109962437656616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 7896107282434980642868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 107761669537806) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 1130480481410842632) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968232630) (lf 7305793449980110340134) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351717) (lf 1144021519950659638) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9298023791147809767454) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1130538757407031332) (lf 7449944167) (lf 7449944167)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 8855256889685120040976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1958087) (lf 864785692898099244) (lf 1958087) (lf 1958087)) (node (lf 9298240007368016167084) (lf 8707601867903835865096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 774708755769425936) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 117659287601196) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 8855355989767643299894) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 90170020102166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 107212987695134) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 131955623329876) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1130534357481406472) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 15570108504) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 117658683703382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 7895981175048344272936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 13154607172) (lf 16040911015) (lf 16040911015)) (lf 3277079))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1117009265484791824) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646737) (lf 7896026214343152943150) (lf 1646737) (lf 1646737)) (node (lf 132507192090799) (lf 135249057988616) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 11677491246) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107986125593821334) (lf 139649654702126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346960968) (lf 9298122889031309770816) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9150688575524852891828) (lf 747687704002871332) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10134659209) (lf 1144021519011135528) (lf 10134659209) (lf 10134659209)) (node (lf 17114341567) (lf 16913465468) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 10403086356) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 8560181070686570725444) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 1116991674909098024) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 107762541953080) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 8855193839290336739344) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 954855486422417448) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 12148170899) (lf 116558836432926) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1144009971320225838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 127552744914956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1117010369559838804) (lf 2056403) (lf 2056403)) (node (lf 136905775440087) (lf 11140530214) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1581215) (lf 98966986031156) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 1116988375703076894) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1130533258909286422) (lf 15906709733) (lf 15906709733)) (lf 138555110064320))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 7527055287578597376016) (lf 7181033515) (lf 7181033515)) (node (lf 15906480325) (lf 8855247897879028072492) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 11275075624) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 9298059832039456702516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 129751902421006) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 2031683) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 16644636744) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 747682759421771784) (lf 6510338135) (lf 6510338135)) (node (lf 16712130805) (lf 15570108472) (lf 16712130805) (lf 16712130805))) (node (node (lf 88255274378863047984037892) (lf 105564055797824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 8855392005370522796062) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 137999849816102) (lf 7986864231) (lf 7986864231)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 9298023783451228373008) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958031) (lf 7896161321232462676012) (lf 1958031) (lf 1958031)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 136350381768720) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 138550008840236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 9371909859828724056118) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028053) (lf 91269531746326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 14362083414) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818520) (lf 10403020812) (lf 193520556818520) (lf 193520556818520)) (node (lf 14020088513050138345532) (lf 16509747288) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 131954482479200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 6715398561528040243240) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1269848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1117010364996435984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174915729) (lf 7527136368864564609070) (lf 16174915729) (lf 16174915729)) (node (lf 140203907735727) (lf 1062924286098341896) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480967) (lf 13087703092) (lf 10671480967) (lf 10671480967)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 8855355999663247949896) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 107763145932836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 6715371534432717832222) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1130511268542185492) (lf 1990891) (lf 1990891)) (node (lf 17114718399) (lf 1044942872669519940) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338427527) (lf 116557896908816) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166948361) (lf 1116992774420742184) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 10402594872) (lf 132506789388457) (lf 132506789388457)) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 6641602564839673528336) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 1117010366607048744) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130531063107223622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (node (lf 16308920467) (lf 16644292638) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 7379517383576880857140) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974511) (lf 81373390077966) (lf 1974511) (lf 1974511))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 116561118134336) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 136353669709908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 127554489745446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 810734800788160542) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 11007123492) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 9297942718657935556624) (lf 15772000427) (lf 15772000427)) (node (lf 15906480269) (lf 7822239236948668891180) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 6124985639985762959368) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675319574692) (lf 139649252048936) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151174) (lf 7527136373262611120182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300533) (lf 90169885884436) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47830836371475) (lf 16913031292) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 85221278416904) (lf 6376054815) (lf 6376054815)) (node (lf 136905708437736) (lf 16509747256) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95119098552453) (lf 1135014321366990912) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 9371909846634584522782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 1117002668414926864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 9298113870836938735660) (lf 14966907023) (lf 14966907023)) (node (lf 62129856897071) (lf 9127264264) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17043571204107) (lf 13087522846) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968418983) (lf 105564793733166) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 1135043457754038326) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641074869) (lf 10067050518) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 918826693899681832) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 139652339056726) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 137998105247756) (lf 843843) (lf 843843)) (node (lf 16980549821) (lf 135256305746036) (lf 16980549821) (lf 16980549821))) (node (node (lf 88859811120685952419553314) (lf 139648916504672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503909063) (lf 783718700582027304) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 15838961772) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 9372026932528314974224) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 8855301942174068244526) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 1405154423445291048) (lf 131953475846196) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1007691) (lf 963880277863219272) (lf 1007691) (lf 1007691)) (node (lf 69826975031351) (lf 129753378816036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8855193846986918133790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1130537656821645332) (lf 1990819) (lf 1990819)) (lf 17114833089)) (node (node (lf 8486322021408760414342) (lf 16644177936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534344) (lf 864783493874843688) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803273) (lf 138004547862584) (lf 136905372803273) (lf 136905372803273)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p34971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3e1c883ce8fc31f8444dc88d1135413614a8334a09706a42e78580a0933e443d9504780da40823efc08f0fbe411645587b4a0870e441e79041811e40fe41788a90f6540f611d8282a07738041538d7ea073011c1e246b38b021d2c359851ea06f170c30448af86ae0e023d4c8af0f5221842a95035867a1d4a819c5270ea10ea61c783a8a0630e441e5502f915220ba816c2cd17e540ae0cf81b68ea71d043a947518e821d42814c74106821d4a813c74b0d5e147a812c2a70b1600ec0dc50238b120fd42f248078342019c16581e10fcf0bfc3f388a9100d408611d80b701f9036e0aa85470325035e06b801101b5407e809855290ab0d5c42a501d8dc21b3c2c0501b868618bc3ab5019867a149c80bc537202b1554809c385085f2194433881e885710ac279842ea023148c271854ea01b1d1c29786d70ec9400602883c09fab15543b78f4b9f02217a764c3790ef13ac62cd83be874f167410e860a84ff162c0db42798e4e1e52003cfd5074e017402f80071e35049e24e84a10a3d001e1d3805f00b23ac402f83a71baa374c003805701fe062c043827905c60b74093833484f337546e9805701fe062c043816b0042046c07e827f2001049e07f8f4a810f02dc13c80fc800f12cc1d38085010e03fc02f816d02b63b247a381271e8240341408279089611540798006a00716643044ffb801200047fd4ffd853a0cd27e0c6df0e7d3ae61cc84070b8e0f92757c29505d50e9e1d38fc090ab0cf41c247cb9fae20223cfc79f10aa13aa3bcc7490ef10e9e2ea8399074e021404380ff00b2020c02b84511ac635843e58eaf08020f94223844d0992147c21a90031fea056c5f9822d0c0233223e5c059010e02142ea839900ae1f2c1f2816d1d711f2e1ea816d0f95202e446880a874f0e9c7eac05b00be01647ea43a79ffa017402f83a71e35402e1cb900aa01f0e5c0d380530051402615b82b906690e9e7fe83a7059203fc02f805920123ac4806c1a900ae08042e9818b01fa1154008802102d6134423f8f410ae61594805c3c708ce0f12804cffd00be0164758805f1ffa37546e983a71e820a0413f827903160b24042808701fe015c225845501e6001c0b5811b20030cd47a5c38d0335001e799816d1d920e5c7a58dd51ba606a402b814f0052014c77c82a7000e3d24206859b0b92400428f848508fe16041df84370c3d400620686a72005001e00380010b5e162c8004ffd9ffa3f0602e80591f81401e296851e9f7700140008fba913b0d140cd47a38f4622727fec0ff074e3ff2802c1550335400e21a847aa00317940dc8fff9fae21e27fec2c900ae06a42ea81ff0732016404184511d5e358c6b0840107ca111c22684c90a3e10d423d8ff50d4e08b27fac5a900a60f0a093c491000a00040934fbb82523eec2754fd791561f7a7e0c4511d551f9608b8334874f0b241d347a78f4e1f9274fc42508f502ee0be80ba8f9303fc0cd43a780b6017c02c8fd502da0214043805d00be016402b8009000a00041d387cb1d623c6c7998ec91e8e115c0d484911e961f247a485c903fe087477c8595054e3f5c1d547c9801200043e447cb810e03fc02e805900ae0e642288eab1d663a7c2ea849107ca12cc7e08425084e11ec75b8ff50d463ad21d3c16d010a021c02f80591d721f2c1d34eb980120004228844f080e3acc74f8eb51d7212443e4c5890b5e1f227fdc5890f9317947dc83aa824f13ac42988ab0f92049a7fcc87d1fef223442a47cb817e1f2a7fac589001200047df83aa874f002400280011d920e9c7a34fef837e00a27f2c4511fdd1f567f287d49fe7195c14447b18faa1ec476ec85f0aa91f2e1cf805b00ba017c0418057000e00140008edd1e3605b40d48ec9082a3d1c2e4849103fe049c10e87cb1df21e7c2ca87e1036d3f5676e84511d410e9e24881271faa0e9a7f8c52716713fbe22782889fdb1d2410085cf0ba61de27f5c5d303fd3fa60d482009fcf03ec1444fe59176217a7f1c12d026600a27f0c4511ba53f7e11d82889f9714b4254431189ee13cc18883051f953f7642785549fb7065c5514fd9835217541004fd782523f564148fd3911a1f2a443c89f110d3f4635686e89f7b3ef42734fbb9f761f227e7c8ab104d3f362ea81fe909322ec42447f591621fd27e5c5550eae213e7c48860909b219c42747ab8f5621327e4caa3032e2caa7e3c82b10ba1f8a7e2c53108893f0e1a38fa89f83002400083a71f7f13ac7dec8271f7722ac4294fb9904e22ac43c4fb783623bf27dac8b90d213ece11d82848c2308ec32481c104c1183e30785650c2122e645c88bb1125225609b83b909611eb63d688949f633e044564faf85e63eb6194828c9f5706ac0d683349f5308ec1324fa78e8e0d3c32587649f4b3e5c1c04fa3837a0d2c12f4fa19032200645888009f3f0e6c1ce851e898711f42614f9d852a3e627cdc33d16713e6611d834b06693e5e7c488189f2b0d2c1324c6b86ae0d546354f938b4a0f127c8c8a90fcd3e3e1c4838690d72314410c3810f5f1ebc410479b8f3621ac2b147ff912e1ffa3fdc8bb0ff53e3623f84aa9f17070c1144f89916222ba7c3c8171f0b22ec3ea4f8391861f6e43387da9f0322ec45c4f7f869609827bec385071322e445d8816870f0e2418283868ab305dc29d83590309155e2ac84f10aad) (ReplayFast.packedGroup 6 0xf420f0c1a103c1077e0d081de8ed71d0c3b5476d8e861db23b4c7430ed11d563a0875487a70e441e947578e821d5a3b7c7430edd216e1fa911290471cdc85a47c790461f1a40ac86710c91e9640a87a48f7720543dd47f190ba1fc23d0c85d0f4120de42e88368fa321743e84615912e1852421c897108520ee44b883a8fdf225c3f747c5912e1f12407c8b1101d1e76458879c908322c4420450191761402401c8bb1005216644688a08833227c20c479991521e6230ac8830c29158e43a8562907f21cc2b1483d90e2158a408c86f0ac5140642c8500901f216c2804419907a10623f8c83f08310c5640883148f3b203c18a42398fe208e2006c79d00191e663cc800c8f431e8400647a58f4a003288dc5770c9d42c603590b0a17f0fc485f5077834e41da82bc74b20ad06de2c781b6a09f01ac82740db82f2036a812c213204940061cb90009d630e5c75843a78b920e9a043c077010d047e0bd811e8d731d2c35c42478356091a0fec1a903f907ee0d481fa83af069c0eb41d5834e07520e8c1a703a1074e0d381d283f306a40fc43c1872e0f021e3c397078d187e3a6861e87cb0e641f242a1835a0a82245c39d0915073e0d381ce832705e40c947658e8e1d921e1c39707850efe1cb83be9fd701ec7f550c98a924322455c5d111553f6603f8fd89feb0e5c7fa4fa78a623e9a84fc4390785307e194832305d50f2e2d98391213e0f2a60ecc1f183a1e345fe5119829600a2887c3f5221d09a63ca86d70f25098e131831b04d1445e02383990b4a13641e184a1093a43ca88ac68d0bbd42461fa9090a22700f484850cd8b4243327cec3711f391fb640a87eca1bf083486f51038b96440a764c5451d91444630b8580a21f00f48118fb921213fae0d482e71fd5443628a84da8fa71f4c0a3510b90c2211e4588846a1230e3c2c49090a21305fc0cd50f9872243e2251c1190a3d127e251849e87570e3c1d541e38342078a86fc1a10b6a437a883c2c90e0d44161a68334a2071dc4395420180f606a41738200a16b167c85a51018b660f3a87fc58720f543f60178090a1f703cc01450f9896e0f4284dc5b3213543de30c851ea1931a1c76444cd899a432222fc45f0a3d22ae1cc807d099e0f92436c6690ac62224455886c8fd3019c3f450f58a5a12aa452c15b05dd16fe105805d0b7e22927eac5391fa922164558884a1e7106c28f50f18b22125436350ef84160b343f380948f7b22a43de488b913e222a406c8bb101a0c52876c5fb0b0104a6248803d0251431e356872a906720cc86350e5896e4392875c6ab105520be017882ea1cb0e4487250e9869a0af2872c20b0b82439416590b09f9b06a47e648a5812a1aac38388a50fd912c638d82ee895b12b428284b0a1b301ac86c47d38fa6205442b50e78e36135a1e2c3970789439685283d0906703943df8832a1c7145428784d0a1c30ca414147cd91521f3286fc2cb03c5437628a84d0a19b0e5c02690cc905720dc4158706a1b709ac33450d9a15a429404ac1a10129209e41384911156214c27750d78c2618c286ac115028d434e241851ea1a315cc2ba8028a14b429441b50cf8732165c0268403219b110c1e150cb80b60242864c4c70a3d429e2a1851e905f413c853882ea18f16e41e750c58092034a861c8ab104e425a860c70b0b0142fe02f90aca17b0b7c1728334a177100c30548a5902a229285cc8ab10da158a415c85d114507fe0d481fe8d8b00cc24790970d8a1e8e3d1882aa16f171c201859b0c19414e0d0805d012b16fc82940938126000404a50b58d5a1d6c374504584860cd2384d045104d1c16384855d0e0942ce0199096a16306842e081e2a15f0e440d085c103c60f4416484b30e6142b61c885bd096a0f42855c05102e9220644087eca15340e404850a791521ecc04850a590ba1faa830c5cb0ee24184851c5770d1142862c285e4a13f42642f2509d8bca426e1e79099a05e21da84bc38f0b22123c1d550398f76205441c83ce879b0e441e644d98732101481c44d789ae143426c509588fe1352849c6ad0b4a1602848c49107553e4e1cb8f92a11f00cc048508d8092416a440c81511021782845c5bd097a0f423dcd07b00be21fc04882f190ba1ee2177c2ef06420bc2812c19f2049422637482990ca91efe44f87bea10f068410581e1209202423f4c1a1022a0b2c0f181470fd21f3e44687ce858f070c09b82c3858e0c64161508582ee1d0c29c83670eda3e0c0c250838a860f542684fcd80fe3f32840c1550a8e1352654c40d0b36181a617d08119520d0c6175081867a0ce419d8c388de7069c02581ce8ddb0d6429d901e8cab1bcc2b486ec8ca719542b38652a0ff1d0429580bf203618bc129907d91661fde44b87f68ff3208c3fc507b8b66179283cc23104e941de2d481d6893f127c28f5075816a0342839c6ad0dd541c61b882e8a0df1594836c5670d1141ae454882f079d06de0cf8037049a06da834c6ad20c1419e05a80fc81ab02d406a47338e921d1c3c8472f8e5e15c43995065835208062e98200a0c70dac7ef4813862a208c40948a7917e20164538804a0c3172c3b8872ca0bf0984134823d01a54176396872b05ce134a82dc0b501a541660be80d2a0af120435c48999156226282ac1ab047a00a2821c05f2085414e16681e2a0a300742c0504f8b82)) (q (ReplayFast.packedGroup 6 0x5ec0be81d3034e15ac014497d86b20e0a4bdc17b02fa25ec4be8028a0870fb48214973821603f24b8c17b02fa25cc4b88028a46707b4115479f896a1e7c856523183ce08aa917c13502e9297e2718a5ea45b28e42718a34a4570e741cc84d2a45316842cf84a6a44f149c8e2481b8a8e1c6c0b384d4900b201440d5225826e1b7c256522384820a22910c6d10dc61602678c5370a7233c290fc5710aca1bba90ec55702061f1e3e38868a437145428784d4a433061c12ac7d50aa5094612a830704a1485e7c08f8506ce47ac0c3865701ba1192886c543221a119290ac47f0a860f5484184d324271bd409d908486db0db41bd8794a423106c22251b786360c5c0f491b6a41f176439f520d8b4e075a905c1e9044548260f68222a40f150c1f0846485171a1c143c28b06460a1a902c543029e1352901c7132191219629287a910c948060f382eea3db1c9c8f64189827603740c451ff983e0a1245fc8bf0ed947f61c4876ca3f73cf48cb8ef4a3f31fec13851f78ba607ea8fac231110547ce243811ea3e301dc0fc51ef8cc247aa8f6c15b05d947ae1b385410edd47a621180baa14715c485151e78a561d5a7f9c0dd1fe5479603d81f883a3168c0e851e38462094a8f0c52b10c9477e310876481d3108c07480baa3bb07cc83851db8f4220fa8ecc63d0c6616028ebc35b0ed947561a086c10ea9473606491cca3a708ec076868706f20a228e8ced505dd473e330876ea39b030c01451cb81d605aa8e4c1bd0445471e14a82c0a38b0e047cbcf970ead0b6616c88a7914e1db28e1c135095547062d283c2a37f173c0fd51bd9f021dba8ddc483023d46e61038f1ea36f03ac14151b584be168c0ea51b3837a46bc8d8c75b04c146be0de82bea35b11fc26951ab83b60b5a8d4c0770051469e3308fb4a34b03341324fb59f6a1dba83ed07d049d468e1b3876d1f06061a8d0d0270ddd467e1948260a33b18bc5b5519b86d60a228ccc6ff0ed9213642688c2a32f169c0e851959166210c216519384be08fc3265191809e073a76cc13b0dea0bb272bc1e70505391e2ce81d09c8b040c3e287d880cf3b64033806b00d23912033ced91cae019c7234ed980b6017402f8ed8a07f01741f885c1012240fc1e84fbf892200f47df83aaa31f16748c6c04503a522c620588b0a177166c85d51898b3246228c5c03f22d23f1c84b4119823200a2882c6ef0dd20a548824117822e0a82140c0770501001e0038090a313170c34d873d0c11461e34e860aa12300bc87e8709212143be24a90eea013004405b900903a93b5603b8ed4a30b16d48115149805e0fdc8a451738b5245ca8c1c3350d631ac4150518185e2022a8bfc04f0b4e0aec0ea484b909612fa8bec04d078145ee2d48053078d45e640c8382a2ef00b4821461d8c3a091a8bac5770ace1bba003c007012545ce02983c4a26b09bc89a5171880221ca835d06b0fb9451e2cd840d10e53e4e0288f9290e70134439445f843a451a22dc45b08bd45be0849074a2d30aa48b4516d8b321cf4303516b8b2a0ea2824c5bb005a040482451698b2606e28b3c3ed079d4596206860aa2c704d41605161883a187a8afc29505d94126137808f209207828aec5d503f9456e1e7808da07e02328acc03d054e06e20f1c0670596078a8abc5a703a93ffe01f83eb03723ffc83d5155852a0dc417651538a0613528a8c34b1f513e3609a8f8ca29f053c08f514d8b3a074a853c47f214d452e01f859522920a9c41687a70371452624883aa8f970a9c81287cb060542d62e190b4a28f17242ce914583fe07f40ea8f9d03a5450e2d481d4a283011c20780aea27f16a40e9513da1f212dc3cfc79f106944ee02281cea273150c268513780e6102c05751358b6a083c0f04a7980ba083c87e4a7794ee29e426e8a6e85030a047f6c5cf1fd13b561408fec9da73b4c25b8ed4a267447c81850f980d243e2898c85f0aa544be2a9880f10c144b614a82bca257174c0fe5129853a415a84ec2430b013ee62d9858921393c4e2a581929da33c4c76845df9f72177a893c6df094d44962e185970d2e182275ec4911d79448e2cc85c50e721822890c3750669447e7fb8834a22f42b425a9116a23b16841e35117906a3fdc27650df80ce437a413c82710b5444e78091038d5a1cdc88150ff825e047a877c5910755439677d84b91e0903962a583730325003600680e49e2b011c2cd83c29dab12f478a4ed39da612d476a50b58d36181a80dc21f00e202ba53aca4f028629d23dfd01b1de900363df800c9e2712dc25c8f12a15f087c30545e987860f042d284aa8bcf17a42ad85e69f2712947c9509f9a02050c66448b180e622c2849c1730955422e2a681929b53107c05d4da79b4e36a428f4faf86e23eba843cf85030941fe2118028a0bb0b2439a501b9dfa08347754fed8b9e07f245dc5d507c922c62e383e4915301ac85748a18ba6417244fc405222d1b161fb86c4912f017484347b987e61ee244ac05d21dd223603590e491070d0c83f487583523fb2439c397213d21c61f790fe8b7f0b342df486f872e424a433c391211509fe0cf827e90cb1d0480d485d8a5a22520c0c1770301061e0bb81868eb31d043ac41bb833e06ea0dcc19f03710eb61c783ac831305dc0c4418582ee06120c1c177030507960d081e483bb06840ee43d18722) (ReplayFast.packedGroup 6 0x1e662ca803f0fbe40aa049c217012507760bd817d2081038e0d087bd1f2207840ee80e30abe04f43cc523d8a82061a91ac04f246948ee2c2820f0bc5457603f915ca4731fdc40e51a386fa066a8acc179033540fe2cb860a9c4f1c4c268488d87e2223270ec4b7207d3836003832f0a260c9428c8d571c1a35840808d3b00de01c40398d870506374c6eb84d3096e2e866d88d87064a0cac0bc8dcb05d20b2c5d080e118dd3836289851900da01e403b80751a76374c6d88d871c1a375c26983f1096e2cc2706cdd707ce22346e54e059c0a38741f583f51c3138167028e0d07de382270ece271c3944462b5856d00511aa62d08047081e1aa2713c3e91c4d42be0ad871b05d941060d3804500511b2636486b8a01f15048d14d55806200b46aa496380be410485f47e388ae0a0a362c48f12c516c602f83d0811b185c82540078fc6355c0468ddb1bae372c8578d3b005a085c1fd80070f6a0bc47e78fd710fe16c41cb83991b9e374c2d990228b631b146e78589212e461481185b11bce36c42d685af1bd6167c35681a92222378a362c17b02fa403c3628d9f0052162c0d485e50b6a36c2857c08d1bb642bc0d381a91b62089491c50af811a376c6eb8dcb0fc642bc8ac817b02fa00a41cb83991b9e374c2c4817302e235bc6c384b71f7d456602380450086373c6cf8d6f0426452a857c3f5215e456291cc1a711c208246cf5165872e0e6420a515987ce0fd48a4cdcf21a3168435450af808e373a2d8c5b10bc9410e2c4858b1b9e014c6cf4995838e097a362c05300a2367c8128d6e8d5310dc1e1408d9aae05f40bd808d0d5200a41cb8dcf00720e646e98579075a1f8c2cb832f063a1a8c6eb83e90d8a097c6cf86510b2a10941d4882d0f76265469d88cf1b952656209890a919f017c10880908d8b0e646e983971b9e375c1f480390afa1b142098d3b00be233c39e873b1bce37ac247879e919f017c3048203043a372c6d8889721b21ecc6f58f91205e22a244bc20b01211b161f4860b0c0e0e9c10182211b6234ec035883301211aa66eb8d57034e367c01b831d065e097c2bd808d075a1f8c2cb86c5112e180c328842507ce069c6cf840d080e373c6e985950d5220941d44897834e0c74197825f0af6165c3518651086e373c0d38d9f063a142c195851922da379c2538dcb057e123c15489948d8b069c6cf81a91b6223841028dca8d5306a46d8806b0b82069c6cf817b02f23e4481790f907a2361c259816b0592372c10290b0875b05ec0be90d0811b1f8c6ab832f064a005c00a802b119e373c1d68203112e34ec6eb83f70d52170c2e485c70b8a36c41428dd31bd601748b2808d217d1aa669d8dcf1bae0fdc36286a30b2e182c30484070d52374c30b805f1bc616e41e788311f9e42cc39e8de690670fdc3da87b31f9e40bc85990bf1bce1ce46f546c58d46165c36284670c151b1619783250b8617242e38de31b620a146e9805d22ca251c6b080b104de20ca354c5810c9a1aa43a786c91bce164436248978fc6233c1d682031bae373c0218d6f0a16146424884a90b2e144c28c86a30826182c2e385c51ba637ac26883e9096a33f21d6c8cf1b9e00ac3f18597065e0c746eb88970d2e185c8218d3b008a010c12f8d9f1ade19442ca8491084a0eb441687a722b2372a821c8970b861f8c2cb8015002e185c2c08dd7119e373c0158d5707ee113c6e9800712e7017c1fb87b50f663f3c81790b3215a379c3568dea912f233c6e78dd712e634ec1fb802b0fc6355c197831d0d46225c027825f1b3e165400387b51f9e42cc1d48de7084a1d6c3294897919e373c6eb89731a760fdc6f1802b1aae0cbc192850b0a3235bc02a84a90922001c3da8fcf2292156c559821d1b9636c41428897208609bc6e984511ac125ce6eb88cf1b9e1f8c2cb850b0a32010c6b784a909221a8c20989730b9242ba4b9cde3065e0c946d8828512e635841378ae2a087459482148cf8fc60cbc18e8053008e097c6cf8d3b246e233a8c0c7eb106e0f4a8b2c17d02f203fc08080fd1ac132a61668be4919f011c69d802b1bae103446785c90b8e17146d88dd31bd612d481f48cf80a2142c28c86a3086e32a475886530dae12aa3f1c8cf1bbe355c8c08dcf008e34ec0298d9f00560cbc1928dd722ca0fc41fd8dd31bb611442e38fe51ac2016408087e30406081c0fe8db0a2cb011c69d80531b3e00ac8b292378422372a8b2d165036d46066ab8ddf119e14742858519073e109c2229181049a367c0278d6f1bae12a42488b3ca303142c28e839f088a355c6ef8427063a0cbc1328aca8fc706dc8c087e2a2cb1f8c1788006911f20dc447497b8a7648624b9c17d02f225ca488c5c903f9233e48888ce92e30e64232494782fa05e44a348cf919e0c7419782650a3a05ec192850b02fa05e46ef8d571bc6367c4bd824d088a0e5c01481a9050a36c44b8826f1ac2251e23580fc919f0c7419782650a3a05ec285817d1bbe355c4888d9f049a25ec2228397005206a46d891650406113c0db8dd30fba17040358f9103c205e44a3845708d6358407088cea2cb06a46d885750ada254c1048ddb0d3a45924bdcd9f049a05ec0be897b084e373c1cb8029035215b46d883c3081e103469d8227040e254a488cd571bbe14740bd850b02fa069c8078029088a373c2138910a46b))) (q (q (ReplayFast.packedGroup 6 0x43467fa90cd04bd433e3d78854a1830d9c3b650918276421a846c34d026a1b94160508b83ce41c2835c53d2331414619d837ea09315047c28f81030a0b3c3b6504386ee03ec0c944c78ba2131c1f250398a72154a815c6df09553f1e7e385810e960a647cc4fe1852e35ca7e3c1eb0ce63eca6afd2030f2d35766af8d5d0a3d3a9e0b380e485a33e043b7876b09f60b444064ea585f20e1a72bc54d06f61de40a991d112c537ee29d87430aaa3f5442f86571f0a418c06e81869bef106c7d3864b1f8a098c2d2805320161b940ea4def8aa6378e7a5876c898713742614ddf86e2395a6edc35b234d375e36f91c29b9f054c1b982e89b7f0ca418c81bd04c135ce1428289016a46a26b7c34b233e0afa6adc34b037a467c8d74d579d4e12d47524d5580ee419252dc7b1030d271e366858092e71c44860496386f6422a220c41b086a147a219c4330882147a458c59f01191ee601985890f7122a6084908c8bbf16242ef90b29067102482047998b0a445226cc2c905960b3c7558ebb0ba607fa205c8b10a86102c2cd84d91e2a14b423f90f28d2f14b420d90a68887172410f901b08ee182a0f1d0f9214a078a02bc17b02fa015a1d4c2ad0371036621b864c811f01d40b5402b805634ec6b9924f1bbe03641f383a9000e416434b8443011d0ea604d80d99bbe144c28c8799000e3834039806f09a603646e98d871bae0ea425b8a5a87531aa470240d98f32001c6ef80d900e60ea23ccd24f2496377a351c17109a91a5e0be825d01a1023e6cf8dcf007e023a28ec03f0b2a40aa1d4c51d0a2601b423243258c86034a13fc07701f9078600f905081b3007400f8597065e0c9430b86970b861604305860701b21a2422b81e90505036619585190e1645b435c408f938e377c0be80d301a21094124825d1b3e16541d48fc7205500ae6ef827f03c2374c3cc805f0056165c4e3817d0d4635546e780d91bae00cc6e9805f0a2614640038e0d011e258c3d9883312e637ac7c8902f0b8a22a43048db103da01ec26987309aab1034868479987ce0fb48a441e184fe377c0f08dd707ee37bc6e741e19bae1e6403c8d61073209fc3de8db100ba271c0f08d572092113c6f141e18f320e6413f87bd00f236c402e802b0b8e377c4e38d55219e02446e787b50f663f3c7c8909703c2379c6f1869707b245b23ccc39904fe1ef46d8805d0056271c6ef817b02fa001c0148d55219e069c6e78d9f0b2a1e6404887b51f9e3f5c8b5902b084a356a13fc00f000e01346e7827f0f330fdc6eb427f801e001c0248d6f0096367c0268dcf138e372c8a58dd681271934067864e8057377c049802b07ce43346df402b8056376a02bc1a7009600a2015c0930056015c6ef8dcf0b4245c202bc093138e377c0be827f001e015c06cc43f2492036407f824904ba1e6213fcdf700560e6404989c71b6201746fd804904fe35ba6fdcddf087e271c0bd817d249200a406c80ff034e09243ccc7991b3d37de0158093089e0e643de804b01060cbc1928df7051208b48ae4df787923f8213fd0911bad00ae04989c71bbe05f46e9805f0056355404787b505e23f5c43f827f087e0364821907a84ff271c6ef824904ba09fc6cf4d5582fa3552015c05f1bbe05f407f8df7005600cc06984431b9d37de07f8ddf249203fc2d989c71bbe012c6cf843f01ae0924835827e9ab7092406c4d55805600cc0188dcf1b3e110c12e80d8812735546e9800700ae38344e38ddb07e616cc8bb85b307e640e40498d5a9be716241d44db58c2e1dc434c86889aab001c03f8db500f2003c4e38ddf089e37bc6aa8db09bdf10048684d559bc6355400380571c1a07843f582f1011e36fe6ed83f91b9d07862dd81e104de35826dac00700f201fc02b89c71bbe113c6c58de31b9e36c46b08ddb1aae0fe48244d8b880234da6a4cfdd0ead34de21b8ff4938f377c69b89c71a7534de69b8d3f9bb6085c6e54d37840634fc69b873b224934de6f189c7040634dc5268d3b000e352403f8dd31b160f9c35183a69b1716e44e382031a6e293469d8d57005a001c02b8e0d22b534fe69f89c7040634dc5268d3b000e01ec6a44d3f9a7e271c69d85c91a9134fe10185971a6e2934003800f03aa007c4e38d3b034e0cbc192832b0a320bb469f8d4900ee07ec14486170b021b3435c4d499b62082c6e54d3f8656146469b8203149a001c007914d0b2e007c4e381a70c1218cc2c086b922fe05d2526c04b149934de4e38d3b246e367a67ecdb11b3e081c69d4ba19742352469b820d1a7d1e8e3d190f097432e846fd820f1b692e8610b820b1b7d29362d1825d03a5271e0b88173249a104c101924f138e35cc80d80af00da01cc6d88d870a261464269832b064a0ba419782cb0506375c6e98d61096e2e8452649c7938e33f46b9c10d012e001a4e3cdf71ae6362c0bd85130a1614640be8411081612a46f784d31be6124425b89c9138e026c0144cfd9b1637dc2898519015e01cc2698df3096e1aa46fb8d730a1614642548def09220fa467e524da49a493e0078041000d49366ed924d1b6208346e5524d80e2001c925c10d249310fc82c511182f605f4888524782f605f42bc857b005149162e292438d4e1822920c04d0872416291fc32f063a05f406980d700960982820c10f0fbf010405747bd82f605f40d4807f0051) (ReplayFast.packedGroup 6 0x9de3ff82769a3b0dd414a834b0e921d3c0bc8dcf02a64bcc7d5833503b2173c4b18657047a347406e80f7037a0af48ea812b026226340144c658f924b8c632837b0a9a0a041a581790e923eac97d92c925fb04ac098929512524aaa964d281067a0e1440c8f8925914bee3a7879698cb0dec2a6874f24d645943cb873b0e6e4bec935874f18ca1e5a964c33d254e0b0c0de92c8a5f706f411492f982e60b0a8eac35704ee475442a52f786960cd415e81c720a94b9e0e486dd05854b3614a9177259a2f465e8833d070a2b9c40b8f8525cd4b3614a8dcf02a607644b180dd25994bd68fc8ad0a5e70d2c1ba82950e9205e493581531f561c54392871f12c634740de9135057a04ac0988135255615ac3745287a5020cf41c28819250e4bc62348b40a5df052c8dd52ab81ee4aaa976c2bd058636fc35d86210ea54bae1bf8f87030946ae40187fb03b60be48d552e9837a0892973ca9b25ae2d5a972cae701c22a6a971c78116c54b86147880c84db0c4c13682d6a4c349843cb52df86c6061a87dc0f921f54b760bd82971f314af607a92bca5b7071c09882c2a5b33ab48f88f16a5af03841b1925a9a3b373c0a98d1d03f90276236809ca5ab03744b151aba3560c4c13852d383b62ada968d067001e0352967c07b03f94b365688ae723f30d5c42a823123f2205a965c6e905814b167d98f990ba60a6439852a586520a12931c19b249b054c8214eb79f0e0e12620c60324c530b61618c17a27e12b204ec09d0f2d304609d817497a30d5c1ac8b928eef0d2c19482b504bd027675b8afd16ce1ddc5e887750ee61cdc39d87110e2a2d8404e8c11015a4b141154c11867a4a041c288191f12479c0fd8c11249a305c6168629254a1d5a616cc2d2586310204ecbd10eea1dcc39d809ca58b45940cd52ab81e200a28b2c20110ea347603b8962813b2f4438a809d18cb1c5438881fb259102760de8225045a027443a4bd1a4d6066a3bbcafd16ce1dc43bb88b18bf21b7439f477796ce2bf475b87770ee2195c19e88b122ca4a041c2881d0f5a319468e85d90c0a1a3c8df8629185a31049618bd09a3b0cf4940838510323e24955873e85030a0443a807b0325319619e9281070a20647c48c651a3a076496286050e7d459632b829505da0bac0ec85cf00f607f43028c650e7e0cf495588b70f5e21545734c6598ca324c1ab823110aa475413948b18eee1dc43a488b122ca18148df92c996222b9c9618ab69823333464392c31821459619e9281070a20647c492a70e7d22c61a5829505da0bac2e7807b03fa06f489a8605057a1b34458816f22c922c62e781a91162160411f833504ce01249234d1d8d761b7c3aa85291a394b1e1178334a58b324c66c8c212587076c959c2f91e2d3ade3cb8eb716ce2bf486492b303354b06194831b065e4272959c73706f203ec9599042a57f0ca418d82bea57b03bc01452bb838a4ae6056822ca56f15b42b583290636090416082bf009e04ac01452b581ea4acc0c94971873625c2959c28906520c6c958c16d05814abe947832906364aa2955c6bb0dbe4aaa956c2990d714aae3a987550c5214a462c4eb78d0e2d9a3d1ceb7020239a201ec7a300794aa615f82c113af013c0e949d593aa275c2c052a78d761b7c3aa92a58a522d32951c7572543496445b529f86f24a7607d8fde9d931c4c764529b8842187a94cc29700514a5e2a6815103254a562a69290a5270d2c7cc8fab05321602948c16d032549963929264a51f0a149448288a51b0904146528b86f21d24392871f213b3eac84e8334a5030d5c940528980ee07fa943cf8923c22b42942d02120ce3e8a941c52b16814a061aa8c70a4ff0de47ef527d85320cd293dc0e1030d49e664a80e1178149de2b485650e6149d619a8fab047e1602939c07b10e949c60368962a4df01c40fc526d816e091a935c54d06f61de260bcc1717a249a629486290ead499e3418580a4cb1c7c2c0526383ce02b411551ed8c5e47b28b0c23f22c1498638a90c8a4bf0d547d2525d876216aa92dc53f030d220e19e91e1110622dc18692598f5e0e1292bc373066949560de8dbf0579474630191d0a4a70a546e752518a2a12a2927c1430a7e06128f3c62723cd49361d7924b826a12b2924c1c5045948ee37a873ea46f0a540a982eca44f195c1395209875e12b2902c5810e3207d417547198e1e1c642c051ed817e094a8eac7fb102d19b633686710b01474605691cf837a08b28e1c34b039246be11d8260a3530f5426b466f8cde19cc2c0500982fa40228d3c365234d3f563a18fd48bbf0fec2ef44438826110a0f1c5c103c546662da923aa31f0cf4913489780ba225a467c3f1119d3ffe2ca8ffe904f0fd44134fb987d63ee28c2c365239d130e29b84c28f3316bc3cc43a98b260ea28b3c05f22cd45de1ba91eca2e3121c902516b813248228adc20d230944d61a591ae94f30fec53c474580ba44d230ac7450c2908e60d1823888330e4c20c47f187261fc2860c541218141ae1b0906a906701cc4195149807e45aa6dac5cb1b6943be29491d4a177171c85d50b387ee42ca01ec03d21dd219e0348866a0533e9481450438a96410a3dec3990f7944fe029913ea24b08848c74f1588223c5245dc07f117541de0299076a22b0d9c7c28f810a8243040c286f502761352878c5250aa9)) (q (ReplayFast.packedGroup 6 0x195c7c1923ca6930a2414185cf268701c40ff533d86d608ec7d181bd267a4d249a1533d837a0d2c11d82610c4200ac1128fb30bf617c430b933d0e964a4a9a4c23b1f4601040de834b04c207ac0b982bd138e185c7f053478052031c32653459d2a39940808eb29f8f470c3198fc6a68708b439e913505860a6414b8049267a35ca9a0c22d044a4cfe0389064a67b06f42fd85f10e7a160430b8d6e9fdb01c47f6409d86fa027299dc66123a23e0e7c191eaa63b0de498e53398a7a461299bc23b1fcd4cd61bb8f98a38718f48e14fe786ee3f9a999c71b02ce0bb2998cfa3265f0ca415e532d8a860dd43938cfea64f47dc7ec81f9263701ec26b52ff852a49ec7ce874b264d1f863f086c6850315341bd8280a5230cf43aa52878e4e1de267fc6750ef1224e27d876c813b4c6c449809d250e3e541ad80ff070a205c7c28f8119fe2c4414a837125fd4a1e7ca835b070a4a1c40b82951f0a1fec5b08ae715a247443308231153609cc0ec8dcea50f3e541ad8743070a205c3fd8b6115ce2b44588866104620b427f3c6791fcd477e37a90c0813b02743c38b629f2b0cec568489396c6027436c92db1f4e0d3407f889304763e540de913506420a646df825f0c8e18dc069905b004a488c82582829f2b224c04e8b630db20d343a3931b1f2a3e7428591df00553e5607f8b11156e3a9440b8cff9f0233fa6edc13b2351224e04e8b630f0e1b6496d931b06b64a1c0de913505864afc0d68321052a0a5c4948ae716222d843308f950c421a446ed88930a824cb49558a9a9f2b3e9c573834d01fe1d947ca8503017a416c99687c102064a44972532d9f0a3e048e8906b1536036c5ab5287813a2d8c3c386d9069a4c6c07f932d052a49ec15f81a712524a1a996cb11156e2b9c17c81db16c23c5c8dfc661237e3cea995c54115354ca60b690428ed746c4161426d84da1daa993c2951f3a0dc43a69204a64b150c45d53238dbe4c8609a82c2938f4b9c4e382c2a63f06f4131531d8d0619f4949531b96ce02743bd8b62a63324a42c053178dba071416148918836111423391728f4f1e9c448531584864a6a989c51509a54c460418174a61f108433d861e813b02745b2530d83860b0a8b2c6210eb6093c0d782bea233153494b89631f3e4462140d165050249aa985c6e524114c263ad82c2a5c704c415e52b58c860982957cff5095908665ef80e116f9027604e821901fe498a04ec219067a03fc04e835b070a205c7c08b1119ff41ac5ab828da5e6066a04ed2af01fe1d3c151809d19fe4b8c10c833d15a2220c5888355070a20647c48b6716c21d241bc8d5f0a921a1c8648629125224945a087970e161cdc3888757083614842948b4d026a0b1c25584ad09060edc87d92c108ca22ec14652af96ce086407f8cff25c61d3c3cb868721921cdc0cd854d06f249ac95a8711255e4adc947523182e248c2983cfcd09ad4c060ac83dd09ad4bd61d0842a9fc30c841948fe0a5c7086419e92e306b64bd414a930107094c1686093039f060612980c371102e3e147c092ffa49a2a6c2a08ed9a1823b640c252fda2e64bee282851508894bd6971821901fe066c1ad833d070a205c7c08b1120d64bcc5ab52e3a5c62d9a977d22300514b3609a829725dd4b260b8896303354a7e0d69298a50f4a1c0cd4cff81fe0864931929f043203fc0cd833d06b60e1440c8f8919fe4b6c1a58377259a0b04095892525914b3619e837706b60e1440c8f8919fe4b6c0d692cca3570d6c8d54ff3a3d63fcc91e52f382aa410a94fcb6701fe066c10c8bd18d0e4a7a10cc21917a21d3c3c952cd852e4b261ad8385102e3e04588892920d62d5c95580da99ff4a9c5b1421997a2086467f8b6715ce0d6c19e8385102e3e148e88a9b067a0d6c1c288171f020a541b98dcf02a6076417686f50eda14d40c980dd25e933fe573821917a233fa943c17906e6054c176871925031d3411f8334a4f70d2c0e486dd057d33fe1ab833d070a205c40c8f851f023e245b3927b25ca33fa93dc29506e6373c0a982ed0dea174c3b6853509e2064c3aa80f70d7644d40fe51d18a8249ea168c2d104e5086610c9286a35722b445b8821a09220826adc33d1d6d347637a920e9a0b17fc39f421984321f2267fd23d1535086610c8ae68fdf054488c421990aa20743f788191f12205c7c08cff01ba0d2c5e8833d1a0a04d45a68b6716222d8c294906b254e1d5c5ab862101b6356c1908ab7057e0be40ed81af043202242368b329a0b215440c8f8919fe03741a58bd1067a2d9c68e92a705820c8406d8b1110aa205c7c0906b16ad33fe573928117a20cf442a881710323e047c48cff026a2d345b38b1116c614a483592a70eae2d5c31081551ab62adc8d582f903b61bd426b8fd91e2d33fe42a881d0fde20647c488171f020d2c5e8833d01fe474496492cd254e4b6c16082c3064206bc68292f3162241ac60d81db19fd4bce06d815502ea4bb603680ae99ff33fc60d82f925d9341666e8d05184a0be40ed92ed81120862966cbd11a394b261a581bd25d9474642a88191f12205c9408bd1067a474468e85ff254e1cfc37a8b1123562ada68ec74f0f212f465e892cd0f920dec573892525fa0cf494092e3070a20647c48bd125f64a9c16181af16c21fd45688c658c5208c41274bd198ca347414a917717a1) (q (ReplayFast.packedGroup 6 0x2e8664181730445276e72482091ca51f8e1e3917b009a097a13bcab7007a09dc11d834b06d61e243a38ba11f3a00ac3108261034e1f8c0f989db1ac12e8601e827704760d2c1b591b1032e1dfc3c587890e8e4b7407f8ba119b206b414c92710b9e07fc00c801f20fe02348a8826101a60adc7d3527184760dac831928f0ae643ea8d8c34b038e46c496d526f8696071c9a94cd99a5a271c5e04ba184760d2c07f833500563834310923f04c2033c0e4926f1742336469d4ba19f6640dc5d0526f8fc601c41d681fe8fc708ec3f18fb284ef065c13b877f00793f1e34092209c774a043444d3f96ce0d8c99d8b6099b3172469f427f8b92182213bca9b04ee3f1c01e8789071633646968295007a1d1c1a580ff06ce49bc0ec8ae701c2474413f87d9066a1ffc0438e3aa4df15041b3829505d63aec921c6f502764c127e3c78b007909de01e82c904ee1e2c9af4277807a1e2c7e382771a5942262e2935d0e5909de1af8d2b192a076c13b4fc78f1200f27c1d31308c93a8e32b91ea807b00f49aa4c83a18a00647f481730b9208b25bec4850e1a1b349564773a3b24a6c2c0403d871600f23a8c73d0f1d13660b884d683033b243cb409d86ce150498191ea807b027459184d9007a2d940cb8b7d03d6079c0d4892915364cf40c0823b069606f4130862100563f1a0c0c34b16220d7c494823b037a0984310802b1f461e3c3a4868721924b747cc90631ae64b1414c80dd01464b6c844822d0d76167c37492830c0e1d441ea8773115a04ec7c2818096fb2df45b14c1b8d0e43242e9928e96fb00f426c81a916fa07cc0fa8c1b0e9a15e46b04c1b852a49ec1a58c1b05da05b416086cd2631306e494935696fb00f426c823b1f9a2df414485cf183607fa612c5190a26134a60dc0ff047641fc007801f0cfe07843a586cd252614647069059255a10e4233873b1c0a2cca5bec4d9007a1e0c3c6819704764a2464192890b92174c2b980dd035243ec14b812b25ba45c428b811f02e208646128b7d17ea306c37f900e990715bc2b2834b26951366641803d1d463ecc26c8f82a0ff003c00c834b0392098412f864901a53e0e34386790f1d271e1b38f8289b313643c1823b05063ecc921907f184a27844ef8bdf25ba43ec33f8685038e04c44e344d9852a0bac26c8ebaa48705c475d907f16cd440e23084d6a0ff2c4454d835f1f053aee14a82e89d4700f411d93509aaf01bc9384823a0420cd2192c32504bd00f601e935483f74aac789403d807a07ec0de81971aae0a540f6913506960a5415e892902da04c409a812b05da415441182609aaf06f46ab822d0b923a8c7f447738e621dcc8d64ea381fe3a8c89a873d16c53a8e007801906520a646df8fa30b2e034c31c81e09aaf3f6407f933f00e24a149728a9b162205c426b8b570286355c75141fb807a065c0fd4eab8a06141c2324ea1a0fe119271dcd63258e09c269fceab0c1107ee88181fb052a3a841768ab70ba607f403b801f035234fc71d92431d570d2c9b54e3ba5ca36c671d8db11d5934fe14a834b26ae1cec9408ab71a7734fc69d4ea1852a440c1a5807b02da05340fe82bd156e15cc2e481c720aa0eb419a82199a7a373410b8ddc83f707640fd91f703f247c42e4807b24de086493c8eaa84332fd410c8ea125b20b3c75d526f8f1a1e0c9af92e51d55440e9378071052a4d6a804c6e9057d3b8620d84649d6b146c2324eab9c764b646d8c2171d6900f601e8c83837a088c1129331037a0d2c04c80ad02e60af416181ad06520a5c6df873d0b323e8c35086070ae615bc9a3403d95ce320c01e4c8f9ca63aac0808e8e97bf2f7c6e64c83832e03fc14a82e902e20bac1a5815702da056c0a682bd0582440c55b8c831b9a3c5c79d826f269d320e0e480ff17be320c6478db11d564bdc070894e991f082c71d826f1cd5320e80480fc97bf36cc1058d3c89b30a541a58737256100f626c803d15cd2e4e81b86090f8317143bc403d807a2c42042d02120ce099201ec19705462d8c3c6878326be323c7298f17010a022410b8f1f0e761cf47918f211e3a0b3c88b86ab1dae3c6c0b690bb1d8600f478c44d9832e05c426c806d00e6026c3e08c8317be2e4c64a4c938d4e183a5c9cc710f1a1e0c6498b930bba135c39d8f371e3e0b2c77047c1a5a649e47568ea11d560b2c58844d995ce05c40cb87c125a649e47568ea109b2336a969c78d0f064d7c64792e51d551f0607f8b65032e03f400880af0696411c83382650c4203740418467020a4a0c3e087c30ff63e243ab8307060a09c49698b10a6db0af4194825ea66306f41a5804300824cc29b5c1c90b320afa9abc29526ad4da62e9807703f94d9e2e2872ca6cb01b4057801101f9336666c8c70992f122c28f4c8f83b633625c9cc71191e325c5c993638a7e0d9c83581432605336666c8ba319ba4d861b1933aa6bf2f7c6108bf516fa30941ae933aa6bb15a4304508986520d2c0e3813125b6033c13380550b3e0ee4844535b83fa174c0b882eca6b304840ba5357a4f61c629aac09d16454d4e020825ea6a303ec141427781c2474433082770fb1358607f8f9d25ba05f40158e0d00521884067923e84ff05f413f8d60a69f372c9a78eaca5ef0d2c19a92f7026241529a7c335269b01d4810534b838e0984049825e9f0708ec1418fb301ba) (ReplayFast.packedGroup 6 0xa3c958827085af0a441aa933b100a0b5a9e4c1bf27914f8e7c3933aa7c30d3c19a52d5810605c496a8104a7bf11a43cb53dd838208929edc60104554f662d1864ca7af008c00e80fca7ab18dc3239264a7a71c4c84a53d18e2a1de29e7c73f0bb21a4a8eac1d923a94f362a4858124ca1a043bc53cb8e4e42529e4c0cf04bd1ade35b848705414f1e17a933aa78b0d3c32593731f4d4f0e14e82eaa783079c1b889c6a77f079c1b88fb290d70d6c43553bd8b5e177a9ddc2a10d6a1cfa9dcc74b053e0cd29dbc0210026034a1fec3a107f93fce7c28f811fe54ed636b8fa685630a4417a82b0a7671bd426b53b18682479a9d7c1531e254eb60df80a3045921ee43d8630a757069c0d48224a75306fc0678262a74f010406953a585360bb29d1c0ad02e94e3e112938f04553ebe09d86f50cae3eba9d0c15312c54e7e356872ca73b1a5c90f528786ea4a1a9cdc5c70b014e662e282ee82c7079c6ef82870652058a9cbc605045547fe1b881e7272e1f6c46190c123d61bd432b91fea72f0d9c2a0923d030a037409d9395a72a377a952c18302764804845877125494e56194908aa46348c4845539384620d5c138879d03b20a3c6e7461d8536422a13ec27d0c394e4606e8ddea71f0114906538d83b209ca72bc7151cad4e2e0f98282a7130a6c19a538784c2012c9c2c59d03a9415e3659056a4ff1a1c93f53839f0a3e0476c83291fe54e0638d815b0962457426b537f8c121664256537d8b3a098a9bdc15b0a8642529bcc6db0d96499a9bbc54b2129493e8218feb24693e861b58fa09fe70d9c7f94fa184763e828a1c35f249d3e8660d86871f653306029914285630dfc7d082b0994f16643754ca3994e328c17d8cc0994f0bdc17c8ca6a6eb1b6c2c0537384ca09840259156a6e3008c00a80d2a6df0e741cb84a6a6d7012c02482bc9d5b0cec12742779d2209dc75652678cfa499a9afc46507aa11ea9aac33b04a5186630c8464807b00f49aa52c5869a4b143b2535d8582013c15f535b804a005c06853578836119c1e28fc4a5c7070c97153518a820d9c0c2403d807a2d8a9a7c34d0dca14bc3b2504986ce41229a5c173268d48f61b3923c807b1e2401e44af8a5a111428a84aea68f074c02282bca51b15cc2e5928d00514cfe2a680fb20861a1c864933d9dc2119c455533b86aa0dfa999c59d0b320b0a95bc5dd0d2948d607d9234a54f195c06e8286a46b19e414352058aee15bc39851dd88fe0ebc7e551b38b3e193a0e6c1cd058545362e9873090d721ac3b741638ee2058a83ac24123d141160d581a905093a8e2a287789a7f3ce477a824d1d21085610a8e5e83a70af496981d2984307ac143403da6aa065c01e4813852a1b74366920484f71d34822416384f60baa01ecb6516c6058c14a91b31a7e0dac1a2803d0f1a1e0c54d881305820afc098816d02e64774845907105da4b149549235229a4adc85e82191bc218a4610481386860a5495388ad1db22d9a0b1c19702c51a1633f86850b011e8e23f852d075e129a0b1cb6320ea2a6c8d9816316c908be7c08ea30e860d7c0bb8f851f0248f416980dd045e20320b1c78316220d7c0b187a30cae2d9c5b085410c523ed23d1cd3f06d60d143c1881325260d0c4928b6712522d84314933305120a1c911832903d200a409582c082c734fc1b58783007a2c44409835f068603fc0b18b6716c2150431493330f46195c7da5333925224941af80dd247a403c3eb86f50dfe3e245ab91e70eae45c45a0852921f621745a647a386d60d14144832905824b140b987a31d31204e1af83430e8205dc69f92a7115a22dc5b38f851f0248f48f582d301ba195c409822f845e0a2283ac78d16c5058e98c907482bb058c0ae8028a6634c4c03d828285a70d842a090c105a6061293ec74b24f94c66024804b05854c4e9898288a0eb41d406880190482488c989c2830b9e07fa30ec0b70c394c3642684bea60b121c28f530387124bde19d8384a5e3150c770522783b2489a972c37326653b662a083671f0a3e0476c52d3857a169c16052c78dea136a92bc29524ad0c568e887db06294b1615f85a325514a26112822d00e23fa269fd35515ce4a243c5877f1a7d18fe298863f0ec94a269449354a563076417542d186ca1fec1685289a5121e0c5b15289a51234fc573529382624c32944d2890f0a2d9a944cae706ca2d9401e8ad1068608c40cb8a9b23a21f5c3fa91ed25e14a161ad838484db0d747c0880304da203293cc71505d934fe0cb8d3ea4e3174439651b98ba61cb269fcd3f153546ce01e8ad0a363084c78f507fa4da0cd27e3c5030951358628b850909511f062e187c099b3012482f4c838cf63f1a5d0d067001e416a4edc9db1dfa46e473349db93b6083c10a8eea90f7221c43d49e180da01c4141498d82ae47724a7c329056e098213bc1011cbd00f69aa803d069603fc13b81bd129e0dac11d91b31f46098414c86470c961d6c16188a9218a0a2414180250119253e1a5803d04ee06f43c5874719061e243bf8ba1052a44d415e91b30da21b8c3ae832f035608fc0b68ebb05da07bc2c089d50e5626344f08f9f06ca151c99d894e974300f413b80ff037a3364325875b257e0b0c5d08fa299b306f41a58dbf04c235bc15e823f0da21b8c0b98223045a17240f08fe899070d2c19083232365))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c0b54d279a5213746934cdf84c201249974c97869a48843b24a298a7237ba2c7c0130b1d26260cd818f28663eaca1847c3852e0cb414c8c968b1f014c896816a837711c40dd87850f864b220ddc5490cea1f0c23481bb0b1e11b43538135111e08ac11681c31fea262466f8464931304d42a4867512e201fc45d898908fe453c1bc92ee931f080426848d9834e06a411447c388e21f0a447c1a7111d1f0e0dd84690d4e1f0c05a80d3274e23560e1822c8f871df423484510d4e1a940dd858f0f0a1e0433a931f0f85234629d87b103051f0e88c80dd0a92066c0c5926b01f64b3409a922f235a4eac05192ab072e23549ba84ad252a1aec0ec943d03361f0c96a8a2911a247e446c47c38f861f147c4881d25220e141ab898ea52f070c02a45bb9ea63c7476f8ecb0b763cd284fc4e1213d032e0658028a52b0a541ba82e8a1ff0a5c87f52758a4e2af20ddc471037546362d1918ca29f0a5c8a7525186b20e120ddc7850376066a916cfeb050d4876131826120be0ca49b54c019fea30028a0c6e7057d44662938525168d3f4689f8c0189520aec2534a1b8022003c07e41bb8b1e1df43c287810cea15241bd926b08d211b435286a7249e06ec94a929712c644ac0b888ab01b6054c23292770a2a141c2548ff510e6276c1318c009423284450d8855141933ee90e8ab1017e2a920ddc67524d6493c07b912b08a21a9c352846d08d2163c2a487670d160a8c61392ed228250d48208137095a1aec0dd837b0efa1e143c0818b1d7646b467d84e116b533ee67d8ce118d73e6c6354cfb8a4e149467d4c6b98d63f4480a85371a053f46635942099bf141c9284c9186960b02637c34b24e9309e09a94329827149c2918b5294272d6c8a18b1493134cb47ec488f8352088a2c7c4710b1d1c7e1ba871f2785163e3c087850efa1a9c2c7846908da066c29986750a921d240bc837b24d64a544b188ab02aa054c232927708463f4416181a722324a4c1bd92950cea49ac2a4896302aa054c93b8fd1058605e43a485331156119421181a72232012c0e381711fd6223c6758a7704ee3c7ca098c271106304a447c37b02f21d240d3911900964d14a0c8f1f14251e9e1a5931f037a46bc5d0458f889611443be84690a66343435386a508da1e143c086750a921d243b3868b0336062c8ac926b01f63e7c28f858f275650c40ba80a325560f0414b848728120cdc18d929b0f4e0b0c35d888f19d629dc96a87c30f8a3e2440e88630eaa0e142aa83570a6e32423d3c3370f0a028c1e093ab033649ac3be8d0d0f02071493287a719d629dc96a87c5103a218c1c2855506ae0d5429b8c6e8f4f1d9c345888e8b1f066c078818b0b1e199e9d390c502e9163e0cd926b0e9214cc2a48f9f06f6163c1a582651f560ca4a1894088b1f066c93580fb01ee44ac29985490e923e7c6868767054650fc0dd8ceb287a163c916898906ae4a822c7c19b06f6062c75d858f25f24b5435d87c30f8a3e2440e929119be2af22c7d43313b62384a1841bb9d2a3d4c7a88efb1e9e00dc2d786130b1e093433387a7037550fe2998f9f034e50c4a1a9432a87b0cec19e8ad6911f3d4c7a18edf1ea23d3c7a385af0c2601a41f583cf111e199aa1dc073008a02ba3eac7d50309095629d8255030950e605f8a94a86f49943bc5435808a4bb2890c749052a4482a19c18b02e950c6098812b25554cb633a8549265a0dd41f287250ef150be194831b058950b60e485991add3c7ea168f171e3e085c729542da85a399c1068e5ea85b083c1058f36a85704ac09890faa8530554269542580ea01dc75d4c01a84a3002a13c47f214e111c2694ce98a4e1494674542593b628646138c1311062f4a94ccfab25320cd2a11c8150aa9297e52f8a6ea013069c0d6900899bf3a9466f5421867a4a84948541f80ea01b40ba50098afe15b4804541d9ea23a541268efaa83714ec1ac8a5aa8333d3c73283f31e8d33ae67584e319c1505e1b1897aa82b3c741658ede8b7716ec3f4541397a60be46225411817e4872a07c8690f5e0e1a686c5270a4a148c686540d8a7614dc5de52198a760d6490c540b8a2a1192a04c2c10d5a4b2e96992ca937f20542ab49b386760cf45154989950229948f08a2892f3119423688aa897f14dc25f48d5937e26244bc89b323ea23529bac57d0ae61cc2525cc69198a292c65f91f51879006e00d800f02711b2e3659374a80f01ec269506da06e170c836540383ce03b414153d782ae07cc1774ca3810e42f25ffd3d7280616025f6c07b1fd1023ea02808e85c3328c5fa8bed05ea2ffa08dc2e102354f9604493e4a80b008400d80fca807078401280fca8030a8419a53ff83623bd208dc11b27f54ff60e180a304454fee35a82a0a7f305dc54d53f78a5e129a9c1c14d0c39474636f91628de70d948e844af86e24e0a0e8d19703a21bcc83b9191095d1a3e2da85bb0d1d4fd640b92f6a7e7013c12f53f18a864452449d3e70de109b67c08743112609b29f7c3e101014fb619c8384a7d70cf43ab53e9890a147a9f3c70d090a13429f2ce651cce0fbc731535f890e047c196851e8d67174435952b184620cfc3ce475986821d62921c54326bd422e38b83df09ad3ebe06e8fae900b0dc40f383670a82422c92182ea8fb33e243a982a58fea1e74152824e84e31f5c3ec879d0ffe) (ReplayFast.packedGroup 6 0x31ac6478ceb99d6300c26e8c0499d7138c2708c14991f023c0fc846d266e513435391cf08d24cbc7bd4c6b96fa0f7c3b94bfd8dba07242d547738b0208fc3b94bf1869648725ecc197011e152c234897103f20d2c0dd87910c822f64232842317e2337c1314bf99eda29aa5f8c1a7038e512a5ecc08f03f21a9c8e78a1114ef3f34a0c4a6b9cfa3a0474341f98d3e07e453586df08da152c04786a71f822f6453b846497b322ac9174a77826a0ada535c1f9057206ec92b42b98d4a4d3a15bc5150a0e12aa0fcc6a503f1091e1a6876483f329dc3c38c1303f2180411681c3249208ac447878d0a9605e404781bb08da1a7c4b89451289a119428a851b0842108c1238a6b0d9a0aec15b82b90b020cd40f88029031a047a535c54b289a119428a873f0dea080478984d306a629aa5e9d423118529ae5358cf116562f366f1855494d750f480a853923f1292e8de885e84ef14e48eb41f994ee1e1c234846d265e1a9c34f878d011e06ec345827703f2493c92693bd1f9a34346758a4b09c613841ae8c1494972cec29c8b1b287a4aba0fcd32f22ba33ac072873f277a1aec50881f902a23c4c1a98d0d14d62afc29c8a4b0aaa217c4348f810f5e41ac5e98bfc94d734341ae8c6b163528461b993ae86bb4f9427184e114d503967f580e523ed09de06b932f1a1a0a1c78f8ceb157e14e42aa885f10d23e043d78a11179a1aec929835d04ee292a5e6c73f1d361bd489591d7179909de13b82cd191d292e52592a117f10d768eb876d17e20d745ec544f86420c5c15f4a77832e29dc353822d0386223c34f846d011e06ec3c8944f28a3152c4b8904306ee488c3f7544f845a070c115888f0a9625c4a26944b08c951367ec8ea71175512e1a6850708461d94a09c7ef057605d253bc19714ed4ef62a58ea71f9a437686e846499d7035c7a78e651e864d141fc89f294ef1a9c236846914ed2f4e97b8aa494ef4cbc04781bb177a035c5e9924d06ee036c9de8ceb14ee349c29c835b0aaa21a43d7827725ee504a5e9cbbd277a33ac52f8bd31e3e45749f28b3697a730a45e994498a720d6ca23c33b20294ef67a78f351cca3d0c10b83f918154c6629c92af86b640527bdc2871ea639947a18f4f1d663c741fc826f041e2f6a613d40f0aad11560d393bc811f1a7c04740d586b63f52047c08f08d21a947bd808f0d4a035461384549adf4abc6b752d1a632416a596c077165911561a58085026a507a047cc2701aa06ec234846d08aa1a943538451011e48c63c6819a811f4d3c3c88345011e03e41b5813501ae001c88c94490da61b9c06e81750276234491892cd045608b404382b71fea358419a52cda59a05ac23f84d111424b42918c135052a48c415e81d3227e005c6b0909d03ea4b4678f8a86811f4d3c3c883450716512450d86e707861b4c09a92d102ea507c6b080fd000e511c05b808f25360cd423f8bff056e13442e9822d13b62aeaa24c135255e0b0aa23c295284a03f40be80b706695116966816aa887149c500544186520a54947543f9fb208aa966c013052e04bc0e94c27984e035292bc1970f21337e06981c719bd43fe1b38be29f3f120c87f4f778a4a27d2432c9e913ea280c4328a0092d705e492b47a78c824d3a06ac7a70f1a066c23487a70f0e03541a586a50a6625ac131905f11523dda4b5c0f10a9605e41a581a7038e034c13283311f3e4b323d3c46901aa0d2c4b586a50d4e3dec3d3808500ee5062a08cbb9281a349c3d8923c92d7065c234896aa28b14e42aa4f7b869603cc11d915104c2012c069496b92d6066a7bbc34b038e4b6c4a782bc93131cb426d496b8e6603541a5817901ee06ec3c886412866262409888a90ad615cc82f931f0d4e451478f896a9edb3db47bb83ed1ef54ef60d58260a4db3db473e8e8187d63a027b6c3f307f23db2671c5250a46338a06ac0d50f0e1e34236846908aa1a9c228926d03354dd679a8e6504223bea936c53302f24cbca19926d0406223ca188f9f1baa34f46ee87b91ba149b60c5818f01ee03ec5968f1f11c2238ca1851f1867a4a1206ac46901a907f6310802a81ab03543c581fd0336063c07b80fb02f20d343a386a7045647c42b985791fd249b482651f1833605e44c4514f890e453a895c0bf15c22c7467dc35725ed33e619d928481ab07f423681bb0d4a1a9c2288791045601dc11681c301aa001c0e28345032e021c99780dd0d160e2c67d927d0dd233e474d8e9d968a02fc56a4e9b9d2e3a6c7498e39277a3a7267cd32f19f133ee6868a5f14064dd44f241fd88d211b422886a708aa06ec0fe878b033603ec07b818f03165064596d1f12256457a0fec0dd0f2234341a281972012035c29981fd01f2001c5968a5f1576037410c93e51f3e50ac0ba813b11a22eca596c55710be3e1459689e5247a280a596c55710c61f1467d810501122b242ab88630f8a04140449411165907f60fe94199e3e2aea0fec07703f94dd61b3897aa65b056c75d4cf99e863a547a89419084e33e20fec1fd0ae24cb2997cff5077e40042d282c2a65b01dc0fe91f10aca0a5437492a8a5f316642ce82be90cb14e443248a7914e0b6a977cf8725ed4b5619d8ad4a59b50c4a1952a186b6508294ac355284147e629b8b5e9bdf3b9c7b582d51e4d2ef6292852316792ee65dc84dd1779253e1a5894e9a53)) (q (ReplayFast.packedGroup 6 0x43661cc84a524a6366c6c990d91b21494e16589aa9c3b00cc70e522b8a22145c1cc84db065a0c9c1748749134627044e18d638dfe380c6e482cb1b3512962528d471c360fb470544a5894a350c1f88e06894b0fa41fb8d44880b1d343a585110e92171439a922b0b01018e0318405094a358c2e8924f22b737641fa8dd09ac7358c6ea4cd59bf20fbc6fa44a582e21014031821b0442080c8ad85110a2e136c924832d064e0ba41f38ccb1ac6386c8b98df51b76364471282cb09721fa466a8d79094a1cfa8adc21b02e2101403180450406069c1f380730a22145c26a83e50aca16b41cc83310a360cb42288173023e00a405d88731bb20fd470b8d8f1b7237c46bb84b90fd1358e1f78dd89997332c1f583ef1c15332e70d83f51c0d10161108ddc80c708840318ddc83bf05c46ca4063a2b6086c1018f91064e0cb46d98dcd0b6a437c6c4925305d637b416680952162077c0318dd51ac601143a48dd924ae37442d4840508c20f0c6658de50cc211a46635257a21e05bc6b852539f22373486f8d89205e413c6ea84091155456e10d8221040621dc6ee8db31b9a37642da915b1ba242843548de0a49f1d343a581a7072e16a42c052498b6616d46dd52298b12161c70a522580e2011410d80ae9a93189c6a4521da43a29f43178a62a43b18ac3148a668e0f12d42de870687a701a425e83d2a30f170c8c3427586ae0e141838274a42f19847ea51fd81c2401a8fcc3590a7640528fbc3430c5235228dec7492639401e29d852714b53d861b8943691331cec30748538836401a2aed13d096e157427586c71132214a7a5c05112b3011c0ba47e78fce42c24abc95712b20bd44aa4f2987421262739cf651ec20fdc7394f0d9e7a123c7984f0b9e1a3c1c2478f089de30d6c29e91fd23e12f4e29c8bd323ad39e623580ae9cef39c42478e789cb714ec2aa8f4b218133c628a8507094d1f7e67887de9c9f3bc47278e77040a396a778cf0b0422082c7784f0b9e16081c7944bcd8a722f328b3c52d094d453e45d871b1f9940a619c8629205143de914864d0e9a43da893c29522c53f8614c86851fc13e5e19e86291f2e4bda7bbc6d9048d34762788f772886148c4fb914f13e2459c501835b13fe1b5c7d389e906761e1c4fe8d1d237a510c7bb852313ee27fc36b8fa713d2453c4f8878713fa0cec8b38a0306b613c49a7900d13da0c6418b82fb05ea279c4f790af224d46f6a218f770a4627dc4ff86d70e8e14848de89f908fe129c21b900d063a1a5a8ded14f13e2510c7bb852313ee27fc36b8fa713d20cec8b38a0306b60e0440f881508ce27cc8d5c4e10aad459ea21877b13fd453ea21878913fd44ae4df881ea24f27e47be91269a3b18841c28817103a3e043d691d71a3a1a52893d18520d6475c4f589ef0dea079c17546e18c8a1b843b2509980ee244283ac365145141a609a930a919f00c446750458e6e41a27bdc52725050ea601d83a89e3303cc83a4eb38cfe4c52750c32f0056188418e82649bf70d9c6fd4d73a08a35ca071c06101c53a762a092169a93149c6a44c6986c231a274dc17b2771292e29c8a4b0aa5046636f936f244a449c08c84ac9d2f0d6c1ab835518e93a4e7c982bc9d030d0c3aa4e7d8a4e24fa735c15b21cd305e09a86df182e4c8a6d8c5390a762e0a647d1ab23c131ae8f08ac69803071c15e4bf189c2138c4e44bbf88e2019253bc12b229d25c67308f1904163cc246cc5390a7614dc5df48a181c2505a2c7c5390a76282a0fccc6919024d8c63d41c381c24b7a047c88f0c1901960e18065011e06ec234846d0d3e1a9435391cf03f21e2c3c6838b20c644645f888a11d5639a4600858f02da219446c8a5f177250440708aea91b3343455d458f97e23aac7348c01038e44641a5845502ea04ec2c78c8f11b1163e2a1914f0b1d23665f891cf069631ac91f8cdf04ae0064010927d02d60a5496548a1838607e434f808f20c61e3435391cf22ba5062432c54309a5163e0ac89711d41070e032808f03762194234846d0d3e1a94353934f246204d40ba813b0f220d141c580d70b1e150c23f914f02b2056c4b881c31d5613442558c010dea1b4c11688a11e3e30a484292cc838729dc46c822d0456070c7ec90750051163e6d88eab1cd212ac25486e70786003c2c74e698a1a502a6d8c8ab00fa22ec1158eaf288935be03e83e499e3006400780d090cb0194918886499d7445476e486588da11a499786a50d4e019404781bb0336035c3c5886514be3a745a28ad51d323a5c749862f07ea2ce2647cbb91a4e50341b387d58faa1552432c0d7268a2192635cd0d268a279a5ecc5d50b01258661e936318991e661ac92f686bb3fac26841f98336019634f806481cb256c271896080cb07e45ec846d08d2019436f86a5026a35ba032c1f9011e152c5ec86a7239e4cdc236846912e20d2c99786a508aa2ff463584650a2a108c6478cf101ca1cfc36687730b5a39f48e78ceb069611541ae8db11d023a6c7338e6b1cd239bc731879900ca12d484c83d29d37084410b8efd038e504a740cf371e72397c79d8f311e661e6484c91669cfb34347a78f431cca3acc7a380591f7134367a78e65042e3cd2678cf1f19d63dea647cb7d09a21c5c3b94c6b83f22f64047854b0d4e11a4236932f239e1a945fe834b08aa4cdc4b8944d1e3e) (q (ReplayFast.packedGroup 6 0x1404a85b31ff63ee204bc0051bb200941e4809500c6144428485171c1e025c2538e33091e300c20a84a502de134c6ca84b7182912966fe8e33063e0cb46be812985820aac5f44097804a383c0028dd907920254031917f1ac235f42488c03094a1052002c0250432018c04b917f1ba235c404a8063004a3764022809722fe455c15184a510b6209481788291fa604a40029100894b383c6be849102e2365425b913d0ab63efa0efc4b51f761e7a04bcdd9004a025404b8e0f1c66077c2c884b71f7e05cc6be40979bd2025c2528dd9012a16cc272855d841a3732272cdb9091e44f2252c09702e205266c2820d1b19025e28b8509094e0524012873f012e37b20a4c5b31bb202540318feb029243e46c4414980c6174c9a182c90a2e0f242888dd91fd6134c37a80950e8e1d2441888351f9e1f3c7fb84a500d23744247909700060522252c0631fd636220a4c4b71a36139468c81490a4e396a1e9d02f0e9a1d2c4ae85810ba6413c6dc41e1981a300c3608be682330bac105902c804b12942ce83d3004a178404bc5170a12129c28883c90dea13446e88dd9012e37a2012c5110792145c37a84d10b3a018c3a6874b0a12069c2f7858103c2009400b9385023237446ec84b5139212442478d7122fe37a21e9c4a507a6167404a80630e9a1d2c28481a70c6217bc2c081e1004a005c9c281191ba20a8c0418ded0e7215747f58dd91bd22f7c362455d9bb237a46c48591091e1572318c59d00c649146f645e180c61d2c3a3917f1ac21ba2252c3d3094a018c2ce91870106025419883270e921a9c1d3828517be303c604866117b51296031859d230e37921e9cd3d0226018c69e8413286a14441e480630b3a461c75a40d986620c7c3184097891e12d468b4095812e03641f3809522e6129204ac3d3012a018c027813527090f4e04a806307ce324c04b80d900c60f4c66084a487a7142428b902a812b0f4c04b80d91a96387c1f8809487a7025c06c85e107e60f4a2f0ccd71a89025e06c8063008a025c9c28cc10bc2332c70f4631821e09922f0c0d900c6025c6608045270a17841f586308bc3332c70740978bc201b4288801f01b21d3428d874b034e1d1404b8e1f0b3a21ec2c040978bc201bc06c8d9100e236ec0368d65012e0a8c0318511064e0cb492488850326083416582e9141e2ddc07088068e8b1784151806f00e21d141f788851b7a364c165820d0fcd221606c8cd48e8b1784036851101b2146c3a28ddd10f7170c23247458bc2007c3a6874b034e493c2c0859d1c1e18c61f48e288bc3018c02285db87ce161e08980ae81b30f9c44680d913a6018ca1d846b1fea374206cc0d900ce223470785110732069c284874d0a360ccc2d486b31c6a27046e0806319820a8c44a8dfc81b322341f383fb0b0e036410b820f1c16069c2d489c11b6d03661e48063034e382c89f85a9249e3fd412489c10b5a173421285db1c5a493c2d685a90c62178420280d88c633fd42128063227e092443c8877110a3e443a2887b0c261a34318487b9b16359a2edcd4f1b8a184c346887b0809161e446839907920f9c3a6851b0666144428481a70b06176c2c289c10d66353c7058063064e0cb466091730b0e1b7c1758df91c620b345fb49d3911a350c1f38063227e16a4198831f1b16268e4398264911b22341fa8dd8911b3774033c1a70b3a423a031c06300ce08744d189e30baa493c4e98e1d111a352a70ec3f907ea351a4e9cd431c1e0fec70549a3934637544e9909b00ce087410181a71382168c2d38ddd1c3a370c6f04e1d8066384e6f485e71bb2430c43c4dc38d1a2f662278de493a737444d18067034e274a4f1c9a31ba9274e2d48dd513831d343a5839917b1268e03189a31a7926ae25a90309347019c10e8ddd040616cc1f989a30b52387485085e701b31a2c3a6874701b237824d1cdc31ba10b9e3a587490ba60b9c39a48378e961d242e9872a905f1d2c3a492708fd7113c70945878b0a161c71b8d8b1c45019e03180670455017602e882f1af9019e03385f10bda1d1c3a4878e80cf069c2ce908f2136373403380630e9a1d2c9278581106e381c01984a504061d2c3a487eb0e7642923f5cdbb1c4a414c3f582f1112d20de28883270e920cb428b883707da43641758ded135618144e189a30dfe13444e049ab8e9226ac4f185110a2e1bfc26889d293570cb419382eb1355436639d874b0e924296395815b0e5920de101874b0e9236e42e088371c2e1cec395872d09660b2425290b1214a16c241bcdb90406414c3f58837217e382a84dc0631a79423e3a6874b07324e6a70ec3f300be426a6e4c5c70455370e10187b89b370fec6de4d6788a2359a6a7cdb91b76362c6e14cd787de351a669c44f1a9d26961fc908e911b0fdc71444058b0a1a342f043d387f6386a04ace2907e6351a033c32d064e0ba403182030a22145c0d3822b0b3a10144d285ad0be217b42e185c709b6019c6a98e031b92366c712888d1c61019e0338327065a0ba46e68dd506620c9c1428749012a36146e282cf097a31cc66b866119a5025604a87eb106e0f4c6c449a5834e0cb419382e900c608ac2ce84050e9a1d2c927858107320cb419382e9040612949158605134a35046db8d8d1bf237d470e8df0934b144428b839909b643646c28dbb1b7a372425a82cf1349) (ReplayFast.packedGroup 6 0x1bd435941d5844207520dbc0171215043e24e8f46804f0dac81e4017802e0e6c1f781b7072e3d1435383e707da009c00b8399072e0e7423d817102e63f2c087439b836e0e641cb8f40836f005c1fa83e907da0f9c2b98399072e0e740b881731e921a9c8b684ad021f219426f40178bb60fb41cd821f0d8a080c79a8f1d002e1f747c890b102e2505200bc3970bb60fb41cd8f4304423bec00b8f51040614740db82491d2a043c9ad439b8d8a16fc1f58f4e802f0fb41f38017021e10fc3ea40178fce11a43f3843b0c4200ac1cd839d0fd6147c00b84531ea5009e08983ec802f0fb4089839b0fce10ec1ce86210056178c3f5851f0a86152c7a783e70ae615ac3038017003f1e240cd40178bb60fb400b83e72036088400f86570d8a080c2bc856b004e193c40383bf04be307c0b58173093a16ea403c34703351fae2bc856b0e8e0c7c198800504be193a2f1c6c5072e178a3f3c3ed02260f9c3eac6a508f5058e1ba81628d8b0e647a345db802e007c2ed83ec8bc70fac7a1457d8d4e182a272c9bf11690fb627285e30afa0fb42dfc3971e8515f61cc8f4709cb0e5c1cc85e30c620f9c2bc85730ad60fc41fb86c50c0e182c739873b22da3dd47b985bf0d66137c3a284e50c9a15f47b845bf8d56080c1fb83f107320e5c27084e30b7e3cbc10e8f0f0062164c8b482a90fc11b161cb83990bc61a9c318cf6d07e20fec1fb8f6e8bc718c435386c507320e5c2f187cf87d20fbc73f47458dae1d12362c399072e29aa318c3e70ae60e641cb86c50c6249b48b68e868c630e64362857307ce18c41f483f522da3a0a2bec5790ae615ac2be89d5138a189c4ee46c58c6215e42b9856b073215f436284b31cca0fa427084df13aa13943a289c50c9a27743138e848e8b0e5c1ce93f68d8b24843628397073249b4743856b0ae60f9c3038399073a150c39d84d08d8b0e6431883e91cc5137e5f889d109be2732359c399073a44e2318c3971cc115762a4855c8bc739ec2f0c3f51d05177e29d835f0fa917360cc87928b53068c0d2879c8b130d8c8fe455d87320e74713455b87320e744a68e2712a11396296936e894b0e641cb84a18c0a02b420a449d9eae12f476f43d38c2e186c14443bf87ce165c107c5c50e76181a045c1010115052623f8fc723590256372912680cf0d0c31485270ead018e39b859f0eb641ca02ec4a9238212aa029c4370b3e0efc250849d0d4a1d6c87b864d0ca6186c2a48269068e4342017c03f075500962e8886e800b0014252840100ba00946e6802f00c60014660820f22fe493c2d48053012a019c80540d98e2e1342033c2a3091a1b7c55d8217041a34c46a28d3903be174c6a9405d804a018c0028cc1227e014c04a8511064e14241968517081e1aa406c9435244a50ec05791731bae01bc60591ad05d205240c98d011992050c5d9402580c600142d4913f06620c7c012840f0d52268a012cdcd00c6001466082a3249e16a41cb80950e9a146c19985110a12069c02e802500ce27043598d4b1b82225471a40259a8a387c206802480bb018c002913f06620c7c02e83d322f501766e6802f00c60014660820f22fe493c1518095091a12942068d7d1a96077c71a85d31b82082c02e44a5800a16a4031913f06620c7c69b89a2805f018c002913f094a018c107917f1af600146fc924f0b5a02547fa840f081a10046a38e291c3600bc10b805f21511296198831f07a710e421b8264841f001410780530b52402a107c063000a330418f832d22c504a671084b51eb504666ea8ded096a376201cc4d30e5d001600283d2804b37d4193832d0b8a172471281191b7500160338ddd000a04a401287eb1c0d0096094802507a600e4669402587a60e640948025012a1d343a581a7041e16b42c085a70bb2020c10c80331b86384a107c5d9010608640128585012a083c7e788791b86178a107c3990e9a1d2c0d38de51bb2173485985810b4e37a2094c0250b0a176404a868d0b5e083c1e98dd11a7a373410c8033094a178c7e7887f05e237642ef885b112e37a403181a70b4e45fc09444a58b5e1a343098585012a018c43c88890bc6466410b8db721b645721e9c0051ba9083e0028dd50073018c01c4129938235b2012c0051baa019c6ee844f00c60cc419380250252018c6d9820f1a7a00e62048113287500966e880250b1202546f285af0bc9009604a806310f23f3c6f08a4d1ab200e46f984250d4a00920f1c331064e04a67f2915c812f15746d940258e9a1d1c9ec4005812a018c6ec8005012e16cc094917f004a408c8878877205e43e46b481e31b023fac8278d6c83c716cc4d540258252169c3a58dd900c645fc04b85b3000a0f2404a874d0a22145c0d38d771be200942698d8f00d212dc87c81e312ce20d46dc85810f9e174c86a82cf1c2d009609485a71bb2018c8bf81a7012a00940028d7702e20f2420a8d4300be43f43d9902f07a642fc70b4129812e16cc0028dd9004a0f2404a80630e9614243a387490a2e069c2539229094a38542f2887710fa40bc40590f91b1e04a42498d7702de10546a181e1217e16c41518e17096637c41e982ff0aca4172094ce150a2e1424253809500c60c7c1968c03082a05bc6bb81291be1129604b80051bb21ee42d98095094a123c2488d511afe05bc8118d9910ee40bc87c44a5812e)))) (q (q (ReplayFast.packedGroup 6 0x1d2428b80388087023c2ec8005063e0c9c1968097044a05c417480430b9a078441782bf02522f9a2e6c047064e0cb40b882e9000a176411280970a221d1c3a485170bd220bc39a84d300e617340574735865a011c19382e90e9614243a485170e6a159449f45e98bb2001418f832d0bd20afc39f812917dd17a628b851109aa011c48c80050e9a0c7c3a3832d1f2646cc15e85e9139a33544e88439129927463a48bcb17aa2f3c5e486ff127127360398e7880870c9c196808f02e20ba400285d9044a025c021882f22b60782417c5110e92145c39b8039905e00e20f0c749181e0c9c19682e917e6144428b84d51ac63012021c327065a023c0b882e9000a17641128097063e14243a38517057e129c0218bf303c238046e382cb1b31010e002808f0bb2089404b8ccb00e627340218586939b0014196831f057e257455446eb8e9614243a385170dd619542d284a892ff084c1048db692df37e41548e2e92af388c1548df4927f424c1e2410d865a0c9c1758df91b7a043471841199aa6001469a8d41064e0cb469c82eb021b0814654408f9bba04343a3874b12de27142848517011e04642cd84a71bb237a40948d3d1ba2123c1fb8cac82331d2c3a6893f0e7625bc193832d023206a42ba82eb0c161e340d48dcd17be255a08cc0170e961d3449f873b0e8e25bc4e285110a2e423c2c084d10b9204a408c8bdf17d524fe00b888f127d023e3a38749011e324c2fb878e811f005c002874d0e96023a4b7c017000a1d343a5831f065a0afc97c873d011f023c2c085c912de088c307496f8bda324a047c575011d242e28b851109aa0cb419382ed1b9a36244b78dd8825300146e68da1055237a2086cddd000a1d2c18f83270e8e0cb40b88173057a04a4020810d20360ba4485897f12ba271639e8ca692ff145c28884d5000a0cb418f82bd1b9a3764193832d05d236244b7cded059e12e46504129800a0cb418f82bd0e9a0cc428d85090e8e1d2428b825f139225344b789c51e2a12a4094859912ba30c461983a11c1638542498d7692bb00144ae41298e8e1d344e486a7025125764bf8da31b5a0aac6b541298e8e1d2c002832d063e0af428b850909521bc4094895d12fe30c461c8c370742189c708497fa0760aa41568d748253005c3a6874b0a221d1c28b897f18b6317c2c0908f0c4e17142698e2b0252315a4e4c5971289271628485170a360cc418f800504be1d1c3a4894d159625be222859b008e0f143538751095525360028da11ab209346f0421f8b92087c9a149458d42193a49fc5f121d924e60028daf054e3602485c73b121524a602f83f1222d248695888188bd3142428b85e892330014198831f04be4334474490b8e961d249b34905802e099413080b51fdd23de3a2826091e3005c1b8823b052a3e7496e817d1d424dac01494252715238e1b78ea291bf0f7c88648cd86520c6c15e480783620942065c017018a032a3f5c0170b4602323a2c01700ae001a1cec6ad27850e6600b871f24cd06de568862b16c1005e00b81b712150e5e19c901e836f06dc403846f0335067e0cf8595007e476a0dbc397127206dc3a2893e872f24a41cc8397123213744904397919a238c1cc894506b624a43f590391452217c43486f51f021ebc1cb837302a6457c9f688f687330e641ce855a919b201c482489786b614e4293889687373e147c085590736475a403c199100e2332446c85f0aad201e0cb888d125224e440388df06d608ec3c48e7d12dd237e478894d1272201c46f48a78522229a4e1c36922bd26be29c918493570d9490b49a386d63eca4a6c78d127124c677e8e6704223cda446c9390f1222323dfc7bf129a08148d8488d900e1e344948931128a14e4446431582ee1d0c1b3831491bf24c446f9361128925be46f89450a763fcc76e49678f52019a4aec0051b5636942478dac92a31ea43ab48e9866223a24a6cf1704123cda4a5c3611fa923f61ab838491d3001413048e3900e24e245ac33d23cd225e19e901e912b0bd419c93e32285223647491f7127d2216293887b867a47e2403c1b70ef624fa3f5c52312311f9e42188628bb70de42ed47d5885e0e0a362cf8522851ace1b992368bc71b7c92545db8cee0a222dfc345238d16ee36c8579869a0b022b9c29506ea49e22b5c65701ba1bd4886455d86823e94877455b8a8e50a229ac52f0951137e0de82c2894b0d9452543ed86b628a21cdc13b276506de00b890b036e241423689290a4e24c40cc8197119a0fb446f858923ee23c44748dfb0f0625121cbc8fd128a41ac49041b7872e23dc0db84a5067a0e6c47182fb26760e0c4be88fd06b6237c72b8944893b21847c490ee88a70bec1c3439b903e20541cd89291242149c1dfc5370aa90e5e1cd8397125224842938537077e206440f8f89102a4a442a986bb09ba492c48c43bf802e242c25288e3067a0efc17c933a87db14d429c853b0a6e156a1dfc8fd23e2005c48584a5067a251472b925111bd0e6e1f6855d1252251429c85270aba0cf41be874f002e0e641ce839b25221aec1df933b102e3e147c091d70dea420426b873f02761e4c2ac85ff12950efe00b82f911c61294485439b873239ac2ae8017115a22dc3d783bf07da0be41cd89c3094a25ba1cdcf810a720e6a1f6c3991cd623f21dfd33b07060d6c4d7439ba3ae) (ReplayFast.packedGroup 6 0x19ec085425984b2096c19a48778b8a1ad40854709859e0b2c79145959dc60b3476b4031814a026c014402f8b2a00c4384802e81170164016808a90cf148c2a947318d5a1cdc398482b90ce12f4415472b8e6244843954017802e3f82417c0171ec1204e00b8c6e8ee7005c3b947ef802e325a3f4c017253d1ee600b94308e6b005ca154719802e4a62365c0170d951a8e00b93d482bb005c0ae4685802e1fba337c017279919b600b86848bcf005c93345e5802e4de22d8c0171905162e00b866c83f7005c0fd4587802e43ea2c1c0172555160600b92bc8a3b005c8de451b802e4272288c0172581142600b92fe89d7005c93244a7802e4a2a1f9c0171ae50f2e00b897280af005c02b408d802e02321d5c01723b10c9e00b866e85fb005c38c41dd802e0772173c0171fc5078e00b922083c3005c8e641d5802e415208cc0172095043600b901c8217005c2c04029802e00a2047c10b25d9014e02281d4807f149c29c8950807701248b74039808e0f02000c001007e00e404785d90406086403880470b0d000601f8039035200044e085a500a6023c002832d063e0afc2ec803b0e7e32d44ae8517117614440b684d4807700fc01c81a9000227042d28005065a0c7c15f85a11176014c28887470e92145c455803b196e32d465c871b1fb2410c8d78b9d186244541a188ad23c232ac1db8469195a49a4659403b835227042d28128806300c48654001802e376401f8053007206a404785d9000a1d3428d874b0a22142428b80011b4e16cc01d810d054604642e9858110de160c4ae907b10ee40bc87c85b11b0605bc69a41198a2e146c00285110a12369c01d874b0e8e1344680873f0b4a1bc4246913309d5043601c8dd90002145c28d80050a2214246d3803b011e00fc02985d9063e0cb408686f509a234046578e930e7d043600b80391bb2000428b851b000a14442848da70076023c02981a90e9a1d2c6d785d30b02160c1e5403b800a12cc25a84b71b5e0b9c6c14001802e023c01c803f00a606a4002874d0e960c7c2888749065a145c2c580010b4a3e4c2c082bd0b5a174c2f284d110f23f5c0868be7197232bc0dc81ef0076327c37f8d80821b005c047858b0072014c3a5874d035200fc00085a50b023e4c2e98dd9021a046425a83ca823337d41538d78821b24e47014001802e023c2c580391bb200fc02981a903b21764002874d0e960c7c2888749065a145c15f80010b4216042d685d30bca134439f88771a02302c6848cb5205e14f40f7895721f2332425a8361114d0006002832d063e0afc047858b0072376402985d9021a37fc7108e370b6641ec154887910ee32d47eb902f0e7e06e487c80011b2e0f4425982e6821b023c2c58dd900a604344ab895d0b6641ec43b887f205e0bc487c811902da363208cc2a9119e36640b78d50821b0014196831f057e023c02985d9196a1cfc37a810d11d230c2086c74900a632e43a38cb70c5232cc3c68cb1194a14e41ad930323ad00fe6ec8053011e00fc04b858b021a37c470382130b6641ec43c887710fe3f5c81782f1204a43e44678d771b1e05bc6a1410d9b9a084c8c5810d02321ee46ea41198b161d2c28887470a2e35146a88fff20f60a8c43c8fcf1fae00bc8a4851d091a1bc432a859f0e6e35342688d530c5e12d4681410d8426452c0b98d70812f00146d0403f800a36846e68017007222ec2ea80530352023c2ec80050e9a144419387470e92145c109803f045a3f348ae8c0d181e302c40d871b16f21cfc88a88130d9622b45f390ef180500fe0478213007206a44e085831176014c3a38749012e374401f811903723f5c43c85e70d1637a408686dd0f1d0466047821300a600e40d489c1012e37448a588bb054604340b98d7e821b00fc10985830e8e1d240868655091a0eac7e788790bce1a2c3c7410d8e6e145c28886a2812f001418f8509065a145c35d82a923160afc2538cad092605cc6bb4053811e456c04780391bb20fbc6ea8bd9035227042d08de107f634f46e68005066222ec2ea85af0bb20c9c0f18fe504064a24202887d101605cc02983270e8e1d2419690af0f1d014e002832d063e0af4164820300a60df43c682fd0dd62572029c327065a42bc3994039811e1764002833106660c7c1968097007208a40f0811907e604343f48d351a8e35441fa8d430b4a3e4c0298873057a34c46a68d2f04ce1cd23f4c0050662146c199831f0a221424196851707f60fe46d58e2f1c1616947c9805310e60af46bd8e2b04ce357439ac2a7049a2f221f9cdf907f6350208ccd9b1a710436002832d063e1aec15f85d90452025c193810d1a6a351c15483ef0232351445582e91a660b2c5f2410d800a0cb418f86bb057e025c1fd83f31b56386c018896f22d204343ee88ab1f22437c6c945e98c5237822e6c6bb2541078604785d9000a00e41148097155d010e021897f1b45010e0028213041a367201cc1710072001404785d9044a025c18f83270e8e1d2419682e900862fcc6068c0f03c2301c5fd86f5105e09dc19e82bf118a2f9c3d793c68087023c01c8327065a0ba400285d9044a025c18f8173057a37346ec8db31ae2362417084e10b6a1fa201cc08f00861a2c1be878d02e2065c00285d9044a025c28883270e920cb428b82e90072135460e8c2917024d8c5fb40398a22)) (q (ReplayFast.packedGroup 6 0x41a47cc91901c2391204ec661013923ce1bd871302aa036c2e6d10324d514fe1ac8f968703205c7c28f8112e90ab6492893b0a7e23e449a82ad0702245429486f506aa0cf40d681a72842233c1c286bb0d82205c4798f81057e09dc1a58941133a1e0449643818dea0d5419e81a7264623cc49282f50a4e0e0440b8f8104ee2504389901712390ab649a853f11f224ec0d385cd26460ab448349c5911219a2156c1a7264623cc17a81a9034e3bd402182ad02da3b1a483c9250a4e23cc17a88e5867a497c3aa45cd91ca2504483893b122a14a42e64907924a24d449d88e5128224541be87931a0a241c271889691cb24ec48a8529126a14fc47c8355035a069c4e286bb0d8223cc15f834b11ca1e047cb892c938b24ec48a85290a7e23e494a893a8a7f14fc49a48db835206b46e7453f927606a42b7891d035a373c46d853f067a271409d835914573adc0c249c5835206b417482ef06ea1bd477889408e1305e43844975a47a4a9c8f5496d84de3c024b4c5390edd223e29394208e131d241bd8faa8bd317a449a464f800e24022f4d3ab0e76223c0d4817105de010c47c4595855a3b1a16dc3431a910b560b7804380860b542ca8eda85ab0b543848f1680873cfc3848ee2800f0e2c49a8969000e1d1c2bd856d0f1a193c16d80432756274c2f4896c85b715ec2b687470c9e15fc4e289750e8e04a416d8de092eb04a44ba4969800e0c7c0d681a712d228ac39e82be9457001c18f8747035a069c15e8135201125a60038043275623822f4c5e912d1010e0d481a7008637724e9c1a9034e274a4e8c9d11c91289e0d481a71d1e38e41038e8a800f06ac0d6838d066a06640034a25834e4dd24a2c57b0ada06a40d387bf128a393a507cf031e42081c73649e38e760baa4eecef513a3082c77548b79dea397c1038f16800f005400e802301a2001a0fec1ab035a0d1c22a81fd066922ce325834f08a90c961a380150356069c011832508a91fde45988b70fee1ebc9aa830d0701267649d862911c924c62ba856d0352069c3df8ef51e2e182c10380ab1cbd243617a83869087239405f890c90073b4c7688f108b3f0bdc17d89a08adf056c25842d989a2134c37a813b05b10c462a293d285b7267431489988577205c278908684331c9c86441d9814606fc11140938cee1de203cc6e51f19019690e8a25144e189c515403b80ca3a8401d836b25ba08ec1a2832b26d60fcc10c82c1057a06f48c4805713c201e40d388f11a761a1c82286570a2614640bc80928213144c28c84d081272afc5438aab013a4d8c09d84db1569019601d836b04760d147d58f990576277449882bb06d600ec11d834524fa086496e825d0586167c4a7810901260fcc937806506d60d1410c82bb04ba0b0c3ad823b24fa167c01d8f991262253c04992dd07e6033c937856f0dd2268c0ec86bb0c420a3c7ce878f01f6446406e80bd219248bc37a813b11a22a8481988ad11662a54547880310860b6c188842c8adf167c1b5875b0f1a1cf432691cf0ade5102049c0b504ba0b0c2cf875b0476185c34c8093283e1c624a7c289011a0a0a498c2bb043224c44a7825d2611253e1b58931057600ec7ce8f9904763dfc6df894f00963e9c0cc89d092630aec1b5803b1f320d147d5823b126227767bf81c90096005a4e8d05b139a4c4a498c2bb087e086415d825d0586167c498836b0c9a0f4c084803d13f524c615d836b04760d1493e803b1f56470c193803d20c604244fd42bb80763e741b58f9904760d147d1825f038e0aec3f480f3262522a6325878e90573f344d14777820a16f63e3855485770d1411d825f06d600ec8a885a324fa3eac336906300ee268a10cc23b00760d141b582190eee3a8419a421980760dac96e823b068a01241f982191efe07240de82b505760cd402b80791152461c34d83e7206e1cec0b68dcb1ba637ac6f38d870b7a1aac167882a91530dac11d82191efe0d1401d82b5066a015c03c88a9019a27840de9241082a381469d8aae80f301e403f828291530dac11d82191efe0d1401d82b5066a05f40888cde843300ec310802b1f3a0dac11d82190aca19244548283126207fc0cc89cc929b1f3c73d49318432165c0b991ce842b24c4196821304290cb672482171de908661b5803b0c4200ac7cc83451f56012400b403b868a0cb43a3874b06621d3400282bf007623a412f859f04321ba43c6843f0c9908661a2832d000a0af41b583310076097c9b582bf0e8e1d2436f812f13a21e3a01dc345065a001415e82bf0e9a0cc43a587470e920dac10c803b05120a0c08c86dd0d3e1e3a10cc32d068a001415f82bd0e9a1d1c3a489dd0f1e1d448d986dd129a0864002874d0e9608949d581eb021508665528173043127763c68345065a001415e82bf00021d2c3a38173026a1ba497c859f257608644a68aa493a708943df895293a3001419888e904be1a641f949cd8032003c06949c18bc63fd4991497f86b23adc0e149738a4a47e24b7c52506b218bc467495d8d0e418a4abc7c70209254629b8866927f1c8c38e810a9273113c26b49198a76070a467c33d254522ae09a84de914f14e43d4c5230f5243ba2a8c3d510c9126e26e847d0aa2442c24d47eb84761faa43ec23b1fbe1fae1418fa90fd6097a43cc6051f8110a61d08428875f0ebc663425b8d02) (q (ReplayFast.packedGroup 6 0x2c222cfcee51dd212d477345958c2e18622c3c7e10371001e003861c8b07001c4214581800e21f2018c0070061096e003825a8aff001c49f457d800e23c22bac0071209032e00380ca8733001c1cc4025800e009200bc007002d15b6003882e8a23001c2884509800e1fba283c0070f7113ae00387348797001c36543ab800e1a8a0aec00702b90c9e0038684864b001c283431f800e167a17ec0070cd90bae00385e685cf001c2f242d5800e16c20fdc00703f50ace0038586855b001c2c142a9800e16020f1c0070a11078600384ea835b001c1e541ab800e0eaa0d4c007064d069e00382fc8253001c173410d800e078a085c00703c10276003886e8053001c086401d800e042a00ac029000f001c00a801d013a0d34156401d803a06a42f481a70f7e080c3538930813b005418b800706fa06a42f481a70f7e06b417d82b313c6266a00ec1291191005600381a90bd2069c3df809d03560aa439e82d5003a234c17d80151dea3cf40b9859485ab001c04e837d05aa1e4c384819a85ab06a42f481a70d4e1efa154c2a90253007409442a9813a235a0d5c1a90bd2069c3df81ad035502760d485e9034e1efc0d6809d03570afc39e8934813b001c0d485e9034e1efc10185750ada027430680ab134e22da04ec09d0f0e04a61568006813b001c0d485e9034e1efc10185750ada06b4304860b12621cec39e80ab05f60be415f8cfd17be26644c88fab11b60dc44b282ef1292260c4cf813b0139001e0948199000e04a40d485e9034e1efc10185750ada264c4dd873d002a02ac2be40158bd206a40d388b7141e0aa44e84007800e06a42f481a70f7e080c2ba856d0afe06b415e82bf026a1cf437486090f162402003c129035217a40d387bf040615d42b68317063e001c0d5834b069a25dc00a86090c1a02ac4a284731351005618b831f000e06ac1a689bd069625dc0d485e9034e1efc2b68015035a1cec39e932305d60b0c4da89a105aa28944a28a0f0c52123c4dc89710bfe0f1216ac1a905a906ae18b831f000e04a40d485e9034e1efc101856d035606b44dd873b05d60acc4d088b70156461c1428f1703b6261a094c64f035217a40d387bf040615d42b681ad12020d1c19286090e761cf415f838b000e2f7c0948171121517a62f488e093630ce498c49ad8e2649aa4d4c9bd0c5e26c24d3c2fb1335267629588ce932f0d0c8f0862f20f9262e29c91f6930314ec8fb49658e920dd47d5495f8a7625fa4adc13b258d255629388ce92a70ddc0fe48b78352069c45b4941838246ba49dd13f009e12b224fc49f077a4442496c47f0a860f7c06c492583d203e4143491da5e611c4918435d9f9a0d7248ac5310ec9187607a80ef0052057430e42e38c0208ac022822485bb0b8c16e8334801b0184058800c920f0a6c8f9445f80fe117a476c5c70d2e35ba387c70f053a0bb2474c48110a50aee1ac92f705763e5a463caa121de2a5a459c69f0f2521f60bd81e11d41210e1b8823b050607cc3a3834f108607840bd938890870d3c3a3837104763a847fe887c8a1f151442142d786720b5a158c3390561008e287802284b3001412c487782f24cd23e7c3f10f9d210e0ad93ca880b16bc20247d586e2500a3e1c5fd2575117e002845e8f6b06b443b409386f2024a3b9c3691d5d02561a680948dc314c4370433186460cc2029c59d00a51d8e18f88e88cdf18e48b042a5867e0a922cfc5d32519162e259909e85af0bd416b42b186aa0ac22bdc379183514462c5877286570cac3e1450786ea19ba263c34323d911661a18c6488ab165ca164331866214421c0c29d0d710d4e23f855085a32aec07f817f003e49d2153c7d50aa508de1a7864b234907f63a393e0833b0de419a4191870225f2003c1fd000d063e7c791ee81a31bbc3b2401d81fe1d1c00e834f01a23eac0fe915881a30e2c1a980d1003a0d3c0d581a70f920ddc1b9818f0322067411b82670c4224b44a088ed04db14e48d34237803a03fc4599370833b00741a7864108a906464ec8787134e03444ef803d132e26dc19c898b05ea0dfc40b8f8120d6273c00e834f01fe15ec2ba8689033a141c2989242831b0ce480a40d18efe00741a787090f91008e28a845909a1007607f80150046034400e40e5977e00f200ec237120208dc07f859f05a245643a380e51f560d343b1801d0ef6236c13685750ada069c2f486091a7e274a00ec2d111b600741ad83551359007611b80ff0b3e1d1c8ac80e51f560cdc1c2881f102a1d8c49282a70aea15b40d48015003a069c2f4935708ce1a5c30580af13b6155c4ad84e112c9039649282370b3e0b4415385310e8e0ddc0c68191031e0dec07f85e90af615d434491590ada06a400a801d034e106c232851f08ce131c1f2860b015e4d149bb89db01c9167e23482a685a308dc3e442b38b3e264c17c8990854f17a4159817305a20a9c42181a9034e3a2c74782051d210a9e0d3895312be255405f8e8b1d120a9c74842d1835a069c87442b38bd2210c51388e084db26a417a899a846f06ac0d3834904be001a0cec57b0aea09ac344856d035206740d5857f034e26dc46389d5134e277c01e86610e86265c19c829105ea0e1440b8819103a09b416888010f8a1eb437c86fd046e08c44c086910d2618842c2876504ce42e435d80bd0f6a0acc7b48f2b14f2) (ReplayFast.packedGroup 6 0x16960d58618824f14c47d3841b0c96147c35792fb024e169480580130915203e1ad8f7d23091fbe1348fa68fc30d5c80a47d183920afa3d5c3670e8605dc7c28f8105a62032381c1cf232e24ea2ffc295100917962ff91f08b9b1734935455b88fe156a021c2c90502010a2e6c46112c5024e1ba87270125158636c85788abf1b7c2df44c58e2e1c3400e44c18482057225fc47f27e10e561ad930323090e3e323876486230554188431d876e0ee412d883903f64cf493542758a5a203a004c009124d024e2a480928313150c1ef80d909ae06247344009801209d429285230a4e243c48b893d0e8e24dc36b838f122a0c7434b891f09c2119c484438f84ea148c48b8527127a24dc292890f0f0e24bc3c489030dae1fbc1c7894306b60e1440e87ad102e3e0413b86f5072318849078694871f09d429384be84eb130448f8537071e237449b8275125e155442f88691f0221243d78391128626bc83588ef249a23ea1c8c537072a23bc86480fb0e6e1cec1c843958f061dec481885512790e461bd839507223c4c09d923b098913061c788dd126e09d449792f3032e0554477890306ae485c4a183938e2617344b1438f926e0e541c981770a76155442f85010e861d044a1877b12790c3e0a185de84eb002449b846d12121384271891f122e150c3c0847f128614e413a88cb032a33ac46e4275926e0024236890909c2247c3c0894309c6245c48e88ef06ca14e43a1847f04ea1794184817711ba065c80a890284eb0d9429c88bd0fae1db448c86f5210223720e1c3e110c9024e3bc86750f2d002e04987968013002448f8927001614942918527121e245c49e8747071d002e0e18903124e002c29c8743072a0e4c89781770981070e493800b0a721d0c1ca839306b644bc184901e8017250c0058903061e250c00589030386249c13a88dd0a76210a0e1c9270a4e0c3a005c94304ea2374493853b0012247c2ab885f10d23e143d7800b1196070c4779203126d002e13a88dd124e0d6429d83850616002c3f04275832e240c1bd8009123e1514493855710be21a43fd87af028a037407d88ef04ea195c3bc8713126d05161bd80da8013051448180090983065c46e40098012249c29b81770982250c4179130898305dc0a289030012249c29b8395072644bc3a0830f8efe24f20a2c9270a6e0514004830f1286210c25f430f8e861f820a2c009124e0c3c4a18145103e205481c430f924e0c3c25fc93d0ef624da0a2c8dd0012249c4a1874306b61eac42586f511f6054c1b9915f27da23d2005c52508d6243a004c0091206249c293893d0f1224da004c92707220e5443e8849097e14dc260855710d21ebc4378523122e14944878527127a1fbc2b0800b0012157c61382cf070a05141ad87d111461c0a43ec88d124d21be4938523122e14944878527127a0d6449b86d71f4e4bdc473430f8a6e0c3a425c53d072a0e4437f930d20d5210e3a087e0861f0cf42938741072a0e4c897830f203d1f861ca839302ee44ba3d5c537072a0e4425f87e10f560c3c45f47ef86720cec47a87ef11cd20e64298483055920c686982ac8cef19dc9df482f872a0e4c3a1853d0a011f861ca83910fc10e3e1c78696901f106c853847f02fa05ec407815907c246b2407c129002a0ee4254438f82f605f41c783911c3238241f083b900291fbe3728fa68fdb12e486047e18bca212a3dcc29522ed156e1ea855a8f3f0cf44be47358c4e233a384c0ab02e91c1e2a391ac8e0b0d1482647018a9233fa374c1c10bee08b2365c29525a6069c8af42a98da600720c9c2a9032519b67cf81fa8c3308ec18c829b04c23ea402580148c1b231c5464579852a15e22f4c1bd268114ae29591448bcb0e4c1ca880e8b6318d400e45ad8d2622e48f54411808e10442cd8f150d2e0f12249c5390a762eea15ac5550a7214ec5e342ab8a4a45120efc4b9096a3b920d0c1a10c1a1cf42e285c905563c8c7908f1d1e2e077c76142ab8342183439e85e90b8a16b41558ecd1e7e3d5c7af8493041644f473781711dc50aae30681a10e7a0aac0358ec71e6a3cf4249879e85570684306873d0bd2170c2d6820504160b342d882ab056a3bec0299125052a324215ac06b096a42b441a883910b21fb4383870503ca1aac3308f5c855739b47328e4103bf124c15581de8343183439e85e90b8a17242d6866d00d61ba40d0820b059a16c4177816f1cda179473241a18dd2183433681a107221cf42f485ef0be217ac2e185650b5a1b2c72f8f3b1b963cd479e8207217e12d43558ef5106220d430c89d71f9e216415a90b30e023cc43b386591fea42e47d3858d1e7209641c587928d9717142e486ca8dd319b42f485c51e7e17142e4820b0d9639ba336c5c50b923c8c306873d0bd217bc2e285c90aca3c5c33686cb82de0bbc02185b08cdb394c02f866d1e423c743cf848d091e45cc4b8466d842219b477746a38d4639d41038f088d4708141058e4c8d0b3bbc1088f268cdb017c108879f1de612342478eed00a20f1230cc04f270918362e385c90bd218643068e628c9f3e9c3c9461d86423eb230cc5e90e7a17142e485c71e663c6c7a68205059a3be42d88053224a0bbc14a834b02de0b02306cf3304163c6a2ffc81f102a14e429385548bd317c42f78aae8bcf189c4ce45e5896a43ac85645b18bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc813409d855a246a012c0b70836150c80282790e661e543cb864b1f4e14c48ba8445004a027426b877503f6066a012c41b07c20094357444582f64c12012c0cf088a00942e6819a84f3193c26b864f22e20f541f0800104f21abe228891a84f309e40cd464f8e261cdc327439393061354908848512bd09e6067841b0a8605e41c987930c963e9c7e2889f215502767d39175243e192c0678fc50776027437786af09a102de23d83d5016e056c873827909ad02de23d83d50a8626d43ca8797069e40142a884d70a0a145428c8485090e1c8c3ba93fb0ee2119494088e703fa15fc3b280b70b32027443b49b588f6401436ad1a9136a1c4c3c9438f869e1b541c749b789c62d424d4c34f0bde1cf44d449b5869e0f542a193e70aa2135c28287370e2e26a647387649237246c0638014934f0ce43f049a1847e09920cec749047606724cfc46d14bd26763538f1e93374a042bf49998a76296a4b2cbdd16f6162460c487789a611ec24388768c7b3b544b246338c6618f42bf869924d5264e17a82a693230a842b881fe930f0ce4376482186b6217c4108868930714148a9461f8c3e00721e3c5650b8a0f1c20a497d83161c1a4bbca81148e229c5374965852a0bca4afc6490c72007248dc91b0029255e293852314e125269c28cc10829251611d825e92871b647d3493fa596502424284da90270a543948812927b255c2ab493b8d4a099249bc35b126b0d946344931855a121c22d8864925f17bc2fc801c83270ddc0c949278d621cfa3e3c5570f8e041a48fc69708ce00021dbc47f079613141db9166923707546d44917890a1ae2487ce6910c9242e0ad915492130f8426b4905837a026490544a187aa1282481c4852105222e0ac888a92033f7487748fb8a86219490984d091eb150c0bf88650a2a3a7442f82b491e306ac28885f517f923b629185251769238623f852d1bad222e0a7801490ef00c420a4845832e0ac23fcc89b05621f9e3c48b5a8ed723343b547a5837a3e8c131875b257d1b0e0f393c28ac707d428d43918fce10aa158c2b111361e1c5ad42d3852a21dc508815306e62cb46e742b185a62d5a0dac54906f605e43a3812710a6033c0638483064e07ea092c33906b60e1440b8f8121823e149a888191002049436181b505610b4e5ac88e111362c841698acf108a2d7c29c835b28924bdc29188ef102e20745a58f810f5a09dc3b786f50cae2d6c44d87470dae158c54c8391122a0c5c18d8ff287231b5c1c8456382f203ec2a5904326521cfc770920911d90b4e1a7856305a614c43258795201a3ddc5af87a52632148c5a547a586722bea169c8ef16be14e41ad931901aa155419c865710be21a457d8f810f5e09dc1c386f50f4a2a6499482d316b51e967c28185209204ec8aa8b0e8ac7222c7d387950db22bec19c87f885a708ec1a786d925b60b04190829703670acc14441259f0247ac2db86f9027a06cc2b181250f4906ce19f8f8123d616dc7c286f920920b4c09e82af036606d43d048e196b61dec44d484586761fe65af88e115c910b619d8525017e18ac47a90f109ee10b442287af0ff223c247ac33b10c221a43fa87af11e3094c18692f684a702fc315825291df149459f488b967e149444548e78c8e18dc00e48e18a72203a46bc601275922e685e86b52299226e0068b5c911f24647c2885f0a7643c2437c569223519961dc84ac801b00341be889a801b2d5c0cd800d164217945af400d964200344fc8665267e22e2332cbd10019198e0a98e570e2a4802006cb571136235c0068527159e21bca248b5e801b239c124833d111e25541c2881f102a205c7c0858d0d162b9448d886f16be14e4295876d0ede1aac3328663001a435a46bc89b11ae2384473c35715c9238619e838510323e245ac8067159d235e0cd879711ae226a46ec31d0959235e8ac852711162b945ac874906f615341ab888f12aa179c35d8621167e106c46b8afb0d822d2c296885309060c7422284ad019e236218ec7490a9a214c24188e906f60c7246bc37b0d960a0458788dd156a235c95948dda5b606f489a82c3052e23660b681fa9137226c59088d90f1a2d6a46ccb5b16ae23740cb88d8907f1fc441f48d98f06236447047a18f4220fa470cb5923ee2b3a46ec527032e1e0c54c8dfb16bd236e2938555109e4782365c34b02f20a540a9837314224a0428386ca91af2b9458781db1569222e5ac888b16bd234e0de82290e7a0b0a467c73b0bf6232e12d926a9193054c2b947b18a761ec448c489b93f22c840cb889b16ad231e2ce8b9291372b942c48a9891172d5c4d58ae48cd319a444588108d8f1b1c44d883c910f1d2c7fe400d910e2042004c0090019067e004819e8f4b00243d248118012204241fc009107d22fe00490b88ac700242b1483d801220f23cdc0090f351e8600487a091732cfc4418ace8eb314a43608758916f02fc74c44c78462131a451cf890e824fac451903486ff0cf41ab837f10321d047cb8629046240a4451c4f5054921f6292944890df1e045ad486d8c023f02395d27d0e55212e1a08d48909300241a183670a4e15547ea885f10c23e047c490c11d021d5c35585b70b1a188c4364843867a257a0b1c1e702c520be14e825882c7058c06e92a484e30d9c0bb87430de60384118900f0dea09c230ccf8123bd) (ReplayFast.packedGroup 6 0x943c4878d0f060b7406e819727024d9499385430c9a11ec228827518263c7c39d879109a2135c2d5813b207e2344448867101123992338c1a11761193693a863991261ec487f89988c2f167430542dd80fe00943c6878308f6150c20d82dd0e7603f48b88ee1240e171c48d860b207e033c9be42dd804a1e0c3c6878900fe065c9c080010a8611ec13a861718264c9c1a38f1f0f7e020c022943b015e3b840ac865721160b7433886f5017a18e432686b109c61f1a358cc6d12963232326cb8d1cb6321231ccc130f6222443e34617982636c444989650aaa1ec442f8bdb17c62f5c27185e9a0923cd22bbcb8f0bbe31b2289d11911261ec455340fda0de461a03fc001004a0d1c03f823b06d603f41e986110a26033c063888b0566121c2a18e9b09aa0bf433784c48a270d1c3088fc3128a18e40df84c522e20aca1e9c36b007608ec3c4878d068e0a7c4e6905b00264eb40ec85750bf6079c310864d005615dc150827a853f0dac11d83471f8638344a285a30c9a0cd42bb8617277e268c15081170436053c0ba40fd86d608ec000834720c6009c2e781e901fa0a7c06780c71236222c2838e9b02ea257c91291ae853f08ec4a287eb1b5206fc74d801481fb08ec6ef802706d600ec00087890f1a0d1c110829f0bf60e9c07e91ae853f4eb482c80d3066a008435893ba84430dac11d83471f86168c07ec3d30c9901fe0128001068e277c03f829f00da065ca029047010a03f483385a31f46097c31c817d0442086c262856f0e7e1ac41c58334853f0a7c03f80a313be026448d8173029e05ec2a1841b087a4d7a14fc07f02e601fc05189df0132246c0a78487004a0d1c08f8329053e0994845895e8727098c12f895f0652245a03fc9df004a00043c4878d0f060df403f80dd032e286c2a18275073a1cec2fd85f10f220f141c9813b182623445458c131f9226ac54e439d832e286ca028347239e08b4115813900ee021c0ba87450716249c19a407f93be00943c68783068e01fc39d839d019e031c44584d722e20f8448d439d8be217ec39d873d0ce219bc20d9171003a481c24286b9053a246c24981d880ff00041a391cf045a08ac9d681c1073a031c12b888b02ea0e2c283891b027207b403f91ad09ae144c2f4450782f61f921cec22d038208ac8e780010f121e343c183471c1a0e2c34b839d0a863f642838ee10e2e19c2507d19304c5278e2d3851e93bf00943c6847a925b3f6483284d6924f056c100892692131a8c72c489397062dd44d58b7e8f23419c03a89088b4709942d1825e8de3221c4af4671a1461a244af89a08b4f145c35b83348a0f1cfc2d38506873b150c38d873f0a0e1bc41f0839d02c21c3a2fbc4850d6e4a0400e45e9898a4fec94042dda352135c1f080ae82c305840ea82dc8a0f224c39f44939fb21cec2e48bed09ad0b56249855510be3e1448c8bbb13562eda146c5f727b909e61a08b28832700c4a1941678a8e05540c94025851a09e401281bb02ce1e9c09a879125ce2df4496416784f2009416a819b02ce11b42f442d58ce211a4236932e80f314bc03c427984f200943ca819b028a0db43cb850705a9276622282b293af260c4738f7682d305a40b0891a82330c8c197823f1026046460f475b869606f498f8cd90eb5275609a91dc91e30d541ab8a308ce32df41a5854311e2422c33883df01b205540ac8e690d4a02124e9c4150d4a45ec131804d20bd1d6e1a592548bd306ec0aa854706961a9c34f8bbf0f2205cc3ad876b0bd250eca1a8f828eb719040aa90811306135c242824707be1b8c28842d582aa29dc0fd81c725b6233437182d50eb64a6c2bf926a93a31a842f5861e84cf099c27183ba926b1dc449a49cf8aa211ea496c92d0a2126f61ad8355174d26ee2718bb082cf3a9c283834b052a0dcc0b391f3180207ea49ec0dd127a020c0c5850702e926e64d4873e936f2c647528abe936b2a7448c8ae892fb14c42844953936e2cda49ac66f0afd227e2928b0a903711fc40d4891952e138c54948778a4e2ca23bac523163d0ede9bb8717076d125676584951e8516ae97e82628ab7167430340db8476254a012c19b004a156c0cd85ab004a000406d879102f2150c2978155284d1cce4d88b708b570514012845112f9009601284690b5518ce025905a8b57036c59380250b561df45de80db16e226c458045ab83360094236853301b61ccc3c88145004a19d493587230e3a1444319865502aa05e449881cb0d4e16aa06dc0db03350b5e4f284bf1db9036e06d802502f211b40008697004a036c23f881b125a24743c387810a8605543ba9081235a1bd43868fd90a224f7488c82d7165614e443b42d7a2322f4c5778b05157e2c640ed82d681b7036c0cd48778aaa24d46f140db804a11a4012877502aa11b400087870a661a9434f80db211611b40bc854327ce135c43285110e6e39a449881cb0b57098c8be85aa81b7055484581790a86111c228851f099a036c242873f062e0c8c28885a704c11dd60aa908b0e7617d484084850a211b562a180010d5f09d423d464f8a5e10842118029025212aa2e6d12911cd009601285cd0ab6066a2e6c19b000205e434b847a84f3066c0aa86d502aa09e423d43bb94e629b44d58a3884cf28d453089ab14b902de067841b069e192c7d385311f8a22441dd82670dde)) (q (ReplayFast.packedGroup 6 0x286c000828d0173222c9a680b913c524ee03b80d92732156a192c543250e45dc33d8329053a168c192493982b605d40a481390f4a1e3a411c887035517b635085ed147209922fbc8cd1f450a36374940501ca07b42fb85a70bda036481041ed8a8613540e193fb104505262a192870e4e440a08fc5c50ab501760f680ad000201740f6811f0146026448d817b0d2d01760f6811f004a052449c80ad068e05c423f838b014605cc146850300b90a3605190950e421ca40d589450436417a0a4c1ed023e009403f89390f0a11fc05680a3013205c40b9892d051a0f0c25484ad0292260c2e8939e8dd71bac8c149398c8607b2037c06f00e646b2321c0ad08f507b608f8025071601fc1a389391276291c32186e9275205a40f687210e5228e400e82650cde031c34d8175246604a2523c50f0f1e1d1c51ac54304e924ee49c807f023e11a449d4a2582ea070c094493b87ba383448f43dd819e031c4458175025224ec1ee8892927746b426b80810a8a174c9cf89269273047c49c893b0dd2056c23f89498a86219426a83df0e42144249dc47f08f6056c2a84939823e01fc51289390c0616aa49cc47f0b56420c2f985fd081a4184921842119e215fc01487509207003c0df8909045a1724111443d8a8a49cc115825d8f82156a08fc25d023e10f4448c15b0146224221ec25d08ce10f22ebc16903d910f608f825d004a0e2c03f815b0876190c353869f0dd24ea4115866f03da07bc481443b8002106c2a1815b02ea0e043c785310c9611149d4891b027206f48b543818a864a1c3938938823f0e04056838104ba00941c583470002028c04c817102e6246c0bd84870a86106c432851f07be10ec21e811e87030974233825d08d2097403f88930a863b842eb90610b9e4c6c484425d804a0e2c03f8347146a056c12e80ad014611ec352905f0436252212ec15b07160d1c1c085170d4e1ba44e9825d12760f6c51c451782b60e2c1a383d50aa216ac26b85050a2e14642428e690bfa1c9c40986ef1b6a1d943c74a39865208fc17689038e420072344c689003a490c39090e28cab150c94387271206096a1c0c47b0f161a9c37480e50caa08ac0f78511090a0e0251ac02507160d1c51a80ad013205c423d8001125a1e2c353869f051a4ba4112853303ba243c2a183df088e17dc28f4a35804a01fc1a38a25144e1a9ca1f89d2944f0e2c1a3897102b2053c4ef8005037a06fc3a281d5066a169c08d9082944b11ec353869f04563f64507c54308ca39a4871820109a5277e11682230be63fa24dac5fd037a17da4b8c3d509ae15448308e6883db0bbc176829b03da246a4b2c1bd0ed51f962a2838b068e08b411591cf038221d449a81f102121f92449cfd9120d224604c889284bb2244350825d045925261778729128b0a34174829d0a21249e7d3878e823f098c13281bd03820ca40ea85f7023d24267f4855a920f37242ad489382e6241c48d43818e420e022adc22b0ab6088a448c34702b605d402490c520be00840de81388baf08ac111859d216915d60ea8574844f136c24286b70b4e4a0404382270bae07045ff482b868e098c12f8649065224d448b825b11c51fae24381d50b4d18ce7e1863304c11f962fb84da8f2302b49cb4763a70e0992351c9710d62123c24886a322fe3c34736820b1e411ac67328f3504163c72351ce411d8e082c76146859e6a3d3c1068f1c892b12547aa464d8e96257c3b143d392121a8c342421187a60844484864d040a39542478e5c8c9b39442478e4a842308441058ef31dde123c77643d39e160f4c35182071ced0f4e7968f27091e3c92083c10707a6242432682051c7e124472a464d9c96124471e43d38422082c7778ebd1dd9041e08383d30d46081c73884911c850f4e79383d31d89041e0838ec08bdf14642fb43d389223c92083cf0909223c1a06cc07700da08aa03fc02500fe041c23380d8844308ec1a391b51f8503661e9822106d600ec11d834707aa03cc73580d920b64314025804d04c2188401593a70bde105206cc54327ce08ec70685a30b4e0bf406c928e87a7088430283d3015a0014116422188ce1e243c68221139a009c83185cf06d608ec2a183d50cfe4f9c735801d125e4c4c0e092b88a273a6c00e410780fe00943c48783068e041c06e85f90a860f549f38513010601b4042864d12be05c4845464da23219c43bb451380fe119c03f81070bf2037432680250f121e343c183472232144c3389381264e3c7c2ec873b260246a4042813b0c42155446888630f5a1a5454e46939e3e08548ae8b2d129117e60cb80248bdf1cf439d85f90bde0b0c2fb9082820f193403f80250f121e343c18467032e4e042899327020e119c338911907aa3c7c2ec873b0aaa420c42f88631cd23e143d686570d2626d22dec04d076a283a083c0a50136020c1ea8467223219c42de8865090e041c01845bd829e222c083c1d523d202f42de81068ce314e429d8aa28c9b01fc30280ad0b5708ac16ec22d0a860f54233841522f611fc8d68201210501fe012878d068e000403f82dd047600ec1b5864d0b561ac433884570a864a3c06c86b98a32169a358c23b0e36056c8b88175056601249f9467188c220aa326c23b13c202bc02293528b57418c1b5803b047611ec22785431cd609d4989801b02b205d216ec07f0002) (ReplayFast.packedGroup 6 0x98216ec22525d207042f7857f09a90b562a284d109a615fc0ac92470236266a14fc47b004a0a7c513849305b90a7e012847b272e289a13ac17102e6026413a428d82b2070a13ad1f31235088614684d681e74084833825e81a344dc26b405d8e42017203fc369110d01760ad84da8047008c234802500fe0174011802700760dac1a380d101cb268c337823b0a86034c9e2878f250e15ea069c23b0c224f240f5851305650346012807f00ba008c013803b04760d1c068878f0e8e14c49e293c90a8611744ec40d18d0e017205bc1f301a21d1419a4027a0c6009c2e7864d007608ec2a1895d0cf2106c13a878f016e14c49e2844503d2246a011c02500ba0dac11d807f068e089c011815b110e0394069829d11ce06ac10c878e81a7017401280230476377c013906302b60394113834706d6221c01d807f12ba19e43c7874711ce42f49b989830ec9008e012805d00460a74352802500ba008c14e80d3044e0dac11d807f0f1e1d1c0fe8761068e00ec11d836b0b4e150c22d851f08ba268c079905b00264fec26840f381f203cc2a1803b06d608ec1a3825f05aa0acc110888b1d3607ac4c44023804a01748318679004a01741b5823b044e01fc069878f03fa418c01385cf068e00ec2d385430cfe0a7c4e693130046250400e8fe50d6a1342011c5430e8e1d84473851f0d6a008a14fc74720c63f0c3b084490a3d034e012805d05be089c1a3819d0efe1e143a4803b1f42432407993fb0026034c14f42df804a257402e40e583ea039216ac013037e264214ec23b068e18ca113c02b1c1a041e310923e81a30a740fa85a4816b1d1c05a40b98a86135c269890f05be174c28c8e3a816b14bc853405d844e02d403f846d020e1e3c02e847f06a6420c0b68171040214d42068f1e80bb009405a8197020e119c23683d5044e0e2c02e807f068e2ef415a88630f8a02e406e8a1b1742041404180d102b6135c349872908c90346012819700fe2ef415a88630f8a0374082808317424c9c068850f1e3d0346012819717422ef41a3813b02e24d3416a85a304be1f8c35140b988da1e3c3a383d50172056c2a8890f09ae141428c84851b6a41bc40980d081730ad442f8f8508da18e409d80b885ab0b542bb40b98172180c9a8894b178a19845cb4107816a11b4113805d00fe15d4993810708fe0d4c841816d02e21c8c78f840d26fd041e02e80b50aea00940cb877f08ce11b4113838b00fe0d1c05e911916a2180c08380dd0d3e2e5c64d835f200d1a7e3d88a9e820f150c993897102da05c408388c71e3d18e623689708c0731cc3d88ba48b7b239c13242d19b6a075483791050ec9089e03f805d004a065c16882268a6b11fc29a450f878e119630483db8b2e4df21e3c3db0b8a135a1c0c545250d02f68bd85bd223a417a05ac02500ba02f419280dd000201fc2a1844b078e1e2c3bf860f08f637dc29880b5019e1114156801500ee3c7c1c043c7817a009402e832500fe0d1c1e3878f0d4a065c042850f00ee26721e3c025017a115c2a1805d064a01fc3c292870c1e4c9c78f860287030b4431c40bd80ba0f1c0b880bd0d4a1a7c48788332876098a05ec3c700ba05c4012838b0a86000403f860f08f6106c13a80bd02321e3c7d38df7208220cc03892070386135c3df90a320de14648308257220904662a18381264e1efca1d84650ee2135a05ec05d078e150c000847b04ea106c03f860f02e200941c581970e0a1e3c7d38df7017a410441984390dd2481c26b8e05214641bc83086ef02324412382c05d0a86000423d8275004a065c03f877f1826089a375c83328764db2374cbdb11f22de21e3c05d00fe00941e3878b0d3e180c4ce915d141d180e93a8197044d0f1e012838b0a86000402e807f0c061e3c23d841b1bee3e9c29880cf018e09d4222888b078e246c8ae9327240e428c83786ef0232309438242d185a22a1a301c05d00fe183c012877f0bf2143c78f85eda64e15d60ad83808a1f49d411343c7819e031c48d888b27dd0c960cb9364844f2f843d88b808293149c57640b9978e1ec464e405d804a01fc1a3838b00ba02e40368197015a05c4a029047010a419c0008e0d1f46097c10d81ed110e0bbc0a48729128a239c3c741ed8b4e07b2072c72905dd02e602e8025071601fc1a380b908fe065c11386e901ca11b4192815b12910c962a19405143611fc000827517420f0c70681ed02da4d3437584ac844f065c23f8347044e056c287937b03861e3c390872911ce0212113c197143611fc1c583470daa1544841807511164d34042906713be05f47d1811b04b103664af857481730174012838b00fe0d1c05c819708d2119c06c815b1276047e04290670c960c943c740d99126089c08489471aaa047c06c4227878e115c44980010a86089c21e80770ab647243e0921f124d10f6a02890920ce40842b88fa32801089e2a1822b239e355411343c780ea10f44548084851b121439640b980ba009403f8347051a065c50d940517420f5470680b91272180c4e940b9832e150c5d08a1b07160d1c1e38075269a277c0428fa3000a02e43b08532878f0f542a884d71aaa0f1c11589b504450a3602e802507160d1c0cb8ba11c1a11ec374828d02b617b406c822b204202140f78822851b00941a3838b00ba065c5d08e0d08f61e2c07285330a86))) (q (q (ReplayFast.packedGroup 6 0x14e01581071d4101160118025032e01143c2858f00a6347416b8a0280bb150c7ec806d10c9014e02286a700ee05cc0b88025068e011402e806f07161e2c3c6854300a64cb414a915d127d014e02280250f1a008c3c58957032e014c03b8171068e017403789e7140601c43df8a0911ea0f54a1d4077808a2efc02e406fa39e06f49748173057a0a54038405d80460094022878b00a6280c0cb89e50f1a01741ea8a5f12ed01761b38025004601143c589570f1a267c12a8a4b145225ec09d856a80a700943c28045808a014c012834707160174042932680bb01bc022805d0046347403b808706a602f40b88f1e810f01742a1804500ee1e3c3a386ae80ef01bc02e847f00ee0d4c84181710e763c7a03bc6d500b901be02280231a3a014c03b4045804a1e0c02e854500a617b41b7834702d2008c4f387bf1e3e01140b8806f06a602ba042c15b264e457405c936909ad01d69c0932680bb00941c580231a3a014c1a3807522ba4c9c0ad8085010e154405c8ed500b9021e0118053004a01d49939381010a28640ad838b14be4c9c8ae834702120c9405c408580a617b403ac0250716008c68e8053068e01d4042878f0e8e286404383d5017a3c7c3df809b02e202940ee855109ae1414242848700ba0b4483040bd87aa150c029906d00ba1544268815b211101761ea8025032e008c73480dd00b9021e011805300ea28643078a5f0d09021603a8543004a0e2c0298023010a279c05e8f1f081a021a05ec3d5004a008c68e819702e2154426b87710e4e39a406e8a09037e2662043cf1f0f8218242cc859d042229ba042c02500ea014c011860f08f6106c4f38f1f064a05c408c4075810a119c043405d80ba01d41b383631481021e0428053270200943c1838b004605840438a77004a0d1c3c480bd0046014c3c1816107aa065c2c785431a3a0eec2aa805d10be03cc01884231d3a280a079cf1f0e7a1a8c10840878a860f549f380250f06065c01183471406279447d8519090e1adc2d39281047a24bc0188f1e810b008c01281970f061e242a18d1d00a60d1c079847b0382017413380fd010a0c940b986eb1dc10216042808701ba04ec46840fd81fa1a120e0cd1d140627f44f983bb1356138c51f88a7145d06fe1af8363146105a62a2860f0f8218242ce83db0b2e0ec42cc8261095a1e8c11e90c482c3285c5068a15143a047e29289aa82134c9c6869099122201ec05c40f3a4ea01da06cc6610949021e78f83d32116185a042c5431e3e03f439d83d30b3a182c1ef90dc80ef285c50689ab143901d64cc805c80db3f644c7405d940e28144d58a0a80a7014c233805c80a7014c02e8025068e021c042819700ea01b408f4075832e02141a3807500ee047a03ac90700e902161a3836901b215bc03b81ef010a419c079895f1d4220ba06cc71b03164b94177870f06520a6c03b81ef27920362043c053010e01b40008025068e0e2c0b88197280a40848338ea11f4607b2043c00100a6017401283470716021c449890300ea01dc6aa8909075a172421e91cf0a8e062c3f584da80eb0e2c0008075044608ac2ad878f037a17147d381092739021e012878300a603740118d1d032e280c4f283671331014e02e846700ba0094029808711220d1c1b481ef02c21c6c523843a82c3175c06781bf045a45b41c9408780a601747ec80871fda4bc2043c05300ba021c0b084930b9245b4493416180a6017411691cf038200941c583471fb2150c77085cf1fd217bca034087804a0e2c0298fd900ba008c3c185450efe0a0493988750fca07c4303845507b60f7452f89e50a7627b450087a913ed014e02e80531122088c11581c1037e083c0b482ee80eb151403a40538a86017401283470716058402983df1dc2172c26c4053804a01741a3838b02c2021c0de81c10a86008c2f78053032e05c426a86f51a3a280c72d89e480a70d1c1c58161010e06f402981c10a8624d4471867b02e20b72043c543044a09641a3916d1f4e09743c7873b0726033c04c808684bb45b41a387831056181c0678649233e09d20b0c5430456058412cc3df0b863b820b0c22b0446070410781bd037e150c2f784d509a201f4043d171123501d6115878304b9017601283470bf201d41b4805d1436021c12c807701e61d140028ca302c246a212cc0ad044608ac9cb81c10be60a7c3c78ba105a9021e2fc805d004a0d1c03a8369000209640f78077010e021483380f30e8a168c44390bd011a239c10d821d11c61e3c9bd839c84b30174012834700ea0da42fc825900da411c0b888a520ce168c25887290e4e0b543c7425980ea088c11581c104b10176321805c853f150c943871f04b501760128075053e11ec1a3836907aa16ac2fe805d02b602e202ec543250e096c242805c853f009403a82230456070414f825885ab0b54390801d11ce268216ad3c3183e16f214fc22b0be64e5c11181c1068e150c1ea86550f1e1a2411f84210b2a099491f80b50a2d096610788a480eb17e40128347053e501403a8077010e021483380f31fd21d147d1857105420e2c12c40758c8617e414f8a1b004a0d1c111822b038206f423d939707aa17cc22582d50f1e112403a81c3071617ba224c0050a8602143a288e70ec24fa216ac34706de17bc16a407180e205c4496429f8c860a7a16fcff521a2) (ReplayFast.packedGroup 6 0x1e04263caed0bca2bba032c06504ba131c26dc35720322c0a263c06504ba0d5c263878109b5131e1ab84c709b740645b544c786ae40642348b732232131c36f89c11a0a1bd45e944c798262d4c26e90750dea1bfc3598b1680cb131c4f684c713660d5c2728a7d070a255440f8065102a13dc479889b04f2136c53644f786fa1e4a272c9e9140202dc26cc46913e9131e2638aff0f022c0c2f28b04898f13643c0943d11fa206440f87f5102a2b4c5b584c7168623cc44d8279169e136e16885e289b30df43c984d908d250f447e88190fea2dcc56c84c71691136626c889b0a7250f447e88171f0241ac13b86f50d661f842938b1689b314e41ab854702aa50f447e88171f0209dc37a90951826405215ec68b135609b42908621087507c60de834b057a44d409086bb03e1134629c89ab234e203c2918621066e0cec8068c32899f14e41aa833d0a4e463c99d88e510d6163440b86131f0209dc35586fd0cd1132e9708ed889830d043a087d886eb0dd438a84b1829a4e92252c013001e05aa24dd26b0e761e5a028c0510785124e3a385831f3a03ac2c0448782ae05340854465869a459214dc0e7244504b614d812d237500d6238803488bf0a5497c860904fe17143b94035833200d221dcf770f2900d6235803487a719144be435d846233ec91c8eac8013002497a40878676021a10cc3a11ec5077619081b786520a644a741a581524f6a0c7c33d05ea228c8bc403596822c8c0d2803516c20d6c2f38b6482133f34734854306ba243a01ac035164502160848498806b0694042818f032a2a6c55b803507362c449b18ea516ae064640b813d8c320f4a01acab7032a2a6c2a0892304d60d6c07f8f95036e2b441c2881710323e147c087f510024d440c390c102761bd409e915515fa0bec0ee8035100d063e5b08195153615041ad8ab715ce198440791ef031e0c1c46087ff04e608342d64085834a117c0c8846480431b6448280850042137a0c8c219032a2a6c588936316ae0e0c57e833905ea06421c1ca77010906462a1834f06b606441c18817222a121421d40218042116a232c195153609ac232813d86b62a6c7ca81b715a22c4497b881710321eac3fa8841046a04f2232c7d50652201222fc1a5032a117c5b08195153602a4573854106b6198440791ef060e0ce44608afd0ffe4e348e4445f95ce2d847ca932b101d07261a7823b04c23ea41bc874925ba07241f986830cfa1474285850883c30a541a7872503c204343e8423f847e4c3a22ec37527a1021611d808483ab0dd4757915f03aa1de222dc12b02620052042c905010906965918195034a2a6c5b08b6506b23dec39a411182221e9211ec1bd0bed03a611e80e888ab4b8c00a41a596c61dec5b341a3834606944064087a3c648e404341ab8bd606ac3b144218676323a0cfc35705ea0a444908086827b3e0486091eb0b6e3e149a8923d00c21be409e87ab034608cc0cf80bf00110eee1a7864712810ed65fc863112990bce1ba8779244e0bca199cfb100cd0c4e120801485c707ac91a41c7867647e20b1c36f02c505760de8749069625ac11e8375052a05e494081c9038e07840ae926b0c7a258a0fec2410775059614a837302f207f411e834b25020592157c32906360b0210cc23b0fa9078e5788adb277e2aa20eec33903623ab418982ae800f079c17180071bbe13049ca41658db249ec9ae81a702ba457a0afd06b151d041e0f1833303b900d601a8106814f151c821821921921a1c07d924302be059426784cb08f6108421180150afe029c1ae828a814f0ed405385fd082911261aa9014887b0cec19c8a1e887708ec7c090c10dea47ac32b8f85247a03749a8813b05b2237c7e688e72536250400e442b890a1b221eec67318410f6e759801c87a73e047c2935112ea04ec98343bb86e241321d6c0e7018303ac00a400981820022022c00500890e9656291e1162d0e8e4868a8e873b0cec544439b81da160a1c9c62b23390c962728066863b1e145b840b98a4a02e216ec0bf1511098e1ea82d883ab173c96741cd8dce04dc0e641cb8216239c1328263047e07540e5801c85b33e047c285431d3a4d44860851512b50b5e08692ac85ab27ac05f8ac0833f09440cf842a83e314dc0f842d182f20c7214fc3710d850a76099866484f313744a842758e9623a2133c359137900363a7800c84bb008c3fc42598f7a117a113c0ff044d089619d939284370d8416c421186761fda0f8c523093507be1ac92ea83db14e41cd41dd869615f20e0c2130f9506fe1a786410ec905a61ab835b06b22e620b0c33b0dd9046619e8b46822f14942918d0a822b14945704109874a0e8c3d04107822a002205bc357016d03f6313895481e704ec2b940e5998a478461e40bda2560e1205cc8db23c218bc27b9194816f18bc4aa409b98d62ca2043c33b115d02160858fa280ef14945e6406f96fa1b7400e406d8a8602d48d04025a87a09e46174023804611a40124045847602da013c1ab053a19e48314025804a008c022867920c61a9414e4023804a011401382190046347403640278046009468e8027008a01b60cb8a031bf62792013c0250f06011401d806d004e1e0c1b583470d0e0392036c025008a00ec11d834724fe1a1c8648fa1053a268c38e862100560674150811702364edc12f821b02e9)) (q (ReplayFast.packedGroup 6 0xfb42c683ed170a2e644c58b948b4f01842cec78315d50fb63c48aec84030a548e88ae283f306f4991413f9ab6450a030c061008604fa0aec33d0a4e05720d2c13102e90626293853b11b60d9c0bb874109ba11f401f8a2912f644bc31686230dee1bec06f883e82d306940548201245d057626e86ec827f2a2c4428ade80c32bac021857702ba0184576408586b2404a030c34b0db2250c3bd8a8b00c204d48e8852f012a137c4e08299135202ac384873f0276479437a8f1f210a2f8a030c77b128604543c38a8b031205a41ac853b02ee04544758ae315d22b945778ae10b4a137423e82790e86158490c825507da292c89788610242018409f86f70df619640598847010905a612c83590a761dec4a1811515de2b8456e90f10bbe252c72d885f0276195c37a8f8502d1062629d81770f0e250c4c28c7918fe31dc878885f10c23e14423877b19021d0c1b393511cb63f5491e813b00c21bd432b865d0cb205a463d81f909ba11f437b813f0ac244bc09080b3010905a65be818913ad05762bb8aeb0086167457685e3264644fc054922f02761dec03c809502d205740fc4169971605a45c2459d8086167454545a595de4d8c56e459d8b3a2b7a12cc6d9069a0a54735871b0ade4d7415f82590e7d16762be81c7158105762ac8f85102e05722cac1a10e7d05a65cc816917222e24981906a8b1f149c4b3458d8a762b048fb8ae88b031bd409d89c315b915f62918ae28aef010c0cd442f885e1e622bac523038d15c642f8369052a3b64577415d8f322b02021c15d0086065c56f456b95de2ba4560898b15d9156e0cb8af282bb065c0ae804315e50af65818ac323ee2bfa0aec195032e15c402182bd0ad6057226fc135069625920aec15d09371dec593415d8ab604d424d834b02b9126e140834b026a0dec59391d10dbe4b9c96d829909be19b412d8aad02e2126c78f455b964e156c158857509ba2c7a2bac9f1127a23241408963259205b446986b1155915c60cb82bd008615ac593855b11920a042b8877b0a5515c60bc81350dbe4c8c2f188dd1fea1e4489f452b8a562c922b5c1bb0579156e0cb855191e62c9a295cb29158e2c7c5908067109e09e2290c1c52281142e56283251625075638a81d4857b065415e44d1935e41ac661448b86ca2c94563812f16390af6021819705790cce26e8b50857b2c9c59583330f0e0af45924333965627c4594833300461b2c5908b0720d6230c40a879308d214ac58e4333958e0ccc8fa843b964a105e2348b1c81cb039465f436d93fa28044f48333866626ba195c9fd1402019c4f4430b935e2da2021c19500850c2657d84e115e904be29c86610c563ed208ecf9f025e047487a415d82ba44b2169c5310c9610ea093c2f9157d010e021812715d5095e2938b02824f049c0218b00824f049c02189fe83e3347480f833b13d1049e28584d100861d1c2908023024e0d5c12b836d177a097429b90150aaa0c2c184886916a21ebc26e847d225e105c0f882d315763a9458a41f186f6152c0de81f1052e0cac3ae92db11b20b0a1b6c25d0aa20a5416981f116a1095e04a86e504ba14dc28e855510d22c543d78ea511562aea093c54b069a1d1c0bc85310c963e9c20d8127269e1b441b6851f0656122c19a812b04ae1daa290c25d0e8e19043d3877d08d214842a8cbbd06ae2dc42878b148a431d6c169450b8086142c2904535977a2d54a248acc8a434b5447e881f102a2d141558ad516e210b40dd8b688a3b14945a2450b8086134496a88fd103e205428585570a2f119c4a9451398ba138c62a450b869a0df40bc86e5026a18fc46e87948a13148c5a844f786ae4062268c04316de0df42f28b71098706ec3cb44658dfe41ac42684c284db1cdc46541659356280a021c46504ba010c1368adb128605943bd81151d2e2b742878aee84db097429b84d109ee144c1a789ab04da148c310900d15f113de1be86d9128605943bd92db057a2c645a490f110d21ebc7528abf037a137ca27812b11b11346285835704ba1e1c4a181650ef62db45a18b130a4a143a232c04309ee11944f589e919f6205c7c089af0ef6280a232c4f70086119456d834d0db21dec5608aef085a51245708523122a1424571446588ca1344289c77b160911963bd86d9069a0d5c1be82bd15b20cec216823125ee152c5a48819103a14c420d89150fea1eb431086450c6a11947568695053206bc2ec801d26461cfc38b832a8a1f1bfc5e644f7808613dc285c78715fd13de3bd84f70a4214942918f770f0e2d0c5a785098bc64c8c8348d3689ef1e1c272cad328922db226dcad920d62b12032c5232029010e032804309ca097426d8ada89cb01940218adb06fa30bc1ab88fd102e3e044d78b030a4e40647cb82b111e630ea021c0430d96139419e852704ba14dc80a87e106aa2b72272c04304ba008c27b86cb05022bb40bc84e50a6e0d5c3658b170a9a40542aa830b0612217c43487af1d4a2af40de932316a611f40f8850105320a5c20b88cf065608a42998d570146027227bc68b09ed131e19e90148087131c464850915da010c44d8537203247dc1aa8c2a80871ee40aa871300862b72284c4c70a1223cc29b889a8a1305e4a1e87e109cb446460981350dbe2372263c4c7287a0d5c1c288171f0226bc5b985271f2e2b62032c06515d2) (q (ReplayFast.packedGroup 6 0x258c0a8816d05860abc989931701df0a24141867d043a06b439f400b802e002c0cb80fb2591002e00b800b069a06940b380ef12c6052c0a8816d01ea073493586830cfa04342f382c3053217b20e6c96302da0d3493b9205039a0b8c94985bd02190b8e0a8814b06ee05e4193831f04821caa0e6c34d0a9a0ddc3e087b50bcd03d64b1834d06ee148437186d105d6175a005c197002e002c0d2816701de258c0b680f50f2e0f742ed8731055d03d600b80ef12c605b40cb816700160694902927706ee4cc4194831b119a0abc0e994090d5a073417585d105c503be07780f508b650ca0d2c29502a626344b1943301de116a005c54d0015059e0aa81a502cd005e00b8197208605c41d2cbbf0f250b8e7348eab1fa1059e53b81668573149c5b740178e8e0d3400b829502a626344b59071048207d422d85e6802f0ae436c82e32526410c99483270b764c5c00b8f1885c70ae436c834d06ee03ec821814b02a2148215cc26505720d349948fe705c60ca42f342b9832e4bcc15c83a5026a1b9461642b989124bcc0cb82b104ca155c15c885f1f022ef45b8906b160e5124622448988d209921d2c333056109960cb8794819b0e9458540cb8e920de496e834b019a032c750819c81970d2c11d80cd018a0e7413285a30196005220fca4b145225ec7d78254883347c42679049102d02ce0bb855310be3e144308367149628a491e93510b52184c2db86f70976204489780b308310ee61158abe826f2d549b18b0c818b0904073841f018a02ea065c0eb036d02860658015077204dc050929686632d748a18b1685af174c26b427b845608b40f487450bde08ac00a87e90e3207ac13d833109120b5a2b2c6830e46238a1e9c5650ace0f4a13ec34506f21d242f5827b066a15fc13e88e2876b2fe41da86310f9e17822f7c0a111a9173e36e86cd0e6e173a2f6c1c505d5142e2858b168a434c4c189832926b90c4e189931285530ca42908330839b4d740e682a8851743247f5828a8bd70ca414c82eb0509179e1bb817904f6043416045d7a45a49aa2e7c2eb24d516f60f58f8a84430884269439d84760d2c4ca436d8e921524879409f813e04bc3f38199113504be04f836d025e066402183ed073a14943d8878d13fd0e760cc878b00460e72097c3ed025e027c1b685bd033214943d889fd023e280a2dec3ed06da149409787b10a76027c3bf8199004616f443090f08b7b3e24195412f813e0db41f680430332008c097877f073b279454491f5154104be5448aa3153a0d94097420196da2d541008b7286db027c0cc836d07da0e7404f84690f1616f21b6c09f03320e7404f83ed06da173c2eb911900f22ef22ebc7b114c626ac53445cf87da1dfc2ded1190f6227d21b6c3ed013e0e742eb85cf0b7a304c01187b106da280a2e7c09f073a0fb42eb878900f2173c2918d1d16aa4d845a745d787da1d243c1877f146a304c2e7c7b113fd172e3d88a00830f0d8c29d818712f61f6c29188c316aa47bc5a745a79f0a22321cec09f07da010c2d38a9508d2238407e878315460e7423389ab13762eda2d3c199152a11a42d38a950b7a03f44d58bc48b4f2a5455187490b4e119c51a89528b4f1dfc0118aa1151216061928a9c89cb042c54e439d81b22a7216dc4791381027e04f804308e2066a08cc527154104461ce901e81fb148c54b409f813e2d6404f811107da010c08c8a9906c60b6c5908b5d01fa2cfa16dc8ef0ef626ac5af4119813e11ac1584117959e3e5c5ae409f82220fb4021809f164a169c54e811709ca097488c853b0232207c40a82db0aa513960218111013e169c08b8b25153a066ca1e91190dda0b6e23789c104b32d3c2718b34822f2c9454e825900f21dec16d825d08de045c29d8b4f16262db459a901117a6177c167940e85b71dec03c811709c9046642a8b6a813f04441f68043013e0b6c2c0819b0232059623789c0823305942e591190e261ee423789c1265e173c19e8f9b02322d4c58b83a109c6177c7b182cf1ef1173e88c91f882cb01e43bd8bbd0f6205942e5c46f265e2ef44d58b5516762d241d084e31e85170e8fc89ab06762b622c0c5c306ae16022e1c77b00f223b44d58aa285b711ac0cd410b9512019c550409f82220fb40218a910b4e172c67485c319d20b6c53b83630a761c4c2aa885f10c63e143d681850276422c26b83e10b9e042c074845b002a027c0ba45cf8e26194c2e786570cf601bc9e745cf8e26150c5be877906420c5c191929b00de007497c873e8b9701e43bd8ce30b8726ac59542db8a76008c2e18ce90f62288c52882db14ad170e011836300f21dec67187b1144629440978a588b4f11ac2bb411196b60fb42b8857702222c9c2d38b688b7b27542d6c0011469169e1b1846b168a03f45b745a588de2c6a088c5710aee2c9c0888b688b1f148c5a7411187da11ac088807908de254a088c079177a14ec376855301b20cec43487af070e2b545b887b9162a0be40888aba8b1b0d5c2358581952a03f4550457180862a7a1f6c06115b50806271858e80c32bac02180610b4e0664545857107da149c2c6825d068a160410085a48b570a548e84581a6c60d9c26e85808ae30fb42c68b99033214ec293825d0aaa217c2b88f85228631d22c0c2550b0228a22c6c3ed0b1a2a2c29d868b15822bbc47588488b1b) (ReplayFast.packedGroup 6 0x45c19581990f322ca2037cb7d0e263b24341867d05d601bc999873e822f01ec609853b0aa621847c480050686019c19581990dda2c9203dc0051826002c03d8aa1153e2a5c4f284dd09c6066454c8a9315220c7c15f82671f2e11e454e407b82fa01ec5a984e308da2ce203dc11702fa1e3403d853b18260d0c12c8b55163e0a2459784e116960c7c1718b0c851305f4002825908f227da12cc34302fa045c03d853b000a304c26e84e304b20a2423c8b3b16620c7c58482e390421552144c4dd09c6096450189f9063e27bc21084d884b31e340c4c46d163505f6002817d14022d4c271846f167105f608b807b000a304c0be819903120d647cb825916da2d3c26e8b59063e2c4c210827f88ce2d0a0c4c981164905f629d91f713f9045e29d800512a627fc23c8b6f0686254c5b48d49042901ee03d81bb18261e0c0c4817d16522d4c1ac84dd09c6045c15f8b3882fb0624609853f02f9062612c8b4f057e13745ac417da40614aa03dc00513fe0664261400585c605f429d8c13000a154c43487af10be3e1407f807b15ae062456c83671452292c91e93510dea195c06e813b22aa2b140a1904911361e7c53b82d9158e37bc1f0834506d63f3413f8288831303fc0c442e382fa14ec60980050aa621a43d788611f1203fc03d879905c61e3404d841685c70b8c0be853b182600142a988690f5e1e6442f8f8501fe0cbc44d852b22860dac28582951db22dcc1928b6c865f0b8c002817d01fe01ec609826b063e0f64197831287b314ec609855310be142c1ec85e916e50f661b5853b0aa6217c1928343045e2db2171c00501fe01ec0c4c00b021f1e0c0cd4005821e254c2368005021e1e3a002c1bb01fe043c199889b12a600143e190c90afe119c3298eb2821f05f429d8c13021e2b3426e84e3159e2b2415f8ad907aa0b6476e410f82fa14ec07f818903760f643c1810e831305f429d80ff03121e3417183d9913613741e3cb4f23ee2d4a171c17d03121e34609831f05c62dcc5a98b171cb6138c2ef86f51bb62ce2171c53b04d647dc5b6892b1091062629d80ff182609ac1718313068647dc1978b6d12562d3c18f818911350cbe29d91f7164a2db4495841916250b8e60982e306272dcca248b2885c714ec46d8417289211a45a4417d80162a2407f828b05c6002c0be878d15420c4c54e898b154505f607f817c863f1c6c4854313952e1374271889b15260afe5be8713057e3b22171c28b00162a8454485810f1a2a4444b878115450afe45882ea80f7304c018807b06d60a2c29d855310be2b5415f8b7116de17fc1a182d7845e2c52161c1e726590afe29d8c130aa6217c7c2836b068a1e140b182bf0a160cc41af8a7712f603743438925233609fe911832908a901ee609828b0a76154c43487af15aa1e64593403180f609fc0188135269e1b948c682c2806301ec01882e302630ccc5ad403180f609fc041831314ee0a2c098878b0aae217c431883b15762da4018877f166e2dc42ee83ff07920b62098c28b0a7601ec13f8747069a0b5c2848b1515762c9c1af82f902610c4e03d827f0e8e0d3416b828b0aae217c7c28a1285bb09e4566427f800a04d456a828b0a7630b435d8b6f0a4e3f74740427d8d8a2c520e9c52715ad0016002807b03a6349426e84e311360b7468341d380f60014145817d04fa09fc29d800b23ee074c171ca770062254a0e9c89b09ba074c3c28d2284ff09fc44d851305bb29dc018c0311e32119c06b427f89ba317213ec34504fe01ea002c00504fa01ec593828b16de14ec09a85270aa621847c482dd039a3a0216ec527026a0d149a3829506520dac562835f12f603749a44005800a2dba16bc295002e4d1a002c28b0a76304c2a9885f04fa01ec593836b000a2b541a182bf045e0c7215fc32516d100161b583450a76304c2a988611f12217c16b8e810d762c5414a85bf057e001400b42d7958a0a5476c934715b21d2400b428b80162a7a13fc295269509f61be817c8443138459b821588ce2d120e6c6bb1859069616e9439170d04c62a982a710d20cec3d78aa51d4a2b12095c53702864b540f7410f8376357a07ac14303dd01ee005807b034a1d1c44e801702da09f455d80f5021e04ac78f860f078e18242b486e30b2e1cb44c1824682573f340e681f709ae08848dc939f0a060a64962410f801601ec0cd836b034a1d1c44e801702da04c409a812b04fa2aec07a872f0ff213ac18981d31a1a043c1ec860e80f7002c44e81a5157609f40cd828b02ea04ec03d807902b209fc10a8f1f0c1e4ccc81b8467050e2ef406e88d1153d08567e681ff0b92085489f841512a509fe55d827d1a1a4ccc13f86b085170dac3a38295131a471c896845f25a61b4478f87450ac509f60d2800b03fb1e2c0cd41d39a4e2ee426e936319a107367e682d703fd01ee25281d306420a5c03d41a5977e03d43c7417d8016066a00bc295131a005c22d40f5801603d40b3c77f033503d607a800b113a0de42618167025604c40b68687219213ac8cd8313050e0ca40fb8fcd121e49dc39892a882cf130c07a800b113a0de40ba868721923fac145828506520cbc96981d304fa129203dc4a502d6074ca0f807b21c103d60058295131a22743a4801708b64b4c89690c90e8a129a00bc17d03f9002e0ca800b002e03ec2e7866306ee))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0e280e7027603ac06085591f0a217c03780c502d6047415f406f833204d403c88e105b601bc3c940c1800a00c40508c1701d606ec09d80e72646071409a86df055e066400580c1018a05ac14b811d23a2270418b86051f821bd484280ef0f022caa077c79301da03ba075c1350dbe0abc07581e9236e0a0c19091d0818b4d3c2dd8321052e472c0db40c191c20592050c005006204d408b83590142039c0608527039a5082060c09516dd028608b80a101822d6c58a8abb05f204aa060c0a101822b5408b8005026a11fc5b78527162a2aec17c88e512de1aec87a8b448143030408b8ad5000a00c40508b6f0a4e2d6c1878b14814329dc0dd813b02b215643eb8f8916de47845a280c50141030601880c1000a04d4372807902ce30b20ddc0a9245d059e07380a90e8e0d349a7877d211a1a64350863b0e5e0c8414d827a81830014060809502cd030608b83590376030456a92f7102e20647c28f8906620aa42938f9722862d62060c1bb018200140188199026a1d1c297834d0dca4d3c3ca8379095a12ac89f85a10a1a1464240942f058a0bac3bc92051172194430e80c510ba03ac3f441bb800a01e40b3c11706b2059c5b785271f2e2da20b3c1d310f62b5a08bc117006103060028031033204d405481670182039c0dd835903da05d409d92ef0ab107b61ac81ed18221562073c29503ce4e0c4c693fd002a039c1208dde837721dc29d8c510aaa01ee42f886100f63e147c481bb00ce330c8a18cec837733bc0a18cc48183066409a86e5269e42341639321055e1e541908299052e0714175894f053603020b3c0310152001409a807902ce05d409d81bb06b215647c293f503db356c56b41bb80620664002807900f614ec43b855480f714ec42f8f850ab206141af8b068063002c0028031182e066c99181c5026a1b7c15782c7068a0dac8e88299052e01ea0c1d323038a04d436f82af058e29dc5be819b071601ea0b1c13b2746162a018c00b234600c2066d363162d00c60dd82b902c62b5401881bb0a76217c4308f851f120b0444d914303062c1c01880cd0376001409a878503da0ba401880cd0376001409a83450f0a07b45b98e810d76449c58c42c190be2b5401880cd0376001409a800b03361e140f682c105d3149c5b942c1800a11fc4308f8910be00c406681bb026a1e140f68b7323c23a0435d90f5169107b61b583451f023e147f9897503d607b20c1c29506e2079c9c1898d05d24ff400a813b04824e440c142bfa2321552066c0cd03760ae40b1c53b0aa9033600591a310be3e1401881bb0a76002c066878f02c6066a066c2bf10be3e1443080310376001400582c10e920b0c8a1889b033628d406642c39f120aa658b8067162503364308f8910be3e140dd80050ca60aa444d914301990b060dd878e857f217c7c28031037614ec15f878f02c6130a15fc2c1037600c4002878f0986217c7c282c3057e226a161c749026a11fc2a282a91f96188401584328583217c7c28031037614ec56382c102c61e3a160c1bb158e194c42f8f85006200143c782a90ff20afe8a18ac4855304d41a2856503da0aa499082c1056e071414c82eb0c3d0aa637386d307b507b615486d3055d06ee005801f000a1b9409a8031058e423499082af06420a6414b81c500f506ce2708b3680f70bf40d94017987a0c3c6264005801601ec5448005057e1dec00282bf0f0e0afc00b853b00f600145668ad315b213742718acf159206ec3c48acb07aa2b1c87881ed10bd087626e9363187d07fe63084dd18c5043662584dd1899005e29d807b000a2b34291886710be3e147c082bf0db21dec00b8ad9158a0d9c5148a4b26a248f483590490dea195c09d80dd159e0b6446f83e11bde1cfc0ff821d289e043215fc07b15a9090e4b08c5282230444551407b801601ec07e800504862a4419d8a9f0ef64c6455142899546099e3bd8a9e848701ec0028789051501ee29d8005069a01ec121833b06b2099c36c80170aea2d5458692f710424d8c40b90f116960b6459e8b7d07be0f4c2d8891484cf2d4419d852326322dc200bc34d0e8e005c2b0424380f600141218b55163e0664133819906d614ec0028031021a217c87885570a2e2cf2121c07b000a090c36c826703322cac14482b589c61692144c1990a460d9c29d85531452095442f88630dea04ec41d9155160e4d8c59082d908de11ac39f83c916362c742ec83fc84cf002c00f424380f62c9c0cc836b0062148c002800b056a217c5b8810d9f023e147f989750482090c0f581e9021a116c1574259925e1cfa0ddcb7d0db20d341e989150c6a0074262859482cf0dc4161407b800a1dec03d857516a101ee002800b00f603fc0b3407b800a1dec03d811783322c9a004c62b001101ee3bf89f0800b002c03d8a890376045c03d800513d22b640cc85e5158d06ee03d81bb0f022b520ddc1170a7601ec00289e915a60664563943d1a9205f62358aca822f2b5c03dc0051826002c03d8117154227940cc8a9102fa225c551417d833206ec0b0ca9115422a747cb835524c22a3a088c53906b6044208bc07b000a304c29d855310c23e2408b8161068647840be81990dda11dc58e417d80f6304c002811702c20d0c4ff878d0dda27c20b0ca0103320584594411780f6304c29d855310d21ebc4308f89000a) (ReplayFast.packedGroup 6 0x2c7c29a92f315c6203c05b40c580ca0314066c197163d03160328b4b16aa14e4566800515f214d41ad806f25ee2c3440b8f81249a2b8c8c280b788d22d3a032c065016e010c291819715be2cac4d58b25018a138c0c440c5914e03065948787164d019605b8043067203040628a1101ba0e1440b88190ff6019427c84fb0a722b641128aee818b02dc021806509f213ec29c8ad91632067c5774065816e010c060833900c903061ab835b15dd02de0ca8197016e4bcc15840b7832e001413c885f10d23e043d7924d00f3136c03d807901572cac8358b0680f72c148358af080f3243467c8b1880df41ac1c4890c803f0bd458a4017824e2c62005cb71162a050c232400585460014021800b002e007c037877b023101be00f801700160a8c002809f0a6e010c03081190f121e1c5448a9115460e5454e401f802e0a8c002809f008601bc26e8a970546001404f806f09c201ec03c8061003e08c400b800b0a6e010c09a86df264606bc0558357288d02ae5d78ba9132e48245d5407b8546001404f806f09ba01e400f80170016010c0308a9726464d3c0d7862106ba2a42037c2a300f2007c00b8005013e14dc021806e80f30a8c002801f002e002c04f8537008602dc3c680b8803f005c151801e802f0304151800500c20d8c005809f0a6e005c2938c1303a6446409a86df182e48247f884e100f221dca1e8cfb12fe07c440b9091037501e63c1855f019a2dca00bc0c10546001403083630016027c29b80170156031403c84dd00f6036460b8781037604ec0c287d71f0a3e2440b8cfb01cb2ca40338b2481b32c7c5a98f970f022d3a03dc2a3000a03142bb4079818a02ac00b80c10546001403083630016027c29b84b304aa154c09d814310c221a42b98f890f5e01e467d807b08ee0392062c0d90157005c06082a3000a018404f80c501ce03bc270810d068647e406080ab1635043659c80ab81560e92077c5370aa621844348f890f5e33ec5948b2b01361d041a1803f0c5a02ca073c2a3000a15dc062c01701820a8c0058005013e01841a280c5052a0da48e880e709ba06645a98b5513ee0d0c13840e786d20a541518061013e14dc450855310be3b640cc8a02818b002c3c682a3000a027c06284dd068a005c060800b00c204dc99191d1035e0a3c0cc823106c605dc2e5874106861e7440687d70fe6450c96b8459149d0316151800500c20d8c04f88a104aa050c0cc89ee802f0304151800500c20d8c005809f0a6e12cc00b80c50ae61c5409d8255030a13847c288170f06039ca1e838481cf04346248879182d031600b80c105460014005809f0086031407384dd0f2603bc56640e7802e031406082a3000a01841b1809f0a6e2b1ca1e901e818b0a54151800b000a027c1a291d105ba0da414a885f1db22b6200bc0c501820a8c002806106c6002c04f85370966010c06c80e7022e305c00b943d033606ec09d8a2a822f1374259810d18be04fc61f40e786c614dc12a8553028621a462390cf187903663c1800a818b030400582a3000a027c259804301b2090ca1e80e7018a03be60b886d02d2066a062c0c50dd9039e06c80c10f250366005878d0546001404f8061033203649b18a2126c2310a06cc7b11459030600582a3000a027c29b8061016e030406c85230ef61e1c07380ef012a1dd45aa83950b1d039e5668ad9012a4d8c56240d980161e1c07380b700160a8c002809f0a6e018406c84dd022e02543bd8b55169e0e5458f41178546001404f8061001602dc07380d909ba03043bd80ef8546001403083630016027c29b8137182e06ec09d81851f0a1f6c40b88c319f6134459540eb9a16461468740d98a6e154c43487af19f62c9406c877b1655039e00587870546001405b800b00c22b4c563877b0b850316259821d03fd030615180050aee02de3c4800b80160a8c0028570803f00140218a8880170a8c002809f0182007c005806115aa2dbc59380b704410306060800b057103061518005013e14dc2a988690f5e21847c48061003e002c0608cfb1652026c033843a81832b5c42a8ac6803f066400582a3000a01845b7858913fd002e151800500c2002c04f8095003e2b545938cfb04fa205a03cc3630a6e22842a9825510d2050c3d78b0719f6288200fc1990546002c3bf878b012a1b94002806106c604d404f8537003e30b40b181850fb6230c1858b70803f007c68e85a725ad007e1b184b31142095453a814301b22c62005c2a3000a010c54f800b0546001400f809f16a22dbc0ae8b2680170664151801f1826002a037c0610aa621a43d78cfb1521007e151800500862a7c28482a3000a027c2598131003e018429b855310d21ebc56a8cfb164d007e0cc801e806312cc098850904aa050c58a401f8546001404f84b30262018400f8d1d0f161dfc0708186803f0a8c005c00500c2027c2598131114227fa002c00b000a00c40628c17003e06640738a9100f22a2408c8aa1151e0d547cb84711539007e0058005018a305c0378031003e226c0608c170f1a1e0443686f515222a847788aa28183002c00280c5003e305c037889b0a6e00c4060406f80de060a03ccc17026a025403c801f0b7606ec0758d28818b00c414540c1951202e655091f71539028655089e5152a069405c4031800a04d4005853b0062028436f9323182e)) (q (ReplayFast.packedGroup 6 0x2b4c19d846b12e62d0a033c081014e14ec002806715860214878817c80cf14ec19d87991032207c7c4881500ce43c42358b4715c2203c07dc0fb1691040e25f88168103020408180a70a762b4c5a1842f21e1020608180810012042c5ac84750b59042e27084751669040e0538081001211ac29d800502062b2c561808521e1040e29d8799102e206440f8f851f023e2440a855900ce43c45a38103167e12fc5a492031689040e25c80fb04ee2d2207dc77b1689029e00f80a7153a007c5448a8b19f6205c40c8f811f1226bc14484e4814f11ac00f80e5000a2a3454489b11546099c0b040a58a4a2d0a040c46b000a02040528525014e2bda052c0a50103007c04080e58a4a2a52040c01f01020442053c557010b0ce404240a58a76154c43487af130e0292004c4710011015600f8a908013015458f800909c601542d2400988d6002402a8775003e001454881770a76154c4308af3158e2c9458e8adf04620d8c05385a48013015400482b5163d002602a8b1f00aa1dd400f846b152214ec2a988611f1209ac5638b1d01ca126c02a8b25158e1dd429d855310c223fc0028af3108e210442f8f8501fe2cac91e93510b4a18ac1d08429001213f4091849881ef3e147c087ed26a103d617d93fe81df0bd407a405580aa11ac5de80ef01e30ce48fc40ef800a071c561409b88ce2b2203cc4671671015602a801f152e01e4271846d152501e600f800500aa03f403c809b0aad015602a801f152e138c2378a9280ab007c02a8081803e2a740408556814f18ac423884108520e8427e84ff054a125a052c359000a4bdc561409b90c23e243be860c8103007c4308f8904ce042a03cc01f0221015607e8110808304e40bd84a280534f5c1b884b10029007e0cb8005003e065403c802900aa1e043be80fb0316010c02084510e0e026c42240558cea0dec380877d0f021534508814512c649dc0b69073056e25e2014c195003e01e4020805500521e5c2a6874902f214bc225883101ee03c4094847b014a50ca014c05500820654002801f00f200a40218145108a14dc28e855501de2c9a02ac079003e01540a983751cae284415680a3026605d202ac1950082001400f807900520c4442285370ef6446404082810ca6035c23d805501ba03dc078818b0eee04a49884055a592258c0b6939700aa0c9c0e791e9065209140538737021a06b2053d26b20ae1a0412d892f0796497202ac3b3095a465c02a4081810227c2014c0a721921a1c07d9329249a410c06b811b02a2052c78c8015020648143cb847b0a5e0ecc25684a900520f5c734410386f61d240bc877b02061c2c3888351095a0ef428d409b8a6e44642aa88611f122d14077809a821b0ec425641038e6e0b9c9354041832e007c0bc891f003e01e402093df00c705e42a6827500c61b6c136406382f214b41b6848306f6237414e88d8808301e400f800502f214b41b6848308360b441bd810d24d6040c4b181fb026612b40318fc5008250ca081c10d24d61dec0bc852d06da120c99f837b0a9a1d240a98151267a040c078875f02522372086c1790d0219ec22b802912c605b446e4103a40a4fec83f4081800a10f4478901480f3065c081808100f2065400f81790562151c0aa847f09a642542e881c325e602d488c86f517a62f3449b871b164d02060cb8ad9020605e400f8079032a0ac423f854702aa134c84a85d1038602d4979808116e62bbc8fa8b48816b11fc32780b4820701e40ca801f02f2247c42240e78a5a05e42a3815508fe134c84a83b70e9a107426640d982a6284409680f101ee04a40c9407980f203645658ad90a4a065c0028ac313622b1a03cc19700f203645b88b270a3a512203cc19701b201e429b878722320c4c46d8b4928922c7206cc46900f103360378b14816f11cc59c4081832a280a03cc197019a02040bf80b700f22d0c569887d164901e604080cd02fe02dc0cb8537032a001406c90f1023e217c43188691f021f143d780791422493406e82d5020503665658af7163a0cfc037880f1616493457040cd832a00140cb8d1d140627b44d889f0816f3f2456c8b6d085a2d22049d24d162d023656c8b6d23ee2dca040c265003e065c3c981790a9609d43a386d710a60a7441c80b71e260c5c19186e1201a024c31a843f095a00746d4817302520f8c734808d010102de3a3854b02f21b5c14e883902da0c9c2568093063610e46d44093886e4032032cb170f122c1a00fc01f019a007c5a8806511e6024c00f8065032a211429b804306722b8c1ab90150ef6304a049d2f3003e0654422853716a2007c0328781159a2d3c8fb877b16a5007e05b819700ca154405b819700ca036402188f3003e039c56a401f8126007c1c388191f1243bc5b740e781b2010c0ca8065016e051406e80e711e603bc3be8b690aae10b410a895281df0ce443487af11fa2baa073c9e913d60d5c67d88170ff641e432b89ad13fd036697980b7816e01940ca8197000a156c158827910c23e2487780c589362ca205bc19506fa0ac413c88690f5e21847c48065016e010c877833911fa2bb43bd8aea816f06541be82b104f221a43d788611f1202dc877890d00ca0e1c9268b170ef6007a05bc19506fa0ac413c88690f5e001456192f706aa4934578406580ca001457c8acd16aa0cfc29c80c5032e) (q (ReplayFast.packedGroup 6 0x179455140db801208ec11b80b9092603945518a8f17a6252c37f865701da2a7c54c82870042042205cc74906f202e496e81c9075a188432381dd00563e62064c85f10c23e047c480ab27620e6c59440c386ae09ca017c5f5005d004e41b8012817303241ce40a1896604ba04fc17901b5026e386842a801b0924006408d8546027a030c2a300c1019606180e8806305e4498402f8d362742009c3291171002e2c9858680130034004800b0f1a2b52005c01f001a004c0028a890a76002c0178ad6801700340058aca805f2b0c4258ad28017003456a800900160034009801f1512046c3c18ad9005e226c90a85ac805f003400981d315ae109404d800d00121e0c56c800515860d043a0801f151214ec270878d007e02cc3128ad280270034004878915a90036009846d00620034094811b1402023432980d7168e0e4c45b400d80ca2da4002800b091a00340098065011a2dc405092150a762c0428e8b4516b6155401780f710bd02860328116811b119c0094065802611b400680090f1214ec046800d0a76004c03288db23ee09fa032c005023600240058789001a028429d82bd00260df45b5936115da485444d936300ca47fc55e87030362119c32980d7168e0e4c05f8e8c814300243c680090f12046c50089fd000a27b4009800d0a76119c42589f4802702e429380130236003400480a113fe24cc088831c817302845b7811d00250286004878d0027004c018c5270e9e00c400440138012004c08d800d00160284095833f00022da45b780b90efe2dc205cc9ff26c22bac1b591ff162a08bc9b1885f0ff20aac51a8b4481430024005800d0236004c29d80050f122c0c19f80a1011b1e0c04640a18f1228045b580010a760df49b08aed06d647fc032822f26c6217c44d8a35057d004e00480130e9e149c018c11b001a14ec8fb89fd12560444046878316d1004e004801316721e2459b40138016001405080130c1e1c0c5b480311575004e050811b0002002400580050f122af4381847b146a226c27080128143003429d8009000a0af4026c789160100c62ee8fb6801b007c54f80090f1a013408d800b003e2a8401880b901421d2429b8a35001904a63bf8008802706c477d400b8026002c566411d8f160022009c01300162b52009c01300160474094853b0a46240456b4129800a2b0a009c01f1512002e0058b510016046c004801f023a27dc54b801318262d4c094878516a904a64898110802714ec1e3400b826604c40968013001204ac00590ef115a04a4131831c8017002c0988b6e8267002c08d889b02622dbc085812a826304b43c68008825b002c096853b02622dbc8fb8b68826300243c1811b0026002c09681310a76023409990ef021622b4131889a8267148c096800b0a76023408d80130b961554576885f1f0a098c2578330826314ec00282bc825b007c54f800b0012007c3c180318ce202e2005c0090efe00c4291804d0f6214ec2aa811d15d6217c0098b7104c612bc005404d803e047454f4031823604744ff40138026254c0098031025214ec026812b800a2c02094c01f153d01363d48b6e8063004c59b80090f160024094877f0026046c00f8005153e2c040188b7116d2148c29d854f10be0cfc431883b11420024575836b05b20f240268abb23fe0b5a018c5230a76153c431883b10be3e047c288a116e24d443fc90c106ce00c425e8b6915d647fc0268aba8253004c08bc11b13fd004e00f801300121e3427187891526045c59a401380121e3400941279f92229c55041239f92057c54c40138012148c08d801f002604743c186710aa602e44308f8921de172c59c856b06d60cfc29185530172080442f8861114e172c2b584af045e0b0a026c0890bba0ffa009c11d003e046c0918127040600241be80050f063cd418188091fae00041c6838b0252004c0b98ecb1df607047a7875107523d52009c22d044617ec3a8873b002604ac1e2804d283904ae24a816d1306135c90d932509aa010402492fb08f5004e310886f139200ac30d8335002604ac0ba8507027104ae0a7815b0541004e00982a102b6079c0ba8a1b009204b2094c005024e41dc09481730146483424a41298012001408d811d003e048c093838b071a1e0c00081290bf617c43a8873b074e075c2b78013001e012c3a2812b143604b69a289ec825704ac48b8329050a0a0c231846127cd04ae150851a8253046c093820300120df479a83031d3e001483b88091f9e3d0c7328f4f00660fe46f94127800a046c55481271e6a4dd477d87df040a084c74a8f1d1e9e09342e4903f1ea1049e89d8e471a19048e002889b0a6e0af208ec7890011046e0cc8008822f14ec8fb8b3880172d440058b5a805f149429d855310c61eb443087f5067e02fc3158253100e045c12886950f8e0c341fc802f04a9045e1c890f0822314ec8fb87b1109102d629c80b480db106c036410d86724962085c49d04f1031636092a0816b0d6c15340a7829a04b2033c7af0745015658b90ef1619002600f819b08e2019c592806700aa002423580a70a7600145798b1d10960312053cadf09162caa042c46b16390026002806715e62b1c19f8b2500aa14ec2358b1d1a922ca424d806700aa14ec2358b1d21e2217c0048b2b1f0212fc59084af0155020614680b480ab0154033c0a700ce) (ReplayFast.packedGroup 6 0x3ce1f680131912212c64c40f181d22b840698ae50556217c07b83ed01e22b7c0768aec81e314941b3853b072d03b63c48aea81d3004c57740cb81a6162448c87db11863e1442f80e1111e14ec00980a526c2403c68a8d110dea1bfc13c91ab0012333c68980eb19ee1b5c29791291371029644780131691025629d8095014a0fb451d884b146d02964fa80950a76029408f80ca814b004c5348a49109629fa04ac9eb01d203b404a8789014903be0098a02812b14ec00980ef14d2290c04a8a6281df14ec29280ef023e03c452240ef8026269c52440ed80262a0c53d811f14c903a60098a8514fa047c53340a5802629645298a51023e28ca029c05314a9028605283be8027004c074800517a203ba009c021001203a400980a101e5004e12e8537014203b412b801306b2131c58140ed8ef603b2079cbd1151903b60508b008027028400980ed173603a45e8800881db0084009910881d30084050804301d902e654889f1111e2c72050c0b90f0203bc0748021001209740798bd1067214dc05087e115d10286010800904ba03e408580f317a202e43bd83390a6e03ec03180a081f71f8457140f981e600245e880b90ef60ce4010825d0a6e1f8457640f381721dec6098063223103a607780130042002412e80e9021614dc05c8b25163e212c0318b1c81d3004c05c877b165102e6010800901da03e405c80f30012004c593833901a60ac428e80b9077e21a43d7890d11fa03a207cc013164e002400980d3056214dc19c850901720efc3f088690f5e2434074c38705f62bac58a80e9157503ce01181b481df008407640e9877603a2076c0130335034e01180088173034c5b780130042002401182b10a6e149c05c80ed168a212c2aa8b6910d21ebc4868b150cee114c55d40ed80264f7a069c0b916de004c010800900460ac427b8aea8173004c593405399ce223c5d640138042002405c8bd10172002401183470f06432434380d31346014c009819c81d34efc0f3839881b708ec1a38fc31d421bc2069c23b068e0dbc3a4854912ba432434380f9134619bc069857b0ada328c32488f681972d0c4fe8ae9111e2a72064c25d001102e63bf81970b3a02e406487830b122a7a064c0210f0627fa05ccaed00420024011889b01722a842e5891922323e14233885f23562ce205cc0211401026e2338b3a812b0ce440740858a9a11743cb4065a2321e1c28e402188e2008200bcabf002e0bec0838b04804306640328b25032a2a4429d8021010a0254032849a812b00840328195152214ec5928095010b2ca44258084812b2cac04a8adf023e021204ac009069e2cac1b3853b047608dc58e852521e2396c7ea899910be1bd432b80dd1f0a3fcc064935106422c8409d82d911be2c9c1f08094804301940ca8a910a762c940048af3004211ac58e90f110be3e1424d8b291a920c140c2813b23a602348a18b070ae62c9a010c06515e61e4c0328b2b032a2a4429d8b2500120b4c58e811f21e22b7c42f84931f0202ac5938b21004204f2033d12904b101960338195153a0194078852508d62d0a033c06500ce03c4076806500ce03c419c80b9013611ac065409b8a4a14ec235809a81730024292823b046e02e45a480cb8ef6147205cc009047608dc5de85250a760ce41cd8b0b01de243408188ee81431f84576884b15c1026e570880f169102568b8809b0395019e033819508d60392033c06500ce02540ca858d1515025604a819504cd025603280670672025429c8195154502563f081951515019e004819500ce2a842f280e880cf03a411d8237152a14e487888690736019a032c0090196028457f809516d6149c19e80b90f2601942a48b69011a0d6429d800902122c4c0a1825503de137417c8b4f03f22ae205cc0a116d200248e980a100122bfc0838b13019602545b5833d0a4e14ec1718b6c812b2bfc2358b69168602e404685250ef62db49b18b13012a15845a7812109ba11f413c846f10c22cd44238f288173002405c849316da2c4c9b18b5907062c4c9b18b590a4a14ec09e8edc8143036c065853b001202845818527067a03cc3f083ec81e7179408840a181b6032c07d80a10f261e5c07680f2821315cc0ea8157090e116c11e40f386b214ec442855510be3e140c280f3066103ee00491d30f2503b6235911881b7032c06d80ed07da047c07d8b050ef62c0207dc0cb0a76036c87880ed07da14943f08307023e0d6442f8f85030a04ec43088470ff60024046914301f62dc42a48b15052a042417940fb8a4a1dec36c8b190af202540908b5508de137423e8f29167503b6065853b01b643c442f85252836037423580ed01f62c02088d1d3160903ee7c280090b062bc48a18afb04760d3c3bd8b0508de12fc8248af505be2be4271821881db0024292853b21e221a43d7885f01721e5400480b9283603742c1823b1f023e1436c8021136e035472d8ff312ea195c37a83211f9a16ec0328eab1cd2116c12392ad03ee239a06dc46b15ee036c1f6808d01da03ea084c3ab047e0782076c9af26c6230c5858815012a09e459e40db801202e42498b4916164d8c59f83831562064475240cb832a2a7454680cb011a018429b80db02322a8419e87e081b7032c030846b152a047c14440cb8012036c550833d01962a546a4853901d3474c55140cb8196)))) (q (q (ReplayFast.packedGroup 6 0x1eb45b887870dae40341c78b6d0c4218dc34a81a7241d01560328c13011a14e42a988611f12217c7c0809500aa41ac0504095811a0194609800d0012028404a833906b602d452582fb0cae4efc07c4095982614e42a9885f001a025458f84af032e2a5a04ac00d0026229c59484af032e049a046c06500262d545b9810b01410196032808d01420254052c06f161a148c4d840958aae217c0068009047612cc0098f8101560dac7f980f0811b028400680b709660304075406580ca02340508339012a14dc0728355132502360648065016e00247d38013011a1e1c5b8408d8a6e0df404a800d002602343ca8aa30e6e309c0a982fb24020292032c01300ca2caa060c3490026002411d87891f4e192c90f93731282431c14f86ee816f00340698bbd0182226c29b855310be21847c08f89016e41ac00480ef06720d6c05a8a4b05f6195c07c93bf00a903e6559810b157903be0608bbd01a6226c29b855310c202dc42f8f8120d63e2407c80ef00a903e6069889b163e042c59440ef81a6226c05b8f89001a12bc0cb860c816f004c05b8b7281832ef406085390aa621a43d780ef01e70ce494240ef81422ef406085390aa6217c7c0906b01de2c1c006800904762ef429c855310be0dac7f98f8101a6004c078c197024503be0758bbd018214e42a9885f001a065c3c480ed895e2a7a075d263001903065de80a10a6e154c43487af00ca037c48680c101cb004c58c40c1802602845de853701be0234551924d001902960098abe811b0d640c6406580261e245b84043902e207c07b89be803f19040df823b277e4dca006c0a5001a0194234811501820232006c0a5011a0394075800d00ca007c065804301da2bb429389b081db019456f40eb80ca045406040e580ca15f4006804313622b7a060c53900ca00340218adf01730d6c0c640a180420322046c01315de019605280b9011a14e4006804300ca149c4d380b900ca023406084690a4e0282060c00d008603fc004825d00ca2c9c046810b163e149c4d58b2506820d941518b1d05562f3443086f50dfe3e24583875506e628440a980a70e1e1aec17682ad0e7e0c6419488d70355019607f800904ba00340468539008601940608339101e018440b881f1f02205413c846901c903a60a982ee81cb02340838b4e818301940468469001203040658877135633d2065c0130fdd03063ba80a193562c92032c0ff011a14e4006804301820ce44078061103e205405080651361028600480a104b9030604680cb01822c92065c11f163902e6046800d0086008468e89b1004227c205bc10b019502360068043011a149c3a7802101a6226c29b80a5134e037a059c01300421d3c069889b0a6e2d244258b6c811b02cc006804300260024010808d01722dcc1be8013016d02e61ab825d0a6e02540c640b79f4e11a413440b3801a010c010800904ba023429b8053134d02960cb800c811b00340cb80de80a7004c2928b48801b0084006805315150036029800d014a02342348a9f0f1a179405c40a5801a014c0528787154102960298a9e811b0234029c0530a760034345800904ba02941f680e906ce2bb429380e50aa90296052800904ba014c0068919111e3e1442f91ab0166149c42188a1016e11cc0d9878d163502de4478843016e1e3458e40b7911e2d12059c0b7168d029600680a5246228f2052c00d08d20034052805301de03ac4ff800904ba3474059834101e227cc270878d01d902ce004825d26c627b41a580b281e311b400640ed8dda02e2075d231150103961a087430a7605dc42f88611f0203dc0d18f890ede1db401f87550df61bdc30986bf0cd1014e00680530f0e2baa029c009014a14ec006825d0f161e1c3d380e512323e1442f91ab00a625fc19c8b0080a7014c2338ce081cb1e1c4ff40df80262caa052c0a501be042406440df81be029460987b081bf27ac4fb80a5001a002412e89ff04f221a43d78a0110aa1e344f840a583fa003204ac0130a462d52006c095001a2a7204ac0df014a025400680e5023226ac54540e580124ed454f40df8026003455140a5801a023454580fd13550256006808d151603944d5408d80262a8a030c33911f9003629d800d000a0d2c030808d012a029448c888f1f0a1f6c42f88c304f246ac07c936301be03ac5b491d10bc60a541d740eb92323e1442f80fa81bf00141a58013199e03ac2d58d12814b27f404ac00d00c202549b087b10b12148c07880a4812b0234002834b012a03bc9b180b393de16ac4ff4095811a018429d80ef230a230c40a827913ed00360798ae9019202cc08180f3012a03b42128149001a4d8c1b3874307da14ec0bb8555179a26640c68fd510be037c32c8f8526a212ec28087f104722bb456e8adf06820da426540ed81da03cc04a8009276a2baa076c10301e603b4084c3ed15da042c57140ed8afa0d9c1f6853b031a03b456f410381d203ce04a80b312321f6c46180f326c2040c293858f020f002418593b516d5040e3d880b281f709e45a740f980262db2079c0b3012a1ec42c4852301e3032c009800916e64ed45b840cb80262d52059c9eb01de27f468e89aa812b14ec0bb80d3012a032c1f680f10e821d3c29383411136155442f88611f121d543ab86bf0d7a03cc1b38bcd1faa03dc2d485b70c2602cc45f884b1389) (ReplayFast.packedGroup 6 0x77c7b340b381be0bdc059406580a601944e3936100ed04461a392b4821b3dec950410b801a0242084c47f1449041e19e91c48207276c04640ffa1de0252002c005125103f600282e081f700149fc40f9800a209a07bc00516c903d600284e681e7001427440f1800a13b2077c005139503b600284ee81d7001463840e5800a333206fc00519b503560028cdc81a7001464540cd800a347a065c0051a4103260028b568183001454d40bd800a2e8a05cc005173d02de0028bc0816b001467240b3800a32ea055c005197902960028bf481430014568409f800a2c8a04dc005124502560028b4c812700145b14091800a27ea046c005156d01ee0028c2280f300146434077800a3252033c00516c101960028d2a80ab00145e14053800a34b2026c0051621006600c8423093d012e0028b6680870014573403f9e6e3cc41f58f32807b0014599403b800a2d0201ac005156e03d45684029800a2bf2011c005006900860028c3518ce43bc62c401f800a313c6798ce523ea31f200bcf351e6e3cc41fa80051e6a3cdc7988ec710b612447de40138c5e02fc10891e0801b001401e400987ce0242002c00d0012001400b9337005200fc2f2803f0052002400280a1001a00ec009801f20d6230c46288150f5e09e41558ea50f260024002800d0076004c1698b3d09be2ac200fc029007e0024002800d04760084011801706ee007c01d8013162e0b4c585852501aa195c94e403f807e149c0148009000a003411d80210046005c1bb801f014200ec0218b06807f00a40048005001a08ec0108023002e0ddc00f80a10076004c5948b0705a60d8437f8077163900a6014803f067a149c0048005001a08ec0108023002e0ddc00f80a10a6e004c2248b18807f0024002800d0076037a014c009000a003411d80210046005c1bb801f014214dc01d834b00262dcc5958b19013e0b4c029855510d21ebc7528abf037a0eec5b88f7f04be1b6496881dc803f0d2c365896b02a61acc41b8eba802f00240108005001a00ec0cd40098042002400b801f0f1a2c0200fc01700262c140048af3003e1794581401f802e1e1c5804009802e00fc004800d003e065c01485271bf62a3201fc01f0052005c2f28af28053005c581804d007e005c5798013160a00a400480a10046032c1848af70a4a0aac5e9885f0dfe03dc57880d9151900fe0098017160a2bcc1ad8aff005200341358557017a217c431833706763e043d68ac304ee25a412e86ff0cae01ec58081e3201a015431092b68053007c00b8af9001a005c00985390a46155442f8f81014201ec004924d151a37ec0cd401f802e004c5824017805202842708009003e003400b803f00f2149c025819708ce37ec549404b80f2149c2338066807f028427080130135005e01480a109c214dc01f801f2232005c02580650f1a065c2aa885f01ee2a544258a9c80cf26c458d40658142138400b91190a6e155442f8f8101ee019429b8013017202aa032c00d249a26c4548404b8142138400b800d168e0aac42f8f8101ee41ac0498aa0802f44640508537001200340098b3b16e602cc2aa88690f5e1e34595890d002e310458c403f807e007c01480a1057214dc0098b710aaa217c07b8064807f2c9c00f801305721cca00fc01f0f12012c00f803f01422c549b18065832e2a7a025c01f00121e240cb803f001a1e2411d8a9f278237ec9e2851c807f004c5b8401f803e012c01f800901420334037835b0a7202949da889f031900fe014804b003e00fa021c3610a1d00fe59380130012028426e80ab163e230c9da881505562c7200fc021019200a427084dd00960034004801f0f0e00fc19c835b00aa0e14021924d152d01561a7852f0dae40341c78637034e44a439f88e704b2068459a403f869e2c7c01f8b1a803f00a4025800d164e0ccc00f8094809700a4025801316322cac1aa80130012028429b84dd16e22d549da80530319012e0148013001202841a784dd09c22dc45aa8b3b007f1b5c80686470c6e069c03340298042019401480a10a6e0034004823b007e012c1b580550a4e154c42f8f811fe641ac0cb8a8e80ab0024006836b032e02da025c03f014214dc009804b0a4e02d42a9404b965201bc58b403f814214dc0098b1916e6149c2a9885f10d23e143d79143121a3f22014c0eb00ca01540068009032e028429b83470476029c1b8808d016e149c1a0803f0aa6188442f8fc304c23e04257804b153e0fcc3c68657153a1da46a486f5152a031c01440b7801a08ec5508ff3111902360068009014214dc11d80a706e2004c5b985270682154c5b888610f1a3e2405987570eaa188435d8fc3053a031c01480150e7607cc4f08d0d0771005e0068013002e0e1a032c065011a02dc0048023001a08ec1b5837d032e223400680131f023fcc09140b780ca023405080130aae02d642f88691f021ebc07980aa803f0d3c297801e811b01940468789032e00342ab80ed10bd0236004834f00aa14bc006808d003f3e9c06586e10d9e06a400f408d80ca0154046835b0aae043443440958a3a26c2046c009069e003458e8525249a2a441b38e5b083e2c9c37a81f50dae1734806406580aa004c050808d10be21a40328f851f021ebc58c890d22863f6c055408d814214dc00985532356026c029406580120d3c009852f10c6)) (q (ReplayFast.packedGroup 6 0x14c20a85af0131011e00f8e491df6014c017c02f0073100477c402f803e017c724401f803e3bec2098409081e3bf477c8ef701f23afc0178efb003e104c77e840f1dee102477c85b301f23afc0b78ecf00fe01a403b402f9df612dc0b78ece803f3bec00f8ef900ae3bf402a8ef71e2a11a477a8efb003e3be402b8efd00aa3bdc2cd820f1e0a3c5402384431dd6170403582cd005e42c40f28203011e461c4b68ea8805f3bec00f8ef900ae3bf402a8ef70b36083c78284b51e2a011c2218eeb0b8200ba00fc44f1e0201cc77d80971b3e007c1f284510966000475480391dfa102c77b806d08d211ac34b8067012245b4781848f0b2203bc0668a970e7601140708f050196034c2db86ab0cb20a1c41e821f10b2441a036c11300723bf4353847a807301cc00f83e50966113c7808efb00da3bdc02386a91dfe1a34033846908e200e4057848d040603cc7fc8404803f113c7808efb0b8e175477e8eeb00da05c477b8ecf0d523bfc2c2868d003e3bd202fcefb00be0172038c05f080e3be202fc0711dee103477d805f096e3b3c03a80831dfa3bd411682171fd601ec775807910fe0bc453c816d1d7d01e677d88710e6e3c0a02fc0711dee017c77d840d1dfa16cc03f8077a23e01da03ac0751df501c61e48083073e1054019805f1df601c44128829105a40bc7fb87bb217e002478282030b8a1cec04090031e06123c03c40818792020c1cf84151df640bc85f8f050406017c34e8f010b7201dc25b8ecf1fd62772038c3c901060e7c20a8efb21663c0c038873900eb001478240718792020c1cf84151df642cc781807104061a9c2cc8efb0c12448c78284b5217e20d47fb8081091a009c90f40719df642cc781803300be00243d9902f217e3c1403a80710b7212cc889409d88d6024204cc44f1e01013e029803d1dfa013c77b40898b3e02247b284bd1ed5022625b811481030f9c07a407f87ce03c203cc3e701d901de1f383d080eb0f9c1e7407187ce0f3201ec3f7007901b61fa803c80cb022401e405d87e200f202bc3ef007901561f4803c80a70fec01e401f8b6a007a028c355031d013e2cd80508093045c07b40458002008c08740418a52025201fc13b057500be0359180804f008c08540259f0e4d4200fd0df041a220200ec0210096009c00e81970332007c1b580c104760094101804d068e4d8c2a08029138e1fe417b82911f9a1ae42a1821a803b06640138021032e009400f8091005e1e34033801d017a03549b080ea803b010c01281990122007c0cb8027004200bc3c680670406076c01f80b900aa007417b91be807f076c10180e126c24b6417b80aa805f080c05980b701be01dc07081db25b1009e010804b005e08ec0cb819906d202441a380c1138e07d401f8041044e01fc013404183ea08ec1b483470222036c0638044807f065c017823b06d2007c0608ff3115a271c0f981f500ce024c3c4802901ee43bc1a091e7012a00ec05380db019e0acc48d402f805e012a012c021011a012c012802f833202440cb80c100864d8401f4025847600946ef938303ce07641594025833202441c58197003e0d1c01280c10c2200fc345802f0f123e9c298864b00a6037c03291af1f864d8c0f487f900ae01b201fc06700631e34049402f832e066400f838b004a030411d802901ee013402589c726c63fcc0f587f9115a193451a80fe804b08ec049878d0f12019c060802901ee012c01d8ff3115a4ec2010c7830125007e0cc810a803b02e417b8f1680371e1402540198332024200bc65723a900560148339013d004603380f7001f1e1c049400181264bcc0cb817911e6046400680010f261d1c00c801500ea03f40468f17001e330477a87bf040e104472f400f832e065400a8019023200340bc8155211623cc0008793003a03f43a385470966006c008800f008205d400b873b01a1006e3c985050a62273a008c5150836273a007c011032a4bcc0cb8001002a006408c800d01fa3cc40bc8155211623cc3c9808d00ea1d1c2a3851f090a003c3338e910036109c05f8f3911ce028200dc0b500f24b0c072400f801e006c7e28467208201240ba401b8c8a16c200ac15500324bcc00a800f014624b40ba804f044500560aa8119032e23cc000879302f2422c00e92f3001a00643a3801b0836151c2988445006201040fd8175062e0c8c0388099002a027405d843f0eca1cf49c7401d88fe020200dc00102aa4bcc0ca8119001a006423d8353015a1814250801b08ce45ea000c00100333a9c2288e6a80034bcc0aa801d06a600042a390950e761cdc23f805d051a039c0ca801f1fea3d2c1e18019268202ba00cc109003205d200fc4ad02e62674115808c803b11a400e401b82ea006c4968229020500762368155003a40044ac83c0803b055400e8515088e219200ec7870a660434979819702320034479804b126e11b4000803d02aa422c0ca854702f2147c242803f0a22007406b8025003e0e1440c881d1f121f140108105005e1cfc30d86011c8e03f469f4105823223cc0aa819702f21cec266863102360374082403f8f0e14cc086846d00020464006803d11e605540cb81790bea1cfc26683b5023600c405180fd007d046e459890e821b1e1c47981970d7611a404f804b021a03da08cc195012100be90d802f0e7d045e45a803a822b) (q (ReplayFast.packedGroup 6 0x3dc3c980050016030400083730192024c77886f500220bec04688d7142212c415640118006002400780050016030400080c901ee027c0258ef10dea03a4048800d0052000c004800f01ee005404f800701421e4c002800b01824cdc02188fd10323e248778095009600040648ef10dea054c00080d911760222002c0030012003c048879300960034014809f009a001448680c90126205c0008f8501821bcc48e8042801f002402580030122003400a809f0016030400080c90a7a00140078067101e4934021400b80064422004c0130006002402693a101ba153404f80930cc61dec38a845d01d2010c00b80f68013000c04f8091001a00a400480c1112a0324022809280130024001809f01220034014890d10323e2404980670006027c17a83550ef603dc024855d00c60252003c011000e002c03380098f02024a003c0230006066c049804b0016019c00780f70006027c004804d0032032477886f5000e1aec353873e800f0024026815306e6000c04f80910016019c00780f70032032477886f505da0a3c8f888191f1243bc04a80e9110600ec40b835b0e860a8c19d8249254240d427a92b1101a11cc021824b1176001c0e888028033000c04f881b012a0104062400b8016024a009c0030335002e001809f00460244005813b0026012c3bd80f700320aec06040198012054c02640138276002402681530006027c06080250f31002e004804d00160dcc3458003013e0004789904301920374021806106ae205c7c087fb267241e402586570ef60212005c0030f910026001809f0676026c1aa800901ee009c0148291121a205c7c28f8101261dec025874300de0324000854301f6030440690c126a208d411986f5027605040929095012900260498003013e006402280130182012c00580910012019c21084770075006600480670f02004c06080c926c6012a009c1190017000c04f800d0052243440c809305220024033874106aa002c07d80c125622254021891d0191002e00680290006027c17a83550aba0254009803b0126002403387810052002c07380c88017000c04f806f00950026001809f00120bd4014810b0006027c00482f500520be40468355032a030400580411f2d002e054803f245d00263148003013e1d3c3a083550676026c8288107102e206427884f51ef614a43fd87f51f121d4c004800b00860dfc1188459101a030c2c982930cb6197c363400b8006027c1aa9051102e3e0400c8003013e0d5482888171f0a1a2c00581810192450c99f80c080171a2c00187928013000c04f833b0c520d5482888191f121d4c40e87ad0d161d3c04d868f0012002c11a80110d7e1af445f88890d221e4c3b3866a8033195c3b786870095004601380288017000c04f862906aa414440e87ad067620647c487530fea205c083852909ea1d049aa8051101a093c01b82930016082434a40098c520d54828881d0f5a1a3c19d88191f121d4c3fa810709ea13cc40b8741010e0dfc118845903b600dc4068593052606e43ee879b0cb61852001c019003a024c050878d001a00a419f8197018200441b58003009a019c004878301ee012c314822f26c600ac45680c923c21d6401d891f01290046008819701810046001804d008600340148291003e019c0088341003a028411883150035007e02193610042012a001c00300131e2404940038332000c101819701ee007c02180210011007e0cb810b005202440188067003a028431480c101f60d8c0708231098222f43eb87fd23de41e492d804b0cae0e04064400381ee0074050808d0332042c01481b1003e000c83b9191232e1b0425680948007000c723913b232e47ec73682171eb1007e0d880028013023406091ff00950016014806f0099000e00f8e49005e3b3c77a8005045a000c16482cb1dd63f3402a4003805a007c7248ef5000a3bf410b8efb00a608b40178ecf00b6000c00487b30f6e3e444058ff721be0c0417f807f1dd612dc77c8fcd22ba0b947f2823b0069000e00f8e49000a3bf477d8053005e3b3c02d800300663bdc01e84b7007100f63e9807e805b007c7248ef5000a3bf410b8efb00a600bc767805b1e0a4394167807f10a2215c3e687bb028e000c0044005803e392477d802d1e0a001477c84071df6007c724802f1d9e00b478280051df23bd4167803d1dee451c2288e8b1d5204040238eeb04460bbc10580a4808f4c9445d9095013a3ac2016cef5003e392477d802d0406082c775805900ba00f477c8ef7229e42da016c01f1c9201540178ecf008e101c77d801f1c92017401e88991df23bdc34e914708a242dc7808e8b1d52453c01680b10202022c77587b304de038a023c01f1c923bec11180571d7e0164023804e80b3007c0388e4880af007c0179358808f007c7248efb012e367c02e803d1df23bdc21a8431099a22ea017c01f1c92015477d801f1c9200bc77b803d008e101c77e402f808e3bf400f8e491df6025c6cf859b00ae00bc02e8ef910e6114403e8e8b1d52113475c84b3099211040458eb10f6e12347fb80f280af011c77e801f1c92015c101801f1c923bec02e80651df242ec238809080af100c02ac05f1df1011e00f8e491df6014c2ec80471dee105402a8057204621fc178801f1c92269402c84511d51015e00f832c80ab176400f8e491df6) (ReplayFast.packedGroup 0 0x1180070142000c04f8091001a00a4004804b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34971 : (runProg 6 (evenMask 217) (s34971,get4 s34971 0) p34971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R (R Z4766 u14 14) u78 78),Z988,Z988⟩,⟨(R u104 Z1845 104),(R Z5370 u60 60),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2672,(R Z6524 u92 92),Z2672,Z2672⟩⟩,⟨⟨Z139,Z3800,Z139,Z139⟩,⟨Z1193,(R Z4901 u60 60),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5541,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),(R Z6849 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z354,(R (R Z4146 u14 14) u78 78),Z354,Z354⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R (R Z5124 u14 14) u60 60) u78 78),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2312 45),(R Z5776 u60 60),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3020 u60 60),(R (R Z7508 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4350 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5205 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6228,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z4801,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5408 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨Z179,Z3855,Z179,Z179⟩,⟨Z1304,(R (R Z5071 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2179,Z5592,Z2179,Z2179⟩,⟨(R u128 Z2877 128),(R (R Z7056 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z459,(R (R Z4168 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z5846 u112 112),Z2329,Z2329⟩,⟨Z3041,(R (R Z7575 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5252,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4825,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R Z5449 u112 112),Z1967,Z1967⟩,⟨Z2775,(R (R Z6752 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z266,Z3884,Z266,Z266⟩,⟨(R Z1356 u92 92),(R (R Z5088 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2211,(R Z5658 u112 112),Z2211,Z2211⟩,⟨Z2965,(R Z7204 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z529,(R (R Z4186 u14 14) u78 78),Z529,Z529⟩,⟨(R u29 Z1507 29),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R Z5988 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7643 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨Z1760,(R (R Z5304 u60 60) u112 112),Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z4867,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),Z5493,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,(R (R Z6819 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z308,(R (R Z4126 u14 14) u78 78),Z308,Z308⟩,⟨Z1402,(R (R Z5106 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2247,(R Z5714 u60 60),Z2247,Z2247⟩,⟨Z2989,(R (R Z7337 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z554,Z4286,Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 Z3198 128),(R Z7688 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z959,(R Z4708 u112 112),Z959,Z959⟩,⟨(R u103 Z1809 103),(R Z5337 u60 60),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2650 u60 60),(R (R Z6476 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R Z4781 u60 60),Z993,Z993⟩,⟨(R u104 Z1851 104),Z5378,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2676,(R Z6542 u108 108),Z2676,Z2676⟩⟩,⟨⟨Z160,Z3820,Z160,Z160⟩,⟨(R Z1198 u88 88),(R (R Z5058 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z5558,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R (R Z6905 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4151 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1471 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z5787 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3024 u60 60),(R (R Z7515 u92 92) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z750,Z4380,Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5223,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1039 u92 92),(R Z4810 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1945 u40 40),(R Z5416 u60 60),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2749,(R Z6632 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z184 76),Z3866,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1322,(R (R Z5075 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z5606,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2893,(R (R Z7083 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4172 u14 14) u78 78) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z5861 u60 60),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z7583 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4502 u60 60),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5258,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6368,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z4837,Z1095,Z1095⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5454,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2779,(R (R Z6794 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z285,(R (R Z3978 u14 14) u78 78),Z285,Z285⟩,⟨Z1360,(R (R Z5092 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2230,(R Z5669 u60 60),Z2230,Z2230⟩,⟨Z2973,(R (R Z7229 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z538,Z4202,Z538,Z538⟩,⟨(R u93 Z1530 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6006,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4652,Z927,Z927⟩,⟨Z1765,Z5314,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),Z4875,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5521,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R Z2810 u39 39),(R (R Z6824 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4132 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1407 u92 92),(R (R Z5111 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5723,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2993,(R Z7351 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z558,Z4298,Z558,Z558⟩,⟨(R u93 Z1580 93),(R (R (R Z5187 u14 14) u60 60) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6172,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R Z7714 u92 92) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z968,(R (R Z4753 u14 14) u78 78),Z968,Z968⟩,⟨Z1820,Z5345,Z1820,Z1820⟩,⟨(R Z2654 u60 60),(R (R Z6484 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z4788,Z1003,Z1003⟩,⟨Z1860,(R Z5385 u112 112),Z1860,Z1860⟩,⟨Z2680,Z6552,Z2680,Z2680⟩⟩,⟨⟨(R Z165 u12 12),Z3825,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5062 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4156 u14 14) u78 78),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u29 Z1476 29),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z5803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3030,(R Z7532 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z760 80),Z4422,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u128 (R Z3313 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z4814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1951 104),Z5433,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2757,(R Z6648 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,(R (R Z5079 u14 14) u78 78),Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z5612 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4176 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1497 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z5964,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3049,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z894,Z4518,Z894,Z894⟩,⟨Z1752,Z5273,Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),Z4850,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5461 u60 60),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2783,Z6803,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u78 78),Z3996,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1375,(R (R (R Z5097 u14 14) u78 78) u112 112),Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R Z5690 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2979,Z7311,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z543 76),Z4252,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1552 u78 78),(R (R (R Z5175 u14 14) u60 60) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6020,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3179 u64 64),(R (R (R Z7668 u24 24) u88 88) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z931,(R Z4676 u112 112),Z931,Z931⟩,⟨Z1789,(R Z5322 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z4887,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5527 u112 112),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u103 Z2819 103),(R Z6829 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4136 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1411 u92 92),(R (R Z5115 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),Z5742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z7496,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4314,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5191 u14 14) u60 60) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3242 128),Z7736,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z972,(R (R Z4757 u14 14) u78 78),Z972,Z972⟩,⟨Z1827,Z5352,Z1827,Z1827⟩,⟨Z2663,(R Z6496 u92 92),Z2663,Z2663⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1010 u24 24),(R Z4796 u60 60),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1894 u39 39),Z5401,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2713 113),(R Z6574 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3843,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1287 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z5583,Z2158,Z2158⟩,⟨(R u128 Z2868 128),(R (R Z6977 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4164 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5841,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R (R Z7568 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4454,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5234,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6284,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z4819,Z1065,Z1065⟩,⟨(R u104 Z1963 104),Z5441,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2770,(R (R Z6719 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R Z5084 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2199,Z5616,Z2199,Z2199⟩,⟨Z2942,(R (R Z7114 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4180 u14 14) u60 60) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1501 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z5980,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3080,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z907,Z4538,Z907,Z907⟩,⟨Z1756,(R Z5295 u60 60),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z4858,Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R Z5489 u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2789,(R Z6811 u108 108),Z2789,Z2789⟩⟩,⟨⟨(R Z298 u78 78),Z4044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,(R (R Z5101 u14 14) u78 78),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z5698 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2985,Z7323,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z547 76),Z4270,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1556 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6056 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3183,(R (R Z7675 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z936,(R (R Z4698 u60 60) u112 112),Z936,Z936⟩,⟨(R u103 Z1798 103),Z5329,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R (R Z4895 u60 60) u112 112),Z1186,Z1186⟩,⟨(R u104 Z2075 104),Z5535,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u103 Z2823 103),(R Z6836 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4142 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1418,(R (R Z5120 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u45 Z2304 45),(R Z5758 u60 60),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,(R (R Z7503 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4328,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),Z5198,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7752 u108 108),Z3263,Z3263⟩⟩,⟨⟨Z983,(R (R Z4762 u14 14) u78 78),Z983,Z983⟩,⟨Z1834,Z5361,Z1834,Z1834⟩,⟨Z2668,(R (R Z6508 u92 92) u108 108),Z2668,Z2668⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R (R Z4767 u14 14) u78 78),Z989,Z989⟩,⟨Z1847,Z5375,Z1847,Z1847⟩,⟨Z2673,(R Z6528 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z141,Z3806,Z141,Z141⟩,⟨(R Z1195 u88 88),(R Z4902 u60 60),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5546 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,Z6850,Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4147 u14 14) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5125 u14 14) u78 78),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z5777,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u60 60),(R (R Z7509 u24 24) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4370,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5207,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,Z6240,Z2522,Z2522⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4802,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5409 u60 60) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2743,Z6592,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z181 76),Z3856,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1307,(R (R Z5072 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2180,(R Z5593 u112 112),Z2180,Z2180⟩,⟨(R u104 Z2878 104),Z7059,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z469,(R (R (R Z4169 u14 14) u78 78) u112 112),Z469,Z469⟩,⟨(R u93 Z1490 93),(R (R (R Z5143 u14 14) u78 78) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z5847 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3042,(R (R Z7576 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R Z5253 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2555 113),(R Z6360 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4829,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z5450,Z1969,Z1969⟩,⟨Z2776,(R Z6753 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z276,Z3885,Z276,Z276⟩,⟨(R Z1357 u92 92),(R (R Z5089 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2212,Z5659,Z2212,Z2212⟩,⟨Z2966,(R (R Z7215 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z531,(R (R Z4187 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1509 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5992,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z923,Z4588,Z923,Z923⟩,⟨Z1761,(R Z5306 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z6432,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z4872,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),Z5498,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,(R (R Z6820 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z321,(R (R Z4128 u14 14) u78 78),Z321,Z321⟩,⟨Z1403,(R (R Z5108 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2253,Z5718,Z2253,Z2253⟩,⟨Z2990,(R (R Z7341 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z555,Z4288,Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5184 u14 14) u60 60) u78 78) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3199 128),(R (R Z7690 u92 92) u108 108),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z960,(R Z4728 u60 60),Z960,Z960⟩,⟨(R u103 Z1810 103),Z5339,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2651,(R (R Z6478 u24 24) u88 88),Z2651,Z2651⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z997,Z4783,Z997,Z997⟩,⟨Z1854,(R Z5379 u60 60),Z1854,Z1854⟩,⟨Z2677,(R Z6544 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z162 u12 12),Z3821,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1199 u88 88),(R (R Z5059 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2133,(R Z5567 u112 112),Z2133,Z2133⟩,⟨Z2840,(R (R Z6947 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4152 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1472 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),Z5798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3026,(R Z7517 u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z755 80),(R Z4402 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5224,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2526 49),(R Z6250 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),Z4811,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1947 u40 40),Z5419,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,(R Z6636 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1323,(R (R Z5076 u14 14) u78 78),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z5608,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4173 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R (R Z5863 u60 60) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3046,(R Z7584 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4504 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5259,Z1736,Z1736⟩,⟨Z2574,(R Z6376 u108 108),Z2574,Z2574⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z4838,Z1102,Z1102⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5457,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2780,Z6796,Z2780,Z2780⟩⟩,⟨⟨Z286,(R (R Z3979 u14 14) u78 78),Z286,Z286⟩,⟨Z1368,(R (R Z5093 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2231,Z5671,Z2231,Z2231⟩,⟨Z2975,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z539 76),Z4216,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6008,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7656 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z928,(R Z4653 u112 112),Z928,Z928⟩,⟨(R Z1786 u39 39),Z5315,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z4883,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5522,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R Z2813 u39 39),(R (R Z6825 u24 24) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z332,(R (R Z4133 u14 14) u78 78),Z332,Z332⟩,⟨(R Z1408 u92 92),(R (R (R Z5112 u14 14) u60 60) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5735 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2994,(R (R Z7489 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z564,(R Z4304 u60 60),Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3233 u64 64),(R (R Z7716 u92 92) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z969,(R (R Z4754 u14 14) u78 78),Z969,Z969⟩,⟨Z1821,Z5346,Z1821,Z1821⟩,⟨Z2659,(R (R Z6486 u24 24) u88 88),Z2659,Z2659⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4789,Z1004,Z1004⟩,⟨(R u104 Z1863 104),(R Z5387 u60 60),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3826,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1267 29),(R (R Z5063 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2152,(R Z5577 u112 112),Z2152,Z2152⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6972 u24 24) u88 88),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4161 u14 14) u78 78),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u29 Z1477 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z5811 u60 60),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3031,Z7537,Z3031,Z3031⟩⟩,⟨⟨Z776,Z4426,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6268 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),Z4815,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1956,Z5436,Z1956,Z1956⟩,⟨Z2764,Z6664,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1330,(R (R Z5081 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4177 u14 14) u60 60) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5968,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3050,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3050,Z3050⟩⟩,⟨⟨Z900,Z4520,Z900,Z900⟩,⟨Z1753,(R Z5274 u60 60),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z4855,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5463,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2784,(R (R Z6806 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z295 u78 78),Z3998,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1376,(R (R Z5098 u14 14) u78 78),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z5694,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2982,(R Z7313 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z544 76),Z4254,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1553,(R (R Z5176 u14 14) u78 78),Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),Z6024,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z932,(R Z4684 u60 60),Z932,Z932⟩,⟨(R Z1791 u39 39),(R Z5324 u60 60),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),Z4888,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z2068 104),(R Z5529 u60 60),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2820,(R Z6830 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4138 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1412,(R (R Z5116 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z5745 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,Z7498,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4316,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R Z6190 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3243 128),Z7738,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z979,(R (R Z4758 u14 14) u78 78),Z979,Z979⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨Z2664,(R Z6498 u92 92),Z2664,Z2664⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z4797,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5403 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6576 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3847,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1292 93),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R Z5584 u60 60),Z2159,Z2159⟩,⟨(R u128 Z2871 128),(R (R Z6978 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4165 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,(R (R Z7569 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z4458 u60 60),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6288,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4822,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1964 104),Z5442,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2771,(R (R Z6736 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1353,(R (R (R Z5085 u14 14) u60 60) u78 78),Z1353,Z1353⟩,⟨Z2205,(R (R Z5644 u60 60) u112 112),Z2205,Z2205⟩,⟨Z2946,(R (R Z7116 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4182 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1502 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3083 128),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z908,(R Z4542 u60 60),Z908,Z908⟩,⟨Z1757,Z5297,Z1757,Z1757⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,Z4862,Z1139,Z1139⟩,⟨(R u103 Z2016 103),Z5490,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2791,Z6813,Z2791,Z2791⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4122 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1386,(R (R Z5102 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2241,(R (R Z5699 u60 60) u112 112),Z2241,Z2241⟩,⟨Z2986,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z548 76),Z4274,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1557 29),(R (R (R Z5180 u14 14) u60 60) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6058 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3195 128),(R (R Z7680 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z941,(R (R Z4700 u60 60) u112 112),Z941,Z941⟩,⟨Z1799,Z5330,Z1799,Z1799⟩,⟨Z2644,(R (R Z6470 u24 24) u88 88),Z2644,Z2644⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R Z4898 u60 60),Z1187,Z1187⟩,⟨(R (R u104 Z2082 104) u112 112),Z5536,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u103 Z2827 103),Z6839,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4143 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1424,(R (R Z5121 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u45 Z2305 45),Z5759,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z5201,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),(R Z6208 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3291 128),(R Z7776 u108 108),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z984,(R (R (R Z4763 u14 14) u78 78) u112 112),Z984,Z984⟩,⟨Z1838,Z5363,Z1838,Z1838⟩,⟨Z2669,(R Z6510 u92 92),Z2669,Z2669⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z4770,Z991,Z991⟩,⟨Z1848,Z5376,Z1848,Z1848⟩,⟨Z2674,Z6534,Z2674,Z2674⟩⟩,⟨⟨Z147,Z3811,Z147,Z147⟩,⟨(R Z1196 u88 88),Z4903,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z5550,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z6851,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4148 u14 14) u78 78),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1468 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R Z5782 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3022 u60 60),(R (R Z7510 u24 24) u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4377,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5208,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4804,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1924,(R Z5411 u112 112),Z1924,Z1924⟩,⟨Z2745,Z6596,Z2745,Z2745⟩⟩,⟨⟨(R u76 Z182 76),Z3857,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1316,(R (R Z5073 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2182,Z5598,Z2182,Z2182⟩,⟨(R u128 (R u104 Z2880 104) 128),(R Z7061 u108 108),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨Z479,(R (R (R Z4170 u14 14) u78 78) u112 112),Z479,Z479⟩,⟨(R u93 Z1491 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R Z5850 u60 60),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3043,(R Z7578 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R Z5255 u60 60),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6364,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z4834,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R Z5451 u60 60),Z1975,Z1975⟩,⟨Z2777,Z6766,Z2777,Z2777⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1358,(R (R Z5090 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨(R Z2967 u60 60),(R Z7216 u92 92),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4188 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),(R (R (R Z5162 u14 14) u60 60) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z5996,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7646 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z924,(R Z4604 u112 112),Z924,Z924⟩,⟨Z1762,(R Z5307 u60 60),Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R Z4873 u60 60),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5499 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2805,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4130 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1404,(R (R Z5109 u14 14) u78 78),Z1404,Z1404⟩,⟨(R Z2263 u60 60),(R Z5720 u112 112),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2991,(R Z7344 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z556,Z4290,Z556,Z556⟩,⟨(R u29 Z1568 29),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R (R Z7698 u92 92) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z962,(R (R Z4751 u14 14) u78 78),Z962,Z962⟩,⟨Z1815,Z5340,Z1815,Z1815⟩,⟨(R Z2652 u60 60),(R (R Z6480 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,Z4785,Z998,Z998⟩,⟨(R u104 Z1856 104),Z5380,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2678,Z6546,Z2678,Z2678⟩⟩,⟨⟨(R Z163 u12 12),Z3823,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1200,(R (R Z5060 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2136,Z5571,Z2136,Z2136⟩,⟨Z2841,Z6954,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4154 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1474 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R Z7519 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z756 80),(R Z4404 u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5225,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2527 49),(R Z6252 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4812,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1948 u40 40),(R Z5426 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2752,(R Z6640 u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z187 76),Z3873,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1327,(R (R Z5077 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z5610,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4174 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R (R Z5867 u60 60) u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3047,(R Z7585 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4510,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5265 u60 60),Z1737,Z1737⟩,⟨Z2575,Z6392,Z2575,Z2575⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z4843,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5458,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2781,(R Z6799 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z289,(R (R Z3980 u14 14) u78 78),Z289,Z289⟩,⟨Z1369,(R (R Z5095 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2232,(R Z5675 u112 112),Z2232,Z2232⟩,⟨Z2976,(R (R Z7236 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z541 76),Z4232,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7658 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z929,(R Z4656 u112 112),Z929,Z929⟩,⟨(R Z1787 u39 39),Z5316,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,Z4885,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5525,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2816 103),(R (R Z6826 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4134 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1409 u92 92),(R (R Z5113 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5739,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2995,Z7491,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4306,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z7734 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4755 u14 14) u78 78),Z970,Z970⟩,⟨Z1822,(R Z5347 u112 112),Z1822,Z1822⟩,⟨Z2661,(R (R Z6488 u24 24) u88 88),Z2661,Z2661⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z4790,Z1005,Z1005⟩,⟨(R Z1868 u108 108),Z5397,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2705,Z6560,Z2705,Z2705⟩⟩,⟨⟨(R Z167 u12 12),Z3829,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z5578 u60 60) u112 112),Z2156,Z2156⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z6975 u24 24) u88 88) u108 108),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4162 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R (R (R Z5135 u14 14) u60 60) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z5812,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3032,(R Z7550 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4442,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5231,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),Z4816,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1961 104),(R Z5438 u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z5082 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2197,(R Z5614 u60 60),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4178 u14 14) u60 60) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1499 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z5976,Z2382,Z2382⟩,⟨Z3051,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z901,Z4526,Z901,Z901⟩,⟨Z1754,Z5278,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z6406 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3729,Z87,Z87⟩,⟨(R Z1121 u24 24),(R Z4856 u60 60),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5470 u60 60),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2786,Z6808,Z2786,Z2786⟩⟩,⟨⟨Z296,Z4008,Z296,Z296⟩,⟨Z1380,(R (R (R Z5099 u14 14) u60 60) u78 78),Z1380,Z1380⟩,⟨(R Z2238 u108 108),(R Z5695 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2983,Z7318,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z545 76),Z4262,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1554 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6046,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3181 u64 64),(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z933,(R Z4694 u112 112),Z933,Z933⟩,⟨(R u103 Z1796 103),Z5326,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),Z4890,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z2069 104),Z5531,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u103 Z2821 103),(R (R Z6832 u92 92) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z343,(R (R Z4139 u14 14) u78 78),Z343,Z343⟩,⟨Z1414,(R (R Z5117 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z5748,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4318,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1592 93),Z5194,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z6192 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3244 128),Z7739,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z980,(R (R Z4759 u14 14) u78 78),Z980,Z980⟩,⟨Z1832,(R Z5358 u112 112),Z1832,Z1832⟩,⟨Z2665,(R Z6500 u92 92),Z2665,Z2665⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z4798,Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z5404,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6578,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z177,Z3848,Z177,Z177⟩,⟨(R u93 Z1293 93),(R (R Z5069 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z5585 u60 60),Z2170,Z2170⟩,⟨(R u104 Z2872 104),(R (R Z6979 u24 24) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4166 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z5843 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z830,Z4462,Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5237,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z4823 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1965 104),Z5443,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2773,Z6750,Z2773,Z2773⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R Z1354 u92 92),(R (R Z5086 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2209,(R Z5646 u112 112),Z2209,Z2209⟩,⟨Z2953,Z7202,Z2953,Z2953⟩⟩,⟨⟨Z524,(R (R Z4183 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1504 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3089 128),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z920,Z4546,Z920,Z920⟩,⟨Z1758,(R Z5300 u60 60),Z1758,Z1758⟩,⟨(R u49 Z2589 49),(R Z6424 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z4864,Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R Z5491 u60 60),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2792,Z6815,Z2792,Z2792⟩⟩,⟨⟨Z300,(R (R Z4123 u14 14) u78 78),Z300,Z300⟩,⟨Z1400,(R (R Z5103 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2243,(R Z5701 u112 112),Z2243,Z2243⟩,⟨Z2987,(R (R Z7334 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z550,Z4276,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R Z6074 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3196 128),(R (R Z7682 u24 24) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z957,(R Z4704 u112 112),Z957,Z957⟩,⟨Z1800,Z5333,Z1800,Z1800⟩,⟨Z2647,(R (R Z6472 u24 24) u88 88),Z2647,Z2647⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z4899,Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R Z5537 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z6841 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z347,(R (R Z4144 u14 14) u78 78),Z347,Z347⟩,⟨(R Z1435 u60 60),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2306 45),Z5768,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,(R (R Z7506 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5203 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u128 Z3292 128)⟩,⟨⟨Z985,(R (R Z4764 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1839 u40 40),Z5367,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2670,(R Z6512 u92 92),Z2670,Z2670⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3581,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z4780,Z992,Z992⟩,⟨(R u104 Z1850 104),(R Z5377 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2675,Z6536,Z2675,Z2675⟩⟩,⟨⟨Z148,Z3813,Z148,Z148⟩,⟨(R Z1197 u88 88),(R (R Z5057 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5554 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R Z6863 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4150 u14 14) u78 78),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1470 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R Z5786 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),(R Z7512 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4378,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5213,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),Z4809,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,(R Z5415 u60 60),Z1943,Z1943⟩,⟨Z2748,(R Z6630 u108 108),Z2748,Z2748⟩⟩,⟨⟨Z183,Z3861,Z183,Z183⟩,⟨Z1321,(R (R Z5074 u14 14) u78 78),Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R Z5603 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u104 Z2883 104) 128),Z7066,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z4171 u14 14) u78 78) u112 112),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5851 u60 60),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3044,(R (R Z7581 u92 92) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4494 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5257,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,(R Z4835 u60 60),Z1091,Z1091⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5452,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2778,Z6770,Z2778,Z2778⟩⟩,⟨⟨Z283,(R Z3955 u112 112),Z283,Z283⟩,⟨(R Z1359 u92 92),(R (R Z5091 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2229,Z5668,Z2229,Z2229⟩,⟨(R Z2970 u60 60),(R (R (R Z7227 u24 24) u88 88) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4194,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R Z6004 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,Z4650,Z926,Z926⟩,⟨Z1763,(R Z5311 u60 60),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5501 u112 112),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z2808 u39 39),(R (R Z6823 u24 24) u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z329,(R (R Z4131 u14 14) u78 78),Z329,Z329⟩,⟨Z1406,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1406,Z1406⟩,⟨(R Z2264 u12 12),(R Z5722 u60 60),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2992,(R (R Z7346 u92 92) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z557,Z4292,Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6152,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R Z7703 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z967,(R (R Z4752 u14 14) u78 78),Z967,Z967⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R Z2653 u60 60),(R (R Z6482 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z4787,Z999,Z999⟩,⟨(R u104 Z1857 104),Z5381,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2679,Z6548,Z2679,Z2679⟩⟩,⟨⟨Z164,Z3824,Z164,Z164⟩,⟨Z1254,(R (R Z5061 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2150,(R Z5572 u112 112),Z2150,Z2150⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6959 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4155 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u29 Z1475 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),Z5801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,Z7522,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6256,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z4813,Z1042,Z1042⟩,⟨(R Z1950 u40 40),Z5432,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2754,(R Z6644 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,⟨Z1328,(R (R Z5078 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2187,Z5611,Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R (R Z4175 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1496 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5956,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3048,Z7588,Z3048,Z3048⟩⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1749,Z5266,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),Z4845,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5459 u112 112),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2782,Z6801,Z2782,Z2782⟩⟩,⟨⟨Z292,Z3990,Z292,Z292⟩,⟨Z1370,(R (R Z5096 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2235,Z5676,Z2235,Z2235⟩,⟨Z2978,(R (R Z7308 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z542 76),(R Z4236 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6016,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3158,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z930,(R Z4674 u112 112),Z930,Z930⟩,⟨(R Z1788 u39 39),Z5321,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z4886 u60 60),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5526,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2817,(R (R Z6827 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z340,(R (R Z4135 u14 14) u78 78),Z340,Z340⟩,⟨(R Z1410 u92 92),(R (R Z5114 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5741,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2996,(R Z7494 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z593 76),Z4312,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1583 93),(R (R (R Z5190 u14 14) u60 60) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),Z7735,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,(R (R Z4756 u14 14) u78 78),Z971,Z971⟩,⟨Z1826,(R Z5349 u60 60),Z1826,Z1826⟩,⟨Z2662,(R Z6494 u92 92),Z2662,Z2662⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z4795,Z1009,Z1009⟩,⟨Z1871,(R Z5398 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3830,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1286 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R Z5580 u112 112),Z2157,Z2157⟩,⟨Z2867,(R (R Z6976 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4163 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5840 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3033,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4450 u112 112),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5232 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6276,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4817,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1962 104),Z5439,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1342,Z1342⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R (R (R Z4179 u14 14) u60 60) u78 78),Z505,Z505⟩,⟨Z1500,(R (R (R Z5154 u14 14) u60 60) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z5978,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3079 128),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z906,(R Z4534 u112 112),Z906,Z906⟩,⟨Z1755,Z5294,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z6408 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨Z1127,Z4857,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5488,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2787,Z6809,Z2787,Z2787⟩⟩,⟨⟨(R Z297 u78 78),(R Z4038 u60 60),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,(R (R Z5100 u14 14) u78 78),Z1382,Z1382⟩,⟨(R Z2239 u108 108),Z5697,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2984,(R (R Z7320 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z546 76),Z4266,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6054 u24 24) u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3182 u64 64),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,(R Z4696 u112 112),Z934,Z934⟩,⟨(R u103 Z1797 103),Z5328,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2626,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2626,Z2626⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),(R Z4891 u60 60),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2072 104),Z5533,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2822,(R Z6834 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4140 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1415,(R (R Z5118 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z5757,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,(R (R Z7502 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5196,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6196,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3246 128),(R Z7748 u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z981,(R (R Z4761 u14 14) u78 78),Z981,Z981⟩,⟨Z1833,(R Z5360 u60 60),Z1833,Z1833⟩,⟨Z2667,(R (R Z6506 u92 92) u108 108),Z2667,Z2667⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z4800,Z1025,Z1025⟩,⟨(R u109 Z1906 109),(R Z5405 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6580,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z178 76),Z3854,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1299 93),(R (R (R Z5070 u14 14) u60 60) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨(R u128 (R u104 Z2874 104) 128),(R (R Z7041 u24 24) u88 88),(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨Z455,(R (R Z4167 u14 14) u78 78),Z455,Z455⟩,⟨(R u93 Z1488 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z5844 u60 60) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,(R (R Z7572 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5242 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4824,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1966 104),Z5447,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2774,Z6751,Z2774,Z2774⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R Z1355 u92 92),(R (R Z5087 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2210,Z5654,Z2210,Z2210⟩,⟨Z2964,(R (R Z7203 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z525,(R (R Z4184 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1505 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z5986 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7641 u24 24) u88 88) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z921,Z4548,Z921,Z921⟩,⟨Z1759,Z5302,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R Z4865 u60 60),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),Z5492,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2794,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2794,Z2794⟩⟩,⟨⟨Z302,(R (R Z4124 u14 14) u78 78),Z302,Z302⟩,⟨Z1401,(R (R Z5104 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2244,(R Z5705 u60 60),Z2244,Z2244⟩,⟨Z2988,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z551,Z4278,Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R Z6076 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3197 128),(R (R Z7685 u24 24) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z958,(R Z4706 u112 112),Z958,Z958⟩,⟨(R u103 Z1808 103),(R Z5335 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2649 u60 60),(R (R Z6474 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z4900,Z1191,Z1191⟩,⟨(R u109 Z2110 109),Z5538,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),Z6842,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z353,(R (R Z4145 u14 14) u78 78),Z353,Z353⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5123 u14 14) u78 78),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2309 45),(R Z5774 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3018,(R (R Z7507 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5204,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),Z6224,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u128 Z3294 128)⟩,⟨⟨Z986,(R (R (R Z4765 u14 14) u60 60) u78 78),Z986,Z986⟩,⟨(R Z1843 u40 40),(R Z5368 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2671,(R Z6516 u92 92),Z2671,Z2671⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34971 ok34971)
