import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s38394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16175079617) (lf 7969660047360073564168) (lf 57349)) (node (lf 100616656707719) (lf 918833290969448500) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575609) (lf 8264961092519480180776) (lf 12953575609) (lf 12953575609)) (node (lf 942181) (lf 1080987069562224716) (lf 942181) (lf 942181))) (node (node (lf 900812293645844612) (lf 3522875) (lf 7969876222341210996748) (lf 900812293645844612)) (node (lf 130303739125925) (lf 117653516222531) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 7527136367765052981292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 747682759690207244) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3162479) (lf 9076680872263355498518) (lf 14161207443)) (node (lf 134702591025317) (lf 7084360458003596869660) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1080976072432517166) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 747682760361295894) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606868) (lf 963857187447791646) (lf 9076843038133824847960) (lf 10478164998020038606868)) (node (lf 1564861) (lf 9297978755151535980574) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 7896125297933001785398) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 936856485035114564) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 729663413244969092) (lf 3490059) (lf 8560027915313891016712) (lf 729663413244969092)) (node (lf 2751782921) (lf 100066497560630) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 9298059825442386935848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1089999768121016482) (lf 1135039061855010902) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 5167620109) (lf 3457353) (lf 6125057700878335901710) (lf 5167620109)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 9371864818334892130348) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1071941932861472780) (lf 16040960235) (lf 16040960235))) (node (node (lf 98966046916740) (lf 3449251) (lf 7969930278730879074340) (lf 98966046916740)) (node (lf 65424633258023) (lf 1080973872201269276) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 7084369478396991160372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 1130538756467507222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014031999119) (lf 918826688060915747) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 900825484228100160) (lf 6510321693) (lf 6510321693)) (node (lf 1908921) (lf 1044949473161969744) (lf 1908921) (lf 1908921)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 9076680864566774104072) (lf 10000375941)) (node (lf 92919941079177) (lf 105564055699520) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503908999) (lf 1144046258022760488) (lf 15503908999) (lf 15503908999)) (node (lf 16443613413) (lf 1130485978969063432) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3490135) (lf 6789077440436839301140) (lf 1171471)) (node (lf 385065) (lf 9371657643955939688476) (lf 385065) (lf 385065)) (node (lf 121510062301325) (lf 7379508373079091216430) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873101) (lf 1130517865209397262) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145159) (lf 734173611149213724) (lf 9076861025044543668262) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 7527172400960118521908) (lf 14430134423) (lf 14430134423)) (node (lf 68727329300533) (lf 1130534359360454692) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368227) (lf 918828887084204067) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 7379472340983537303592) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 8265105220901695832128) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347516) (lf 1130538760896692312) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122439) (lf 3260711) (lf 7674485122781442850828) (lf 1122439)) (node (lf 3154485291) (lf 1008916274136809539) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 7527082324569524437036) (lf 14564270277) (lf 14564270277)) (node (lf 1908967) (lf 1130531058946473992) (lf 1908967) (lf 1908967))) (node (node (lf 122889) (lf 3195235) (lf 7969930269934786052116) (lf 122889)) (node (lf 8929043885775664726162) (lf 774704903452196892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 7379562416274619760686) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 882786895388696596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5973155849) (lf 131952335355932) (lf 9002983993249698086980) (lf 5973155849)) (node (lf 106115288719529) (lf 1080958479172468766) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384969) (lf 9371954894725486215220) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 1130537658029604902) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692565637) (lf 864786796906020910) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341855) (lf 1080959579355201576) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 131954817794120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833121) (lf 5460866824533992112136) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 9076464691784659927048) (lf 548883)) (node (lf 127005338427527) (lf 963869282075697204) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581241) (lf 7527136365566029725736) (lf 1581241) (lf 1581241)) (node (lf 942147) (lf 1008923970718318676) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 3408193) (lf 8707800028486463782924) (lf 1006739467)) (node (lf 130304812884109) (lf 16106815555) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328511995280900106) (lf 1080969475228434476) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789388457) (lf 882782497342185484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004465171) (lf 3342703) (lf 8707908120375079010326) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7527091322972686172188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 131953072963630) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 882790749182656534) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684861581) (lf 131951999082526) (lf 9076897092324469669996) (lf 12684861581)) (node (lf 2056381) (lf 1080969474288910366) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1008906378532257846) (lf 2056415) (lf 2056415)) (node (lf 2023641) (lf 1130522266879852612) (lf 2023641) (lf 2023641)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 7674593206973476683784) (lf 2483101701)) (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 112163609419908) (lf 9298077839840896450600) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047258181) (lf 9372081019704308629600) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3391821) (lf 7969732108252646506510) (lf 112710479093899)) (node (lf 105015105872015) (lf 138554572562556) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 1144008871808499756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1107970729880502284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563219) (lf 3391869) (lf 9076734923155465437220) (lf 2080563219)) (node (lf 93696104730989123407855638) (lf 7896125283639350624284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 8264961099116549947444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1130504672546062372) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075615) (lf 1008898681950724136) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 1144001175227105310) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9371846814931498893376) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1071971070926241872) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 9002947931467330224136) (lf 13221666949)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 7084333445201925619756) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1130494775062216712) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 7674584206371291693076) (lf 9961448981879698046982)) (node (lf 532521) (lf 6715371533333206204444) (lf 532521) (lf 532521)) (node (lf 130305886822541) (lf 8264952088618760306734) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1062934733740933134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 7969930289725995352120) (lf 963870385950048390)) (node (lf 31339772813353) (lf 6715371534432717832222) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 9371846808334429126708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798452) (lf 882796796832153638) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88253503491431971867082756) (lf 963864884029186092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 8264916056523206393896) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1080987068756918336) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 1130534363923857512) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 7969660049559096819724) (lf 11208417415)) (node (lf 11745452171) (lf 112155823800355) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1080962878158569516) (lf 15638077641) (lf 15638077641)) (node (lf 2023655) (lf 1130534357481406472) (lf 2023655) (lf 2023655))) (node (node (lf 5435924489) (lf 3342691) (lf 9002983966861419020308) (lf 5435924489)) (node (lf 64325255864341) (lf 9297933718055750565916) (lf 64325255864341) (lf 64325255864341)) (node (lf 1958031) (lf 8265006131814288850990) (lf 1958031) (lf 1958031)) (node (lf 9298240007367613317292) (lf 972862741596012564) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261056277933637640) (lf 1144000075715338268) (lf 9076861041537218084932) (lf 1261056277933637640)) (node (lf 12953526453) (lf 7379481342685233922078) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 7379562420672666271798) (lf 761939) (lf 761939)) (node (lf 13798732086116386390070) (lf 936849887965347896) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 8412490009117514285188) (lf 95668451049518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 7084360464600666636328) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323098192) (lf 9298167929425630068808) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089153) (lf 7969624018563054534664) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 7674521149379438624776) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 1080969474959999016) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 131956428505172) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3522881) (lf 6051198666989325418510) (lf 11476770955)) (node (lf 1062952877763674252) (lf 139646433132611) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 900814489111822380) (lf 1925323) (lf 1925323)) (node (lf 16175145129) (lf 1130517865075179532) (lf 16175145129) (lf 16175145129))) (node (node (lf 29139004465157) (lf 3228021) (lf 7969741127546529169444) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133055269986450) (lf 9298122879135705120814) (lf 133055269986450) (lf 133055269986450)) (node (lf 16175194349) (lf 1130522263792844822) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960965571011592206) (lf 1144001175226966046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 900806792530427934) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1080981570527608886) (lf 1728667) (lf 1728667)) (node (lf 16577667257) (lf 1130533261996294212) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 7231952413996934955016) (lf 4630618117)) (node (lf 31338833158153) (lf 131953609695286) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761481) (lf 1134999473396285480) (lf 1761481) (lf 1761481)) (node (lf 7315693605) (lf 138003205521435) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3277139) (lf 9076536752677232869390) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 1144052854756982908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 1080987067414741036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 738675560569667598) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5838921751) (lf 3506557) (lf 9076861023945032040484) (lf 5838921751)) (node (lf 100617327796375) (lf 131951865004060) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996333166656897046) (lf 7379562419573154644020) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16577880243) (lf 1130517866685792292) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 1144006675268616232) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094009373) (lf 9298167906335885885470) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1080976073640476736) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 1130538760359821392) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 9002983960264349253640) (lf 1543577607)) (node (lf 128105521160329) (lf 131954280783936) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 882790748243132424) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3375457) (lf 9002758786880050085908) (lf 96217938911367)) (node (lf 7717969971) (lf 756690504942682140) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 7084369475098456277038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 1130537656418992142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3825393685) (lf 864780749122306076) (lf 9076861034940148318264) (lf 3825393685)) (node (lf 3825655849) (lf 1080956280149180446) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348809) (lf 9298077846437966217268) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 972868789379727398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 131952938606636) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 6641611585233067819048) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1144046259633373248) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529086) (lf 1071986464089030764) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335881) (lf 3408183) (lf 7231862344203410636812) (lf 335881)) (node (lf 7315234859) (lf 1008918473160097859) (lf 7315234859) (lf 7315234859)) (node (lf 15638012041) (lf 7527091331768779194412) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 1130538755527983112) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 3309929) (lf 7674584207470803320854) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7527172397661583638574) (lf 6510223437) (lf 6510223437)) (node (lf 1648378493627318318) (lf 1062934734143586324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 221203) (lf 810734798842003486) (lf 9002983999846767853648) (lf 221203)) (node (lf 516157) (lf 7379508364282998194206) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1080969475899523126) (lf 778323) (lf 778323)) (node (lf 17114783959) (lf 1130531062167699512) (lf 17114783959) (lf 17114783959))) (node (node (lf 88858040197222780681601030) (lf 131953072824366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 8264952085320225423400) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 9372081006510169096264) (lf 15101305049) (lf 15101305049)) (node (lf 2072817) (lf 6789041405042750504968) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 6125057697579801018376) (lf 1335431)) (node (lf 31338833174565) (lf 864791188308672547) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 900812290088566824) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 139654083887188) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3293509) (lf 6124994650483552600078) (lf 1155085)) (node (lf 3154468903) (lf 1135024762163740739) (lf 3154468903) (lf 3154468903)) (node (lf 59928551710789) (lf 918828887621337132) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 3228023) (lf 7674674287159932289060) (lf 99516339626117)) (node (lf 65424767508531) (lf 1080969474154692636) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610133) (lf 9371954891426951331886) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177961) (lf 1130533258909286422) (lf 16175177961) (lf 16175177961))) (node (node (lf 12819095703) (lf 810740302842593320) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 918821191039942686) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1135039059707527222) (lf 1810525) (lf 1810525)) (node (lf 16443580633) (lf 1107993270875504708) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 7046897705) (lf 1144014369366499382) (lf 7046897705) (lf 7046897705)) (node (lf 14430052487) (lf 1080987067146305576) (lf 14430052487) (lf 14430052487)) (node (lf 15906709733) (lf 1130481580922486792) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3539285) (lf 7969822180245194080270) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 7526983236581629083676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1144046258291195948) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 1130504671069667342) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 118209782145171) (lf 3408255) (lf 9076734924254977064998) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1080981568782778396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667287) (lf 8265006135112823734324) (lf 16577667287) (lf 16577667287)) (node (lf 68727329415253) (lf 1130531060825522212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 810742495423397932) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 6420241649148895789096) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 1008911876090396736) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 1130533263338471512) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 9076842994153359736840) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 1144019869408149568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 9371729710346070769708) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 972852292208517128) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3490145) (lf 9002839851673342902292) (lf 783713206178758790)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 1827025) (lf 8264961095818015064110) (lf 1827025) (lf 1827025)) (node (lf 139104127590573) (lf 747682760227078164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5973155863) (lf 85767544659996) (lf 9002947964452679057476) (lf 5973155863)) (node (lf 11511056563710617616424) (lf 6715389548831227346974) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288981) (lf 8265105214304626065460) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 1062940781927301158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 810743593928343587) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 7527055300772736909352) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1080976074177347656) (lf 1826975) (lf 1826975)) (node (lf 17114783983) (lf 1130537662861443182) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 6789149493632830849036) (lf 110512261111941)) (node (lf 7315234829) (lf 1135019264605519939) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 1080963977670213676) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059530792) (lf 698140415009931276) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10134659219) (lf 3195245) (lf 7969822184643240591382) (lf 10134659219)) (node (lf 134702322573477) (lf 1080959578549895196) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 9371846805035894243374) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 1107970730417373204) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269907) (lf 900806791725080606) (lf 9076843033735778336848) (lf 1269907)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 1080973873946099766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577650871) (lf 1130534360702631992) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811120685952352403462) (lf 819754099167117364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 1843417) (lf 1135019264605585484) (lf 1843417) (lf 1843417)) (node (lf 16980517057) (lf 6051198663690790535176) (lf 16980517057) (lf 16980517057)))))) (node (node (node (node (node (lf 286725) (lf 1144052859925168320) (lf 8559955857719852957704) (lf 286725)) (node (lf 127005875314855) (lf 98966985932852) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581247) (lf 1080963977401778216) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 1135039061183922252) (lf 843843) (lf 843843))) (node (node (lf 109962438189190) (lf 3277117) (lf 9076680866765797359628) (lf 109962438189190)) (node (lf 130303739125901) (lf 123156241842260) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 864785692092792876) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1130494775330652172) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161436819) (lf 3211631) (lf 7969930271034297679894) (lf 14161436819)) (node (lf 134702591025301) (lf 7527082315773431414812) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 9298077843139431333934) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943791) (lf 1130494776001740822) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606860) (lf 1008895937332641822) (lf 9076861052532334362712) (lf 10478164998020038606860)) (node (lf 1548467) (lf 9371765731446508404766) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1080976072969388086) (lf 1810587) (lf 1810587)) (node (lf 2023669) (lf 1130517868833275972) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 3162383) (lf 8707601867903835865096) (lf 1089541)) (node (lf 7046766631) (lf 100061195821110) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 9371846801737359360040) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1144046261109768278) (lf 1876069) (lf 1876069))) (node (node (lf 5167751181) (lf 3244363) (lf 6789140487533087719438) (lf 5167751181)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 1008900880974118956) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 1130534357749841932) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3187075) (lf 8560226089090658467876) (lf 810733704834072708)) (node (lf 65424633258007) (lf 9298059818845317169180) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 7379517383576880857140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 747687708499165220) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140077751713934) (lf 92369916166184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 1008893184392724510) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 8265042170506912530496) (lf 6241820749) (lf 6241820749)) (node (lf 1777849) (lf 1130531063778312272) (lf 1777849) (lf 1777849)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 7969930263337716285448) (lf 11074117765)) (node (lf 128104447402149) (lf 105558753960000) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129670) (lf 9372080988917983051816) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906676933) (lf 738675560167014408) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3539287) (lf 7674521155976508391444) (lf 2080497675)) (node (lf 532527) (lf 6346436651858344083484) (lf 532527) (lf 532527)) (node (lf 130306155323533) (lf 7527082325669036064814) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1130522263255973902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 819742003734659206) (lf 756694358065217564) (lf 7674728341350577111096) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 6346436652957855711262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716439) (lf 8265042163909842763828) (lf 16577716439) (lf 16577716439)) (node (lf 68727329169461) (lf 1130537657895387172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 7527046293573482151976) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1080981571198697536) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 1062977065811017832) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 7969633027961332547596) (lf 10134610055)) (node (lf 11745468587) (lf 131954817695811) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 810742496564248620) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 1062934733338279944) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3228003) (lf 8560226080294565445652) (lf 5435940873)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 1958091) (lf 7527136368864564609070) (lf 1958091) (lf 1958091)) (node (lf 8855504637150434525356) (lf 882790749048438804) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261038683465875464) (lf 131951864864796) (lf 8707908145663846449220) (lf 1261038683465875464)) (node (lf 12953526455) (lf 9371720695450234617886) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 1135039059573309492) (lf 15101272265) (lf 15101272265)) (node (lf 69826975162455) (lf 1130538757541249062) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229436549) (lf 900815587817930787) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 9297942731852075089960) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1135017065582329928) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114833089) (lf 5534653800828964536328) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 6051207670890045292552) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 864783493069537320) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 131955757334612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033271307) (lf 3440961) (lf 8707836057283482812428) (lf 5033271307)) (node (lf 846771849111306380) (lf 138549404860500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679563) (lf 9298023798844391161900) (lf 1679563) (lf 1679563)) (node (lf 15638241481) (lf 882790748511567884) (lf 15638241481) (lf 15638241481))) (node (node (lf 3557007381) (lf 3482023) (lf 9076861016248450646038) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 819740899725983772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1135002771931168814) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1130511268676403222) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832345229) (lf 1134996726899245086) (lf 14832345229) (lf 14832345229)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 131953609834550) (lf 1826971) (lf 1826971)) (node (lf 2023609) (lf 1044942876092203076) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630585349) (lf 3358995) (lf 7969741112153366380552) (lf 4630585349)) (node (lf 3825541157) (lf 1008906378532118582) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 963862685006069800) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 1144052859924365436) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3457357) (lf 8560027918612425900046) (lf 112711552835723)) (node (lf 131404458746023) (lf 138554572243011) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 8265105209906579554348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 698139315632504846) (lf 1941613) (lf 1941613))) (node (node (lf 3691175955) (lf 3416479) (lf 8560262117887677497380) (lf 3691175955)) (node (lf 101717107957927) (lf 1080976071224557596) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1080963978207084596) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 882795697320525860) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075613) (lf 131952669949987) (lf 15101075613) (lf 15101075613)) (node (lf 4094074925) (lf 1080981568916996126) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 918839882737614912) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 1130534362313244752) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 9076734907762302648328) (lf 13221798021)) (node (lf 101716168319113) (lf 1008911876090257472) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 7379481350381815316524) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 828747552714588168) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3490139) (lf 8560027921910960783380) (lf 96217938911371)) (node (lf 1369129474180087848) (lf 7084306414808068325404) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8707854109071898132676) (lf 1080962878292787246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1130533258372415502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386419851398) (lf 810733699330375708) (lf 8560226100085774745656) (lf 963870386419851398)) (node (lf 3825655861) (lf 7379454321087469649950) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 918833285667848244) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 1130511269750145062) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 1080958479843557416) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 9298167925027583557696) (lf 1843423) (lf 1843423)) (node (lf 69826975227999) (lf 1130537662458789992) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1237127) (lf 3391797) (lf 9076464693983683182604) (lf 1237127)) (node (lf 15772016811) (lf 112155823800387) (lf 15772016811) (lf 15772016811)) (node (lf 14027399305) (lf 9297969755648862617644) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 1098963530357309448) (lf 16577781927) (lf 16577781927))) (node (node (lf 663565) (lf 3178857) (lf 8707908119275567382548) (lf 663565)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159822) (lf 1080969475362652206) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 1130522263658627092) (lf 1957999) (lf 1957999))) (node (node (lf 1261056277933621256) (lf 756694358199435294) (lf 8560262142076933308496) (lf 1261056277933621256)) (node (lf 12416622761) (lf 1080959578684112926) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 7527136373262611120182) (lf 761931) (lf 761931)) (node (lf 13798700558169410289718) (lf 1130517868027969592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 7379508369780556333096) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 9371954905720602493000) (lf 15101321433) (lf 15101321433)) (node (lf 17114734817) (lf 8707493781512778776584) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7969669054559328321544) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1135030259721961556) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3547567) (lf 7674512145478718750734) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1080973873275011116) (lf 1663115) (lf 1663115)) (node (lf 132506789159081) (lf 972854491231772684) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3277173) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 9371909855430677545006) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194345) (lf 1044920335768289302) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 774711497837576227) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 8265042151815214858270) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1080987068085829686) (lf 2056395) (lf 2056395)) (node (lf 2007273) (lf 1071964473856475204) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 7674674271766769500168) (lf 2483200005)) (node (lf 57728185999397) (lf 1135007172595253302) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892553) (lf 1144006672785244200) (lf 1892553) (lf 1892553)) (node (lf 7852564549) (lf 698134917183275016) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3375445) (lf 7674593210272011567118) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 1144052852273938499) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 1130493675953225742) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 47832447049751) (lf 3539325) (lf 8560118003799113007142) (lf 47832447049751)) (node (lf 135801968418967) (lf 1134992876326518812) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 7527136372163099492404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1130522264732368932) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033958558) (lf 783720896249823267) (lf 15033958558) (lf 15033958558)) (node (lf 8389107757) (lf 1135039058096914462) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 9298077853035035983936) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 1044953871208480856) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 9076770936559321677832) (lf 2617319431)) (node (lf 828755251310133384) (lf 1135012667535654947) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 1130511267736879112) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 3408225) (lf 7231952420594004721684) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 1080956280014962716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 7379517380278345973806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130538755930636302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5972877333) (lf 864776894858919964) (lf 7969930296323065118788) (lf 5972877333)) (node (lf 4362543157) (lf 9371702681051725103134) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 9371864822732938641460) (lf 6510288983) (lf 6510288983)) (node (lf 16980549861) (lf 1130522264866586662) (lf 16980549861) (lf 16980549861))) (node (node (lf 95119098552453) (lf 1135001675037114412) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 6715398561528040243240) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 9372081002112122585152) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 1130534364192292972) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598025) (lf 3424567) (lf 7674584201973245181964) (lf 598025)) (node (lf 59926403964965) (lf 131955086164003) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 819749695819005996) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621353597059760168) (lf 698136016963354636) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1543675923) (lf 3342697) (lf 8560027923010472411158) (lf 1543675923)) (node (lf 101716973740197) (lf 7379481341585722294300) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 900815588623450158) (lf 6510223433) (lf 6510223433)) (node (lf 16175194347) (lf 1130533258775068692) (lf 16175194347) (lf 16175194347))) (node (node (lf 221195) (lf 819744752982736926) (lf 9076770976141740277840) (lf 221195)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 778315) (lf 9298023804341949300790) (lf 778315) (lf 778315)) (node (lf 17114783927) (lf 1062950677531951160) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120685952419553314) (lf 1135002774548742190) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 1080962877890134056) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 963882476215369804) (lf 15101305041) (lf 15101305041)) (node (lf 2072801) (lf 7674485120582419595272) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 6789140484234552836104) (lf 1204363)) (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 7896107275837910876200) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 1144052852273938516) (lf 1990891) (lf 1990891))) (node (node (lf 1946263563) (lf 3342661) (lf 7231799294908138962958) (lf 1946263563)) (node (lf 3154436111) (lf 1144031961552699459) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 7896125292435443646508) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939))) (node (node (lf 810733704834072708) (lf 3252619) (lf 8560118002699601379364) (lf 810733704834072708)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 1135039059170656302) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057856721) (lf 1071941933532561430) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966579351) (lf 819747502097350696) (lf 14966579351) (lf 14966579351)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1144046258962284598) (lf 6510321749) (lf 6510321749)) (node (lf 16443580601) (lf 1130538759554515012) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 7969876220142187741192) (lf 10000343173)) (node (lf 7046766601) (lf 900825489529700416) (lf 7046766601) (lf 7046766601)) (node (lf 1892567) (lf 9298167911833444024360) (lf 1892567) (lf 1892567)) (node (lf 16443580645) (lf 698139315229851656) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3359063) (lf 7969930266636251168782) (lf 918828892453707914)) (node (lf 4362461229) (lf 711654508668895260) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871693) (lf 9372080991117006307372) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590572) (lf 882790748645785614) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 100615985488007) (lf 3441023) (lf 8560262118987189125158) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 1080987066340999196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384919) (lf 1080969475765305396) (lf 14564384919) (lf 14564384919)) (node (lf 68727329415221) (lf 1062939682415673380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 6641602578033813061672) (lf 12953559213) (lf 12953559213)) (node (lf 1135030266232406172) (lf 131954280923200) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 68727329366109) (lf 1071975468972752984) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9003074032256896827400) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1144019866924638272) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101460473106039078920) (lf 6715425585324827770924) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7986798631) (lf 972862740790706184) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739465) (lf 3514795) (lf 7674728321559367811092) (lf 1006739465)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 1958097) (lf 1080963977804431406) (lf 1958097) (lf 1958097)) (node (lf 130307497500845) (lf 1130494775867523092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825377289) (lf 963859940924637212) (lf 9076734940747651481668) (lf 3825377289)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385289) (lf 1080981570393391156) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980596) (lf 1130533259983028262) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125905424130181) (lf 810743601377476654) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341879) (lf 783718699776720936) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 9298077857433082495048) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1130538762373087342) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92368171745412) (lf 3391803) (lf 7674674273965792755724) (lf 92368171745412)) (node (lf 59926403915789) (lf 1144026466477916236) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 9297978762848117375020) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353596925313064) (lf 1130485979237498892) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12013707411) (lf 3244397) (lf 9076626829067826954262) (lf 12013707411)) (node (lf 134702322573461) (lf 9297942725255005323292) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 918829987132964910) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 1130538756333289492) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 918823944785068062) (lf 9076861048134287851600) (lf 1269899)) (node (lf 516123) (lf 7379517371482252951582) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 9298059833138968330294) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1130537659237564472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059377319) (lf 864790095440904244) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592313) (lf 7379517376979811090472) (lf 4362592313) (lf 4362592313)) (node (lf 1843409) (lf 1080981572004003916) (lf 1843409) (lf 1843409)) (node (lf 1974497) (lf 6124985639985762959368) (lf 1974497) (lf 1974497)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 8707529810309797806088) (lf 548869)) (node (lf 100617059360903) (lf 98961684193332) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 9297978760649094119464) (lf 12953559225) (lf 12953559225)) (node (lf 942187) (lf 1144046260438679628) (lf 942187) (lf 942187))) (node (node (lf 109962438189188) (lf 3350935) (lf 7969930265536739541004) (lf 109962438189188)) (node (lf 130304812884133) (lf 123151745450051) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 7896071249239915102252) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 828747552983023628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 8707800033984021921814) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1080962877084827676) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 9371864819434403758126) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1130504671606538262) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312397) (lf 1008893184392585246) (lf 9076861061328427384936) (lf 10537312397)) (node (lf 1548459) (lf 7527136360068471586846) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 9298077847537477845046) (lf 1827027) (lf 1827027)) (node (lf 16577896633) (lf 972885277557686299) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 872488965) (lf 3244303) (lf 9076536749378697986056) (lf 872488965)) (node (lf 31338833174537) (lf 963870386754863158) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 918826688598081576) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1135039062526099552) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3260747) (lf 7231862345302922264590) (lf 42334217805837)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 131952938745900) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1098963530625744908) (lf 15906726059) (lf 15906726059))) (node (node (lf 98966516703364) (lf 3219847) (lf 8781587017975575740452) (lf 98966516703364)) (node (lf 65424633159703) (lf 9371846795140289593372) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 7527091336166825705524) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913395) (lf 1130494776941264932) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953313437) (lf 92364614426664) (lf 12953313437) (lf 12953313437)) (node (lf 4362575917) (lf 131951999221790) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1080973874617188416) (lf 8389369941) (lf 8389369941)) (node (lf 15638143161) (lf 1062963871671484496) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 8560226073697495678984) (lf 13221601413)) (node (lf 101716168335497) (lf 963875884313002048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 6641611587432091074604) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1130493675550572552) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497671) (lf 3359067) (lf 7969669061156398088212) (lf 2080497671)) (node (lf 368681) (lf 6420223628153316507676) (lf 368681) (lf 368681)) (node (lf 130306960629957) (lf 810743596075876398) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1044920335231418382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963857191810515078) (lf 774708756574732316) (lf 7969876246530466807864) (lf 963857191810515078)) (node (lf 1515577) (lf 6420223629252828135454) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 1080973873811882036) (lf 14967038103) (lf 14967038103)) (node (lf 64328208916533) (lf 1130538757407031332) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1466531) (lf 94568939421740) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 774711500521963560) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 9298122889031309770816) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050138345532) (lf 1130533264412213352) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 5534689831825006821388) (lf 11208351879)) (node (lf 11611234443) (lf 1135017068199903304) (lf 11611234443) (lf 11611234443)) (node (lf 13490495625) (lf 7896017206044386557996) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 1130533257969762312) (lf 1958119) (lf 1958119))) (node (node (lf 663567) (lf 3260771) (lf 8707800032884510294036) (lf 663567)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663119) (lf 864786791604420654) (lf 1663119) (lf 1663119)) (node (lf 9298240007368015970476) (lf 936833944576983060) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261056275651919880) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 1261056275651919880)) (node (lf 12416639145) (lf 6641611579735509680158) (lf 12416639145) (lf 12416639145)) (node (lf 123159866687688) (lf 1144046258828066868) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 882806692436803640) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6641602578041397330052) (lf 900815593925050414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 9371729708147047514152) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 1144024264971288648) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089201) (lf 6789032397843495747592) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 6789077433839769534472) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1008905279020490804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 7896071247040891846696) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1135024762163740756) (lf 1892581) (lf 1892581))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 9076842996352382992396) (lf 80396297311661228071944203)) (node (lf 1062952877763674276) (lf 138546787287107) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 9371810775139363586092) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 1130511268005314572) (lf 15638241449) (lf 15638241449))) (node (node (lf 5704491029) (lf 3178869) (lf 6789149506826970382372) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 1080963976596471836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1144009971320127534) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 936833944711200790) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 1134993975838007326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 9371810767442782191646) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1135007169977679926) (lf 1728715) (lf 1728715)) (node (lf 16577798361) (lf 1130531062973005892) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1409392645) (lf 3391763) (lf 8560036922513145774088) (lf 1409392645)) (node (lf 2751766537) (lf 131953609588771) (lf 2751766537) (lf 2751766537)) (node (lf 125357748953220) (lf 1008898681950863400) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852630117) (lf 137999849668635) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3490125) (lf 8781388847497343172622) (lf 95118293049477)) (node (lf 131403384938639) (lf 139654084190334) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1080981569856520236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1130484879860072462) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691241495) (lf 3441021) (lf 8707836070477622345764) (lf 3691241495)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 9297978767246163886132) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1130511269615927332) (lf 16443662515) (lf 16443662515))) (node (node (lf 12886196380) (lf 131952670957608) (lf 12886196380) (lf 12886196380)) (node (lf 4094074909) (lf 9298122870339612098590) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 7896125303430559924288) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1130537660848177232) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 8560262102494514708488) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 131954280759331) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 7527055302971760164908) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 1130504670667014152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 3539291) (lf 9002749779680795328532) (lf 10671480971)) (node (lf 1466419) (lf 7379454319987958022172) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9297969756748374245422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1071941932995690510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 819744752848519196) (lf 9002947957855609290808) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 7527028273677414498334) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 7896125296833490157620) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 936839992360697894) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274414891845003001860) (lf 131952938418211) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9297933724652820332584) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9371954901322555981888) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227967) (lf 1108013062084804712) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1368199) (lf 3424565) (lf 7969669056758351577100) (lf 1368199)) (node (lf 8633859947400709554314) (lf 963882476215304259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 9371756731943835041836) (lf 15638143177) (lf 15638143177)) (node (lf 1892519) (lf 1130537656016338952) (lf 1892519) (lf 1892519))) (node (node (lf 663561) (lf 3211625) (lf 9076861015148939018260) (lf 663561)) (node (lf 93089501971846011145191444) (lf 6641611578635998052380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9298023799943902789678) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 1044920335634071572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 237595) (lf 783715955963707422) (lf 8707836094666878156880) (lf 237595)) (node (lf 12953526441) (lf 9297942726354516951070) (lf 12953526441) (lf 12953526441)) (node (lf 1007709) (lf 864791189650931766) (lf 1007709) (lf 1007709)) (node (lf 16577880279) (lf 972878684984377400) (lf 16577880279) (lf 16577880279))) (node (node (lf 8412526040113556504708) (lf 131953072652323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7527082322370501181480) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 1135039060915486792) (lf 15101321425) (lf 15101321425)) (node (lf 17114734785) (lf 5460875831733246869512) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 8559964864919107715080) (lf 1138823)) (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 9371810772940340330536) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 1144037459110920276) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3178821) (lf 9076464695083194810382) (lf 11476787339)) (node (lf 1062952877763625100) (lf 131955757334595) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 9298059827641410191404) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 972862741059141644) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980840616371454885892) (lf 3309941) (lf 8707610890496253411364) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1080987067548958766) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 1130531059885998102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 774711505823563816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 1080973872335487006) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 9298167919530025418806) (lf 1663131) (lf 1663131)) (node (lf 2007257) (lf 1130534361507938372) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 7969822176946659196936) (lf 4630683653)) (node (lf 57727112224777) (lf 1135007169977540662) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646727) (lf 1080981569588084776) (lf 1646727) (lf 1646727)) (node (lf 7852564517) (lf 1130480481410842632) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3391829) (lf 7969741115451901263886) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 6641539521041959993372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323595) (lf 9371954890327439704108) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429613) (lf 747682759824424974) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 3359103) (lf 7969930279830390702118) (lf 100615985488019)) (node (lf 105015642742935) (lf 1144000075715477532) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384979) (lf 864790090139303988) (lf 14564384979) (lf 14564384979)) (node (lf 9224480056519836713138) (lf 1044925280483049499) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 783720904101576748) (lf 15033958556) (lf 15033958556)) (node (lf 8389107741) (lf 1144046257351671838) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 1130531064315183192) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 8707908112678497615880) (lf 1543626759)) (node (lf 1044936279962468516) (lf 1135012670153392192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 1080959579623637036) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 936833943771676680) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3440993) (lf 7674674278363839266836) (lf 11745222791)) (node (lf 12282405043) (lf 9297915703657241051164) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 819750795330633774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 1130485979774369812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825393673) (lf 900805692213452828) (lf 8560226106682844512324) (lf 3825393673)) (node (lf 3825639465) (lf 6420241643651337650206) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1008905279020630068) (lf 5973401673) (lf 5973401673)) (node (lf 16980549813) (lf 1044926383417786406) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692598437) (lf 1135001672419401772) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 7084333443002902364200) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 918844280784126024) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 1099008061853302892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4899282953) (lf 3506487) (lf 7969732107153134878732) (lf 4899282953)) (node (lf 3020201997) (lf 131955086164035) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 7896026213243641315372) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 698139315498287116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 3506539) (lf 7674593214670058078230) (lf 3422724115)) (node (lf 101716973740181) (lf 7527055294175667142684) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 1080973873409228846) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 1071941933398343700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 819741998096760862) (lf 8707908152260916215888) (lf 1286299)) (node (lf 499739) (lf 1080962877219045406) (lf 499739) (lf 499739)) (node (lf 778267) (lf 9371810780636921724982) (lf 778267) (lf 778267)) (node (lf 16577781975) (lf 1130533261190987832) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811084653856798556166) (lf 1144009973803499566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 9297969753449839362088) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 1008918473160163404) (lf 1843421) (lf 1843421)) (node (lf 2072769) (lf 7969633025762309292040) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 7674584199774221926408) (lf 1335435)) (node (lf 57727112241189) (lf 864791188510081078) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1080987070233313366) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3375433) (lf 7674521152677973508110) (lf 42333143932939)) (node (lf 7449468967) (lf 131956429054048) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 1080976072298299436) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 1062934733606715404) (lf 7449960523) (lf 7449960523))) (node (node (lf 85771907383428) (lf 3277175) (lf 7674728330355460833316) (lf 85771907383428)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1144046258425413678) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 1130534358420930582) (lf 16175177937) (lf 16175177937))) (node (node (lf 12819095695) (lf 864783498371137576) (lf 12819095695) (lf 12819095695)) (node (lf 2056347) (lf 1080976071358775326) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 9372080996614564446262) (lf 6510321741) (lf 6510321741)) (node (lf 16443449529) (lf 972891879123910736) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 57728185999369) (lf 900825483422752832) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761415) (lf 9371954888128416448552) (lf 1761415) (lf 1761415)) (node (lf 15638241477) (lf 1130484879457419272) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 9002983963562884136974) (lf 7527046286980775231620)) (node (lf 385069) (lf 1080950782456741916) (lf 385069) (lf 385069)) (node (lf 130306155323589) (lf 6715425586424339398702) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 1130511268139532302) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532423) (lf 3506559) (lf 8781623047872106397734) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 1135039057962696732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9298023803242437673012) (lf 135804250415255) (lf 135804250415255)) (node (lf 64329148440629) (lf 1130533259848810532) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 6715389554328785485864) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1135012667535818816) (lf 6510338135) (lf 6510338135)) (node (lf 68727329366077) (lf 1130534362850115672) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 9076861008551869251592) (lf 10134560903)) (node (lf 1044936279962452104) (lf 918844286085726280) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485861384) (lf 7084360466799689891884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1130522262853320712) (lf 16040927463) (lf 16040927463))) (node (node (lf 122893) (lf 3539297) (lf 7969876226739257507860) (lf 122893)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 1712271) (lf 9297978763947629002798) (lf 1712271) (lf 1712271)) (node (lf 139104127393965) (lf 828747553519894548) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972860937) (lf 963856087936163868) (lf 8560262135479863541828) (lf 5972860937)) (node (lf 101717107974313) (lf 7379472335485979164702) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288969) (lf 1080987067951611956) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1071947981182058534) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499013) (lf 819750793317302307) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7895990182247599030312) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9371864833728054919240) (lf 1843297) (lf 1843297)) (node (lf 2089213) (lf 1130538762775740532) (lf 2089213) (lf 2089213)))) (node (node (node (lf 109960357789828) (lf 3440955) (lf 7969822179145682452492) (lf 109960357789828)) (node (lf 90673421238057828838834188) (lf 1144026463994478659) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 9371765739143089799212) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145191) (lf 738675560435449868) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 3309933) (lf 7674728322658879438870) (lf 14161191059)) (node (lf 103916265447573) (lf 9371729701549977747484) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948553) (lf 7896125293534955274286) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 738675561106538518) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 89620801552414) (lf 8707908156658962727000) (lf 1286173)) (node (lf 1007679) (lf 7527091324072197799966) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 9371846809433940754486) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1130538758749208632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96218610196615) (lf 864790088998453300) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575929) (lf 7527091329569755938856) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 1974465) (lf 6789068426640514777096) (lf 1974465) (lf 1974465)))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 9002677715489687502856) (lf 548871)) (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 7379562412976084877352) (lf 1581245) (lf 1581245)) (node (lf 876611) (lf 9372081008709192351820) (lf 876611) (lf 876611))) (node (node (lf 1138699) (lf 3375425) (lf 8560226075896518934540) (lf 1138699)) (node (lf 130303739076749) (lf 16107462740) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 8265006130714777223212) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 1130504670935449612) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 3285391) (lf 9002983967960930648086) (lf 1220629)) (node (lf 134702322458773) (lf 9297969746852769595420) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1008901980485746734) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 882787994900324374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345237) (lf 131951998820382) (lf 9076870070726705397868) (lf 14832345237)) (node (lf 1548443) (lf 864777995511398430) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 9371864823832450269238) (lf 1827019) (lf 1827019)) (node (lf 2023657) (lf 972885282054144068) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1409359877) (lf 3408145) (lf 6789149491433807593480) (lf 1409359877)) (node (lf 57728185999399) (lf 963870381587324982) (lf 57728185999399) (lf 57728185999399)) (node (lf 125358017413317) (lf 1080976072029863976) (lf 125358017413317) (lf 125358017413317)) (node (lf 7852597349) (lf 1144046261780856928) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3293515) (lf 7674584203072756809742) (lf 95118293049483)) (node (lf 131403384971431) (lf 1144037459110920259) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 1135001672419541036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1130537656284774412) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3375485) (lf 9002947946860493013028) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 918820091528314908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 819754093865517108) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896979) (lf 828752501791981604) (lf 7986896979) (lf 7986896979))) (node (node (lf 15100797085) (lf 963862685005930536) (lf 15100797085) (lf 15100797085)) (node (lf 4362575901) (lf 1134993975838146590) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 9298059838636526469184) (lf 6241820701) (lf 6241820701)) (node (lf 1108019664322756792) (lf 1130533262801600592) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 8707800026287440527368) (lf 11074183301)) (node (lf 128105521160359) (lf 963875879145463872) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 6715398563727063498796) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 747682759421771784) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154370575) (lf 3391835) (lf 9002686729286012026900) (lf 3154370575)) (node (lf 532525) (lf 6641584557038233780252) (lf 532525) (lf 532525)) (node (lf 121509793800333) (lf 7896017207143898185774) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1130531059349127182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851410) (lf 774704902311346204) (lf 9076680890955053170744) (lf 963870386419851410)) (node (lf 35737953558581) (lf 6641584558137745408030) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650839) (lf 9298059832039456702516) (lf 16577650839) (lf 16577650839)) (node (lf 13724936101522781798484) (lf 1130504672680280102) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351717) (lf 94563637682220) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 7895981175048344272936) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9371909865326282195008) (lf 8523603999) (lf 8523603999)) (node (lf 16980549869) (lf 1071984265065775208) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1171591) (lf 3244337) (lf 7674512144379207122956) (lf 1171591)) (node (lf 15772000427) (lf 1144024264971190339) (lf 15772000427) (lf 15772000427)) (node (lf 14564335817) (lf 8264952087519248678956) (lf 14564335817) (lf 14564335817)) (node (lf 16040911015) (lf 1071941932593037320) (lf 16040911015) (lf 16040911015))) (node (node (lf 106505) (lf 3309923) (lf 9076734914359372414996) (lf 106505)) (node (lf 64325255864357) (lf 1080958479038251036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826959) (lf 7896071250339426730030) (lf 1826959) (lf 1826959)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261056277933637652) (lf 1144003926019784732) (lf 9076843027138708570180) (lf 1261056277933637652)) (node (lf 106115288703145) (lf 7084333437505344225310) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 9372080995515052818484) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1130511270958104632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113757855906) (lf 918829992434565166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 6715425583125804515368) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 1080987069293789256) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089185) (lf 7674476113383164837896) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7231799291609604079624) (lf 1138821)) (node (lf 8486285992611741450374) (lf 131953475477556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 8265006128515753967656) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1144031961552699476) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3506497) (lf 9076861010750892507148) (lf 9597722763)) (node (lf 1062944631225090188) (lf 139648916504660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 7527172396562072010796) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 936833944040112140) (lf 16175145161) (lf 16175145161))) (node (node (lf 5704687637) (lf 3195253) (lf 7674593222366639472676) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 9297978754052024352796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 1080981569990737966) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1130517865746268182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 7527172388865490616350) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1144014369366638646) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 1062957274601717828) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 8707610875103090622472) (lf 2483134469)) (node (lf 7046766629) (lf 131953610481718) (lf 7046766629) (lf 7046766629)) (node (lf 125358017388676) (lf 131952670310440) (lf 125358017388676) (lf 125358017388676)) (node (lf 7315693637) (lf 138002668584987) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3539277) (lf 9002749776382260445198) (lf 112710479093893)) (node (lf 855780147877691534) (lf 139654083887171) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 9298122878036193493036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 1130485979371716622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838725143) (lf 3473789) (lf 8707908128071660404772) (lf 5838725143)) (node (lf 135802102669479) (lf 9371864809538799108124) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822162) (lf 9371765743541136310324) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577880275) (lf 936838892849070116) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033680028) (lf 1134999476013858856) (lf 15033680028) (lf 15033680028)) (node (lf 8389107765) (lf 1080987066475216926) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 8265060184905422045248) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 1107999867945271376) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1105927) (lf 3522847) (lf 8707836055084459556872) (lf 1105927)) (node (lf 128104447385737) (lf 131954281570368) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 783720898799976492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 882780298318929928) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3318163) (lf 6789149498030877360148) (lf 11745222795)) (node (lf 3691421747) (lf 7527028272577902870556) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9371756733043346669614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 1130534357884059662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675913) (lf 819740898585133084) (lf 9076734934150581715000) (lf 1543675913)) (node (lf 4362543159) (lf 756691604454309918) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 1080976072835170356) (lf 5973401685) (lf 5973401685)) (node (lf 16443662517) (lf 1130517866820010022) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044026257412) (lf 131952939393068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 9371720700947792756776) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1135039060378615872) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902529118) (lf 1130538761970434152) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1122313) (lf 3359031) (lf 6125057699778824273932) (lf 1122313)) (node (lf 1417261) (lf 1008918477656555596) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 7084369473998944649260) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 1107970729612066824) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080049508360) (lf 3260777) (lf 6125057705276382412822) (lf 1225023080049508360)) (node (lf 93091568025198314593337380) (lf 6715398554930970476572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9371810776238875213870) (lf 5436448841) (lf 5436448841)) (node (lf 69826438291503) (lf 1130531059751780372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253979) (lf 810737553727979550) (lf 8781623070961850581072) (lf 253979)) (node (lf 864792845495992488) (lf 6715425577628246376478) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 8265006136212335362102) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 1130522266074546232) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 131953073610798) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 810740297540993064) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1144046260170244168) (lf 1843423) (lf 1843423)) (node (lf 17114603713) (lf 5534662808028219293704) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 9076473698983914684424) (lf 1204359)) (node (lf 2751782949) (lf 1144013269854871604) (lf 2751782949) (lf 2751782949)) (node (lf 42336097181701) (lf 7527172394363048755240) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 138554572243028) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 6051207674188580175886) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9371846803936382615596) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1130522263121756172) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516339626131) (lf 3162487) (lf 9076545771971115532324) (lf 99516339626131)) (node (lf 31339772796951) (lf 864776895999770652) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 9298167915131978907694) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 1062934734277804054) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671546511) (lf 783718705078321192) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 9298059819944828796958) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 9371954895824997842998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2007225) (lf 1130537660042870852) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 8560117987306438590472) (lf 4630814725)) (node (lf 3825541129) (lf 1144014371850010678) (lf 3825541129) (lf 3825541129)) (node (lf 15503909065) (lf 9298122875837170237480) (lf 15503909065) (lf 15503909065)) (node (lf 6778560549) (lf 698136016694919176) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3424597) (lf 7674674275065304383502) (lf 918820095354028164)) (node (lf 1071961176664227982) (lf 7379409283991684235292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 1135039059036438572) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1130494775464869902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 3383707) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967054551) (lf 7896071253637961613364) (lf 14967054551) (lf 14967054551)) (node (lf 2007157) (lf 1044925283906158628) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 810742501865848876) (lf 303139) (lf 303139)) (node (lf 95509714830349899516968988) (lf 9372080983420424912926) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14832738461) (lf 963875879145603136) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 1062968269717995608) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 9003056017858387312648) (lf 2617368583)) (node (lf 1044928033423917192) (lf 1135012667535679552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1130517864806744072) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 3473761) (lf 7969822183543728963604) (lf 11745353871)) (node (lf 12148170899) (lf 9371702679952213475356) (lf 12148170899) (lf 12148170899)) (node (lf 1712331) (lf 7896026214343152943150) (lf 1712331) (lf 1712331)) (node (lf 139104127590605) (lf 1130493676355878932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972877321) (lf 89620667334684) (lf 8707800059272789360708) (lf 5972877321)) (node (lf 4362543145) (lf 6641602572536254922782) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 131953475616820) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547829) (lf 1130531060959739942) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517145063557) (lf 1144008871808360492) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 8265060189303468556360) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 1130537662727225452) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261111943) (lf 3277113) (lf 8560027917512914272268) (lf 110512261111943)) (node (lf 7315234853) (lf 1135019267223158860) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 1130484879725854732) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 7674674279463350894614) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 783712102706954268) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 9298059828740921819182) (lf 15101206733) (lf 15101206733)) (node (lf 16175194343) (lf 1130537656821645332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 864780749256523806) (lf 9003056057440805912656) (lf 1302683)) (node (lf 1007677) (lf 9371756724247253647390) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 8265042165009354391606) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1071957876786708536) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 1144009971319988270) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9371810785588483047582) (lf 9371756729744811786280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101272273) (lf 131955086229580) (lf 15101272273) (lf 15101272273)) (node (lf 16980517089) (lf 5534689829625983565832) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335443) (lf 3358987) (lf 7969732104954111623176) (lf 1335443)) (node (lf 3825541159) (lf 918834390481076278) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 1080973873006575656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819))) (node (node (lf 3020136461) (lf 3408201) (lf 7969669057857863204878) (lf 3020136461)) (node (lf 7449468943) (lf 131956428505155) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 9298077842039919706156) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 1130533258238197772) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 98966516703378) (lf 3342711) (lf 8560172045895129923620) (lf 98966516703378)) (node (lf 65424767508503) (lf 8265042150715703230492) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 9372080992216517935150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145169) (lf 1130537656955863062) (lf 16175145169) (lf 16175145169))) (node (node (lf 14966841503) (lf 900812295390167080) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 7527172407557188288576) (lf 8389402717) (lf 8389402717)) (node (lf 1908953) (lf 1130522267685158992) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 8707745983091911983112) (lf 13221568645)) (node (lf 101716168335525) (lf 918839888039215168) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892487) (lf 1135039058768003112) (lf 1892487) (lf 1892487)) (node (lf 15638241445) (lf 698140414741495816) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3424599) (lf 9076861011850404134926) (lf 918828892453707908)) (node (lf 4362461225) (lf 9297870667660967264284) (lf 4362461225) (lf 4362461225)) (node (lf 114912724033677) (lf 7084360467899201519662) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 936833944174329870) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782210711) (lf 3539327) (lf 8707908129171172032550) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1144046257217454108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 9371810779537410097204) (lf 16577650899) (lf 16577650899)) (node (lf 68727329300565) (lf 1071946881670430756) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351843) (lf 900814494413422636) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 7084324435803647606824) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1144019866924777536) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 1130537661385048152) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 6051171644292049518604) (lf 11208302727)) (node (lf 1400875) (lf 109956800512067) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 7379508371979579588652) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 1044920334828765192) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940877) (lf 3162467) (lf 9076680871163843870740) (lf 5435940877)) (node (lf 16308920467) (lf 7527046286976412385308) (lf 16308920467) (lf 16308920467)) (node (lf 16040845521) (lf 9371765740242601426990) (lf 16040845521) (lf 16040845521)) (node (lf 9298240007368016167116) (lf 1130504671472320532) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5973155861) (lf 1008892084880957468) (lf 8707836088069808390212) (lf 5973155861)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 9298167918430513791028) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 1130534359494672422) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 8264925063722461151272) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1008916274136907848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833137) (lf 5239505895649074839560) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 900812293645844612) (lf 3506491) (lf 7674728317161321299980) (lf 900812293645844612)) (node (lf 95119232770189) (lf 117658683621460) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 7379562415175108132908) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 1130493675819008012) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 3342701) (lf 7969876227838769135638) (lf 12013723795)) (node (lf 101716973625493) (lf 6715425576528734748700) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079633) (lf 8265060175009817395246) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 1130493676490096662) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164980977407000588) (lf 86867056287774) (lf 9003056061838852423768) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 1080963976730689566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 918834385179476022) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 936856480001851419) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005338443943) (lf 918833285130780707) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 819747496795750440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 9371909871923351961676) (lf 876645) (lf 876645)) (node (lf 1843393) (lf 7674512142180183867400) (lf 1843393) (lf 1843393)))))))
set_option maxRecDepth 524288 in
private def p38394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2607090a6a59f06e411092cea60f085404152dba2464b6c80e8471260e11c488c930b253a4484984807ca61743c488c8471261601f2988c1c123c54c3e01d807ca61b1de419f530b8076054486453098076057c864530582a64c12983c25101054c168649303807601ea980c03900f54bfe01c807ca5fb0c6c0fb52ef808a4bba97dc36703590bf617e82f5073d4be624584eaa4e306e493852f78d361af2421c69b10854bd61818084a5e7061405b52f1830a06b294ec66108da4a72977c4c9085512e626384b90b2d4bb629f8596a5d7065c0a352318ba2165a32fc65f08da48c295ed2bd22314ba60c28041016d4b6e96d9122a5cf118c34b4899924a2384305421183820842407c80f1131245e4918916a5b71e7c890816125b54b960ab9120a5c7449427490a6a5c306e402992718cb649c296fc32f04214b76205802b083d4b6e3d09118a5b318f421652d7907a212296ac26b073d4b4e01592b2a5a314ec95e52378cc648da967c29b03e94b360ab90f0a5970614964c041017d4b1e0fa92a7a54e218a962c00d2587005c08e52c182ba432295fc18503694af60aa90f0a5770c0c09052b98c361c3295bc18502394ad614e81f4a567102c3198515083d495e2329256a56313a489252af8a2e107a956c64724b14aae020818524ed4aa6192847ea54f221447986728337066c94852a58cd20d060308442867f0cfc1c58340a54700e49445247836e491a23fc1b908fd4a8601e806101014a7e0a4801100f94a7629d8442a5370044006814288ff195402c81f68627094423f8082861f0c4c1c1830ea3c701b48f152998baa15220a5c3a907460e9463541478296005c0a347698ca6189c392867111d6248c48b87688dd306fc02181e48dcb03e408d460f8dd2183c3724865925e242c43252978c9607b294ac08f0169084e1f683f104254a4e1f58338a52303e40a2528f8c1a183c38641cb836e00bc13d81caa51b03e4090528b811e0362944c08f01714a1e07c808f00414a160e092838cd6084a940c3e523d949fe49f888186fe224c440493b865224ec439c92110e549f63d9839ea4f7192c2175279851a0a5413280b6a4ef023c05b527582f605d405b490f924a243a939c1c304ca0082938c31d03ed49be00c8620a4db215c489c907122549ae16a839ea4d3012408e52678382199c31048679236219a932c67524c707d4930c89111d5497e13182ae9def3dec1728ef6a4bb147c92dc92d116f248445b525988f2495e01f842ca4ab18843da872f0b2d24a60db91d9039d2056494881524a7234c2f1441d88161072928c1b703951f063d587c0a49f017403e524d84aa09740fe807c8f7f1eac3df52498f6a4922925c40b0c52112420e52498e56165a923c2e50c5600cc0e652458c52113433b40bf81f2047205dc0bb001e02fa2b5c16f07b204b40c944b187661adc3e244ab91b2236c4474125895615ac258411f902e212a042c11f00220492041c085001a020a405c04908512026005880b1011490e2f287d5248324d4468523f91aa20de4908836a47b0fcc3ed523b8c7a109a91cc63f04861a5a91bc1c1065a091c10852358ca219e2919c62b039548c629c8442854b025415280d88c031dac3008676a45f06cc2d981aca417001c000920aa45b0b741cf522b88d248a63308442a44f0b5419d5223832e488c06c522580920482911c01b028948863fe81b2a3b705d48ed521f81f205223edc7b30fb548760df804b0041486e3069219885e13d421652178c861314217491584c60a2a480c9231201203e407891489b3135c26c85410b2d3b367678ecd0b2d4856325804b0855484e4678898a423061c2cb520f832e050c00d80d890a72494429520d8a76119c221485b81f60e7a409c81310b5025e0bd8096a41718a433b91cb083d476e2cb83890319211e8ed8846a41316bc24584f70999481e0e98020a40b13748ff51f1a3e2211a901c6eb05692076423881d11a21792900c6450dc547fe26d82b4a3fb1ecc10986670cd61f6a8fdc66b042147e60e08212a3ef03fc0a151f581f2050a8f9c0d7056947c649b88d0a3df035c8f6c263056947ae0e0866d042547a60d38b9c9063241c41848fb923623ea8f3c5af099947964928896a3c719b410851e191a222ee49b88baa3bf20f446951dda32a234a8edc937124d230646d88c0902f205c45f51d99132233c42c51d78b6a134a8eac3bb236d474e34a8480a3a321b4490883e9087182c4218894a39f001c0008629083a473633b91cb912e249447651c98d421b828e3c86d124224b28e2c2630561470e40c8930a38302648dfc6ab236d46f61f08b7aa3770e4c15c51b9838607141cf51b784c60a428dac2c7192546ce3d883c90dba1f228cdc7ab233546c68ce83fea35f222441ec92b107946b60e891ab87820a2a8d4c3a9074a3252435c92b10d5469e283853285e70bcc8d051a585aa46828d1c3a9074e2c8a8d0c26307820e7a8cfc16d0b5a06028ced1951111466e2d687c2a333191c21648df90a22246491885c9037206c4484807900e237c305519781f200828cac92b1251464e4439191926e211a8c7c93d109b236c4264935926e24d28c6c3c10519210e49188de903320644214827907a24ac41345e982da16841d381808bcf05bc2e083d30325159e2f485670bcd462e35483990b2d) (ReplayFast.packedGroup 6 0x182e474860a914b239c30548a391ca182a441c8e30c1515e6466857890ff23242bc487d918a15e243dc8c70af11426458850889132294244486991461222416c8a709110ede44183b686ff21fc1bf482b90fa0dfa410c87b06fd0b4e43482d281ef20ac07b481f905a03da046c81f01192016410808c80172014005480d901a002a408c8110015084e0e08212a0e706fc94b41cb8c62072a798c233248d3cbe035920c924b198c91c42a580ca0a92082c17902091cd63da873484db070c136420f8382083a106c1c1041906360ba818c83db06fc0f641eb837e07aa0f3c1bf03cd07a60df81e88417070410546a98f6e1aa2170c1c505c107960df81e4834705dc0d147c98f621f2244bc3b5233521de03491fa90c7175c97648238cd24c7a2a2c069246d0d6603691ea852b16d48d941f7897e10aa064c393071a0cea043c051052a01740fb933f22321514237912102be432407c81c100760084043912308ca4474314844508624ccc0a4929122520c540c781970ca6429c95d867711d623bc4918907104621dc064912300a20a540fb933f22321514237912102be432402e8431266644a4329844508ca4474314819b01f2070401d802109264aec33b88ed124a225c7978f3100024acc9a840c980a200ec14a80c901ba0b0c8398359030a0b8c372454580a20a5499f91190cda070402e8f2f1e62110c29d85410a8a44840af90c9007603e401084930b2e21760c380be904b1c943a541f7a21e448c111912300a22094232911d08de4484222910f0caa0a549929245219223ac07c892310ba448c32a81b900a20a5402e843110c605140fb819700ae429a412d10f00a2209488c9307224619540dc8051052a0174878912124b214ec221929f0cca0c5496d9124a1e3448c32a912709d24494996911d089a491499288ed2192249444b90f10002498a893d127214d20968878051052a01749a992a5088644a43329125104a429c03e801125c9449e02b9127224619540dc829b258d4d4e14a853b2242448c887865500a20174113807d007e00ec88e90c92683113499252db853a4a9c0f94825a246089c028829500ba015c151927110be246c412807d002200e40a29073031e4d02893c0512246189c314912725b644729a8c0bf224e061c960533f848a4b8a95dc239224543c614a80f900a200ec95d48f38caa06e497e81f690c70144232911d08de448422284312246195418a8051052a01740a4801101f243249a19324852b0144878886300be23cc88c815121924c3c479911921e20564890846f00a10a3e147838505294c162bf84eaa5b7191c92b52b18dfe1c82479c05111e64484431824508de020a479c05110c6091402f930521e1218e878910f26a244840a990c9224601641119351224219540dc92b1214e0a6c0fa8863110a23cc96d805122461194922911ca563014401d80612246195403e844508ca447431492b0a5774acc95d52b1a4ca4ac2465c57906fe4cfc46552db80a2018496d535180a2448c9a39129064a088c23f8863110a23cc891822324b24d3e32a8672a69b00fc2328080a55f00d4957534b830a046c00d80b4a4cb088c93253498ca64bf4954534788de14e495253458d421b7a9a1c21500f54aee95d9126a683022406452ef8c864bba8d2c3eb23494cfe46d887ea66703e4999533d85c6048299dc05f048a4b7a99cc88510c54cde11c8674923f089c48f533587e206ca999c33702914cc601d924ea4b3014489186230c524962931c223037248d414e9262a65f122c268532d80a200fc994c05b00f949960dc829d24c948f62e9923ca64b00d492291cb255d4c26113927125fb498433b51fb83820cdc8fd52df83824b7a968c8d3116b24ac45a52af881618a495752cd89221b7a960d2490b2e0404288528381fa165a20fc40b083d40760dc81f6923f06e432a92fc8c0301a40e083372505014680e912304764b4422c92c10a564c949948051259a443c0ab90f100d6151c894815d2192180418a93088c0319540dc81f710c62214479891f0c014b3697192cca6534c9480e92d1224619bc12b806d02ae43c4196815d21924c2698491f4a59f061408d52c1a2464074968845904764c94960805102ae43c4971910f0caa4b3c431888511e6057486480f9248a19dc88e8627224e0c0c91252e383824ca2967d1230caa06e411d81f5259e4b8a960d32522464074968866f04ae01b40ab90f1065a487c960532b819e0082968d1210f464b4295ac1b925694b46890901d22324b4488c901d02aa056c87890c900d64a44984c1972611014602980510382443a8f1c1c1065e478a45fc579117e2484464405180a6014488790f126530cb48f152cf8caa4b3a993c6290ca219d2992d01d2232056c80e911902aa43c486492cb01ce41ca96fc66b25bd4bb6385923c8a87150c976532390c6182c44288e8a53b01ac94e532189ce165a98fc06b0a8e110a470c6f10c16240c49288e0a5c70a74971531d809210b2921c5bf24854c6e1fc81ac91f3249447c53198916165a98bc6330a3a1d2a482c91b12094c5613c862f094a4bda989c03b010124263788863110a2422972c19702894b6e06e92ff20e54af601f807c90f324dc43c837ea247448c96d806b00c243c480e92bd0f4a4b9295ec061203a01ac95e530b8d1a188292cd2592239)) (q (ReplayFast.packedGroup 6 0xb9444dc89b10260732855c517083d42a601e9238a0bf460c82f8023007e00f401d803922d244c4876908f0a2e09d4854930704ea4d8c90780dd217d42a6222847126c608bc8c2505fa0be460c85490bf2156085491c50ab80ba42ac8a0924f088a1194238846b22d246148bd86290caa19d483888ed211e4794047920d112644c487681bf232d42ae02e807d03820174222846508e211ac8b4918522f617f447691e51126217c8769287211d42a682f805d23060304927844508ca11c48b491850c5242ac8a0933f22a208e42fe88ed23ca214c44990ed01f201ec12090a8a5e74cf48bd505fa6a6423c01c806120be4614238807ca0bf018482f9353211e00e4979914100fa42ae22290aaa5e701848859353211e00e48c1935b00f5417e9a9908f0072016c03d9353211e442c8c1821525e644c49b0936b22820914124918503821114047805b007211948b4920d0ca2461c84b82ad20bd4dae22292f322620854232847122d2461432a920ca6d318ac33a5361a6a6423c02d92fea5e7092c9795353a216460c06e90bf26c24d4a9b3c03d00f94d4e02d9352a6cb00f414753638c6e49448ec841ea41f111c907536181d611ac8bd535f91624d7642988ed0ce94d6e12292f2a6b3198c31f93578422083c0f591a503d14d5632581eaa6a701f401d815321d94d4632581e8a69711c404150ab88ca42aa99ec4db230d4bce0ac9150a41f13748bd520d806e18ac33a88ed23ca214c20e9251092e09bc951511989d2461a855d1690446429485f50a9a26200dc99e81cca14b195490750a3865a0d64848931090e3195411481f489ab21c419444cf899e15fc26a50a18daa1c8284bc2ad0cce47e2485c2ad121542460fd80d7028d41c6838885ea0bf008406c82db10bb0fb419e447f8f02143c39881048337021c23f90a12232017c0cd909708de42a442e807b0076054c848485d848a4d2a0cdc471215611bc99f90a308ca429402f90a9241a3acc758805f088a085403c80eb20be17f447691e526a2224c24b909101f2066c0c292f302921b9405d885d06620f041855351a49600d49659090a6970564851520da6064832141c2830d4a02429a4c5e310f6234a99bc4c9085d4cce335820ea65b061418753258ed6229c477531f854e0e7a984c26b0c4116162c2858d09d54bce245849325e54bb6109929e90bb217496052dba39617f2963c10500414aee14f86f0a55f185436f529f8bb2068a048c09104d9488e44990b1a39619c2850c47f010e42c488c90a1088a11c403084652156429432a82232446432294bc5dd036549ee030807aa4cb127492552638916132a92cc3ef073d491e2ee81aea473017403d5237907a17a2919c6250ce1488e47691e510be4c0482f491f80b2247a858c47f0d2a42c2906c15f212142c604390b101ca42aa858c25508fe021c9068215088a119407290a1214a18a49a4878b2161483623f920d010d483e314867511d62244878520d84aa01dc03c821508de11940729097214242a485286552682424407c921f06ba0482857c185010942b63978510a0df16bc265447f810e11fc88c805f25fe03ac82f49238c4e19da42fc031124511fe893847e8bff18cc20f447fa23241bc850847f2156425c03082230caa016495290a7216242b4954829d11ca217c2ff8906926f17641f681a292570a6c0fa447fa23211fc850805f11e911fe8379119212e021c4959127215624dc03092a50caa00fc95690b1010242bc19282150c4e4a9c23f51fd807e18f421551fb84aa020a495c0872232449c49551eb807e46ce030807ca3370b5c082491b85b6041233dc91b2236088c8864679891613322fec67b0bfa19e28c5c8eb0ce144a6321932ea24f018491451258bb6068a891c48f012d44861c98342a23b127c20e506f80ba48a48378082a2330394043506f810e0174927803f0072085400881492232008c22188f50c9e41bc855905f214a248c838d1cb219141be10a83152232037c83b906f20e2015c80e92612191446649b80df20ee1124838510fa19218a401a88ed23ca107a878c057053619540fa50c98c5219d2853c665088524de8558449214924ae85484532155248e24f924a9243189c33d491d8c8610aa3c6c68d0f1a1e6439a8620923708e410f91129217199c1074907920a1bc247ac66d088523a6031929e91cf01049a548e58caa4992471c625266d236e32a926291b3195498448cf809649ea466c063241d23260319222918f07048fe48c58f6e462a458c1b7246512c63d584b0830305b40c0419582de06520e7c1b7039d07260db81c8839b06dc0e6418382da060a0bfc16d02fd106e205841a8843102c210419382de064a0c8c16f032107e60dc81f883e306e40f841f5837207d20f9c1b903e51f463d687d08faf1eb43eb47d38f5a1f4a3e7c7ad0f9d1f0e3d587c28f8b1eac3e247d58f5a1f52449c44d255d213e449884e908b224c422480591b62012456c8db11b1221646d88ac9073236c41c4811910a2042416c8cf10592036467880c9157242c45548a192162282414c90b105121b6490886c90f724ac43d48219256208240fc92b103d22a649588a890fb24dc43e40f7926e03da046c937011921be49b886e8a13241c28443b7920e0eda169c90705a5229e483891c90d3246c434400b9246002a34fc8f50d3d) (q (ReplayFast.packedGroup 6 0x3a041218e990ca250da484c29d0cb2014c48481f48e2b515438a5439853e03647394945a89650e474e47158e2a0e1c1cc829102f20e3c0bd802103820ac49c294492876512c4a28e9ca89709d413c8f3aa893512414f829b1eb951262ca858b0b06164475a9443853a3b329c2c17b02ee036238ad455071e0e1c1cc8291288613a4157944902f205ec4a28715004125167408e731cfa0a6c13b943a8e2b0e1c1cc8291289209e438a894509f2273a4a2c17504f2251405094508e2b0e1c1cc82912892510c38a89950c2616542c184d128a24e14a274715a88616540bc858302f6516413c9455289600844e7871509a2515aa2ac17902f65152a2cc2151d02085c1118e7d241e3a62a2bc17902f609e4a28944f094248747a68217010d51560df8020a8a70f4c1ff545182f205ec4e18020a89f513c250849d1d15513e74784a51f015136a268217045a391aa26cf230442390aa25d44b045e088c791544b9e6e085c7aa5449870e0e64148817902f6008474e81bf1e7609d40ba8945289202844e154499d3a16542c184d109c2511e06e8ec8a70b16542c19445270a10aaa22c46508c6095aa21c17902f651060e08020a87f039c731535f845e4d7aa1ec1611d2950ee0bc817b136a0082a1cc2771cf950de0bd8179243a3a2c01e80471c6639d4228910f0a3a3a94324815b1d0a08fc0f35435825e06429abc66d00da4d5a0f3c30103cd50ce0528182a8631b043668620a85f167c8d887c4a85b17543bc813f0a9150ae1e7832707fe21cc44546a78f6e1a9c2cb54298386070415754278b424eb2a12c137027a0082a11c2690569508636586bf0c41507e3a887590c4150762de85bf1b8d506e2d0940aa8331684a0591df0bc5505e2d0940b23be1792a0ac647233210b4a09c0af0319161e2c685870a9150460ca940fa3e2178aa06c4f925f1502e1d8809f0305502624584d2a80f07ec159512f8a0e153c2915115a04644bc1149114a80b186c3ad54038c9207b215bc70b05670adc1c682b2a76b1dc443144b18b3a4ed4258540183f60cfa9ffc75d06754ff60fd93fb81920ac29fcc50d02094fde032820aa7eb208c47a833aa7c74f8c49653f387c2171c3ea53f1859e0c9a9f7c493012d4fb632281e8a773041c9dc52b98c2e4ae29f5c0c124054fa632486450f914f9e2d484b0a7cb1d0c8e353e3916e148a9f0c1270a654f7e1029292a7bb203445253db8d9e1b0c31053d987aa1f4a9ebc3af0e861f0a460c8c10a654f560e882d706114f4e0e88308a7a30b5418653cf8b0e13429e6d19d0f854f2e321842ca7931d74093833ea78f080419c51c7875e471c3e153c58cce08329e1c9350fa922e642288b8a7830a2c32281eaa77f0ed42d686ab0f894ef60e8830aa77710ec31053b98e6e0c329dbc06500414ed649888ad0bbd4ece1f087d3231e06529d8c099275f1aac14853ad821606028e3d1c705e14eae18893a987260a329d3c6eb19b6030494053a58ece1f4a420c84109514e8e9ce8162908322ac42048c1918224f29d0c64903cd4e7e49788ab09594e7641e8834a7370a2c13386dea733012448e5397808e07929cac1270eba0cf29c9c1fb055d4e4631f81e6805f18dc017538f84564e2a9c6c03d03d1449e2389126a5cf18f4973538b806e461c8ec92b29197141c46540fb81f60b829c3d38703d9425e03290968bff14742ff53898c9611cc0fb490b80ca242a9c3c0b301094e1626d84d0a157009c22790aaa707010c0f441c985ca07229c0c00d03d54dfe12181ea8e5b1cb417053578c96012c9ab537d841e4694108537b80d20cb41085379808e192418381eaa6ef0114214537588c210b29b9c62b005d4d76315865126ba00ba9adc64b26b54dc602992b4a6df08fc97153618a76118447a517b8c9645ea9adc47322f7012c21645378a6e14d42cb508f808a423a85fc2a310e1417622f81f691d323a482e80ed22f6137485f53598bee1592990c63d08ea07da8ccc049233107de02281f6a5e7139499052b58cb24ad2956c185252942fe474905d01c242fa8e6c2ff03d5461e1739186a31318dc20e51878c6a073288ec6372239461624686a8a2d3198434b515185aa0cf28a0c44526c544660349358a0bf19b410748e9a0be23a4030846f25fd423e25f842891d3423c82f88e908fa4462474d08f11d2020a898c4ed093e133c5e148e991d2454410a824b04a209148989185228218ac0178851112243c485f84dd223303ac8bd510ba39a1072017c02f04ea4942474c8e926c24612876c05906364072474d0ed2282087c82f865508de45a433988eb112243c488c90bf00b213a488591870a760a740f9831511d145a682f86290c4e45a49569188a233195487881f5217e0a7488c50eda0be11bc9ad824122624bcc17290ed26d7017c98752f3a6c2461411c92f300be01f29add35b00be4c4c876936b05d20b948c49131007a4db632481eaa6d7017c9b0918504720204979c03f007a45a49799130a6c31e7c82f535ba0be4d849ad879923094d6e82f9361255a45a4171805f04724bcc9ad9130a5e718a401b81cd10a623b42fe867308921944979536180be0d149b0830f261e11bc82f536180be4d6e01e824100f54d4e16a83eb06794cf62bd8548a60f18340f45287878246da907c63f03d1465e39084531925460e01b86372156) (ReplayFast.packedGroup 6 0x5d433b934111da38ec8f28853256600bc7358e430606011c0914f998c5205e40ba82391f3219dc9a088ed23ca214c0b08e331c7600c401792b31c8639ac023830702453e6611c8f991f7723b42fe4f998caa08e40bc817b23ca214c44981611c66391c71d802f0382390c02380209eef1a849334f738ca619da7b2c4bd084d3d760bc81770a76051279fc64308e63be625e842a993718543734945802618e41ca85910f1b1c3c350878d0d2d231618e8be68f3705d404247159dba3eda0e5c1cb0e2a326c731803b1de200f479d89450f363e3c74e80231e7e3be44628fc308923d72462c1cb0e2a326c731803d1e760e1c1cc82910f363e3c74e8f3f128a00ec77888c51ebb3e9426e9446918b160c2ca84d3093e23148984f3f842a08bc9a58fc29df300bc9b188590a2e484c7db911d1dba3e9264dc1cb01ce3a7247fc14f1e2d21560ad8f728f373a7401f943e83971c541c38399052216542c181cb0f36215447f8ef9007e134c79f80791eba11ac64d4f5d84f212945e182c1189a1bfc64e4f3f8b0600fc01d859509a6215413c8f3f094a323c64c8f5d1dd2111c26d8ee49ebb05d40868ade9e7f00fc13c8f871e7e513c647855b19313cfe2708f1b81ba3aea77cc71503961e6c1c383990522215477a8efc91ff0e1c1cc82910e2a072c3cd885511fe3be477ec0eb1ca93be61c3839905221c540e5879b11fe215477ac4e11d03037471b48ff90aa23fc7408edd82ea05dc5714e81807e326e0758f8091ff160c2ca803f09a600ec13c84a511fe136c0758ee495c717dc0d749b982ea2b7c01d803d070e0e540bb810b18c24bec18448ff82ea2b7c0868c98918b05d456f803b007a0e1c1ca82510612512242ac0231c6600fc01e803b1d16251473e88551d321e4c73a8e7d1d160e1c1ca8edc90ab08bc45888592426499426d8e8e8f37039c0e5879b01c239ca3cdc0ed09c23a3a189c4a508a210720e5c71500260e1c1cc82910b2a162c1c785830b2223140e582b110aa0854189822d047608dc47f83950b2239f474c8e850c7e198c96f879a91ff039c18948fd91fa484c20e479b8c42079c39a431386263cfc0e543138e2a00f44a285830b2a00fc269838707320a441c781cb056221544dc81750b1616443cd8e811d1608bc1158f8b1eca4cec2a283131f323c247c385490a5a2b8c0508c9a8f370e641c781cb0e2a00f44a285830b2a00fc269803b10aa0ac414b8023070e0a443cd8e7d01d64814043479b842a0e1c1ca822f045623fc2528e991cea3a143cd8edd9d4a0c4428e8ea985d6318a47fc62f0d3605d456f86bd11ee23f447f89012426204c3788421039e193c32b811304223b741978ef89373399c77e803b045e08ac77a8fc71eee151478d831302a63eea42ac1cb0e2a008c4dc8ea91d0209dc318925110aa23ec7ae8e67007e3e4a7aece810c6209dc1cc838f0d361af479f803f240a513a79fc399071e3d72754c38707320a441c782b50b2a160c20884d31d523cfc7aece3301d6481472a4f3f8b06165420884d302ea05dc01e89451cfa03ac2528087193a13fc0d74efd9cce00f479f4ea98c5e008c0ba827724a2215442c88fb24263aa47508e67094a00ec56f943b08413aa631784110d361af426e944e9d033a04025803f1c853a06728803d1e5526e61cc838f039603b407392051d1d24267848f65065a4a6a433c4dd1f511c8e0bc817702b6053c7938efd065a050a165c5c12821072e16581cb02f605dc06e872301b238da391c0e70597072c1c3839905221c544848f5d128a160c2c585950b2223140118e7d1c6618c4116925110a22244165872326e23a02391c69b1cfa18c4011822d24a2214c4768851036e004c1c3839510ce3a64331824723f23a144dc8e8b08163aa440387230c4218ec3448ea506160b9c6344ea98cae3aa432f943c93733a1473e81b700260e1c1ca80490c7a39d4184862105ca1c8c4dc8c45100e195c3778ea90ef631b2433c6510cea114422c8e8b1d2a01249b08e75029e39e2165c38707320a440bd817728722ee20e5c38707320a4438a89091eba25140e58e7d0596085411782171d3250dc74042cb8c62008c0ba817724a2215443393851ce60a7c98d82ca8397160c2ca8715007e134c1c38399052224247ae894502f605dca2894570396215447d931501ba036475d5457807e05ec0bb8f2b094a313414f80d91d61514601f94571e561294a285457842a00fc117821728a212947c594371e9151461608c4c9ebb25142ca85831d423cfca2894571cce00fc2698f93094a2f0c11782171eb9515e0738ea0a8a318c47508215039621649099451007e039c73354519d42008c2ca81750b06134c7c984a515be10840738e67007650ee0868ef492131c541c38399052216540bc81750b0605ec90e803d008e134c4848f931d42399c77a84a504f22b7ca1d81d72893042c630543b9786088411d8f5d9eba3f1ca1bc663041d24262c1859502f605e490e84d30e2a00f41c3839905221a6ca1d94491c662424740820f0c9e198c74c823b286d24261108908a89309e4a2884a5189a0b045e1543b808e00f40bd8179243a008c0eb943b289251460738e50a89714e419e544984f205d4252862f262a313456f8c6111fa0a74909841d0842044c76c8e3b04861144776543b842a1a6c01e8e331212)))) (q (q (ReplayFast.packedGroup 6 0x3e9438a88ff1cc711ac73148ff837e1c547508fa502f205ec233802111fe3eda778c1571e2d237e0ae8ef08f3304ac40447158f32237c7508fa51cc61c5447fc1571e2e018c0708ec891bf01843ccc1cb0f323f0c7508fa511fe3e3c31484db1fa2237c01180390086398c79d8451046a3d6420e849710a93d667508fa511fe3e3c8f288ed264d237e3cc8fc31d423e9426d8fd10ca223fc7c7862902f205d40bd80b51df2008426e826f1eb206fc7648f3b00ae0a8c01b821d11bd23fe02284bf24e921561cc838702ea05ec05b80bb00860a323ccc1cb0f32398c82f92f48f33072c42a88ff1eb208847508fa526423e3c1cc8179070e0e3c1ca817b09ba136c7648fd105720a8c5eb8997089e00847db804300821e6479d8ef11faa0c441758bd091ff21547508fa507320e3c3319205041d21560e593711de223fc7ac824710a923fe0e593711de24dcc79d82151d423e9402988ff112a224495a84db1fa123fe7508fa526423e3c31b90ab1f6e4a7447f5373849a21529b8c39902f20e1c0ba804126e20a340e8811aa6e305d40bd80b4a5eb00e403f505f87320e1c0ba817b049e048c146803901693be60bc817b038201b401048df91be4942750cef91d423a742768399070e3bf6146859502ea160c0bd80bb016a01142654ef99d423a74276859502f2160c0bd80431df201840338e6301c63b2277cd21d099649d2750cea101d2398a750c0df1d92026402d81ca9d33171c0ca4e8f8c4a08a433a4e8b8b5a0ed43e24e85a3260ffa73ec45108b23e1a73cc06d20bd39d60ba8177035939ce110823b1ea91e3631c8019072a164432e878c9c67485425e829095c705d40bb81ae937318e434b4477937211dc06e80e11c6511de4dc812308ee38cc7398efd00c639e40ba817702ae2b8c74a4477937205d40bb80eb01ce11dc72a49b980c2048a017c0370c6e39f40174123824605d40bb84778bf606ba181c643007e11dc77c41239cea3a3c9b981230606242c9b8430386064dcc0e094391cea3a3c2ca8583099a0e640bc838702f60914120828b286e00840438f69070e05d41ca803b1dca0c244dc82e501422b6273ac0eb1ce939f68ec841c9ceb4dcc0918e7512164eca73ac30326e60704a1c8e8b0246072c1c38395049209141208e991d0a39f422492f5007601e473a830905ca1c446a2412386064dcc0e0943902f205d4a1d9391042a0914120943f288e39f474c8ea11d163a1401b862b08924c9c4768853039a3cc41718e750076048aa23c30326e60704a1c943b2722085412080eb287f3a3c7c08fa91f42021c01786510c5250f642988ed0ce54e46a1d85950b060c0c9b981c1287213341cc8179070e05d40bd9391287a3a3c7d08021007a0a2c043822f158602845e1543d86064dcc0e0817902f650f401e8020a87b0c0c9b9943b038250e497a8023007603ac74c8e8b089250f29c8d43f272250daa1fc03d28a94e460e09439272250fc2248e9904ea3cdaa1fc1c128724e440bc817b0042008c01d80eb287b05d473e8e991d4239d431b822f0ca2443c993851711da3a54429846f039a044c566543b86064dcc124934aa86f3a3c13a8086a7234e447455373a6c64dcc0759436a87305e40bd803f004150de9b993b381ca39ca9ccc6ff05614e4613a8f2aa6e73a3c9b1937181ba3afa9b1c399071e05ec0bb80d926c313a4158531b85ce2eea898c6970f42094a7b6c74d0e693d967b28f8708963e727b2c44f08aa3e027a4c17502ee06c278dc28b0c1d3c062e393b29deb4a740a78f0c9dd3091c3728ee91db3056c7b646e5871e0e5432f929d06790c0e18186e506063bf2762cf4d08963d223cdced9029e0574780929d1ea111d626e8ec486070c0c78d866107320e1c23a828b03961c6c31c81bf02f205ec234802103a61a5a23ac79b08e93a963ff81ae8f3705d40bb84f7035d11d63d081cb0e36183c7b28ef507320e3c23a91311d4911d61c3839526360c2c0e5847502f605e438d86390dc61874010879b00993c9e11682371e4d4c6e0e5871b0c1e05ec0bc86390dc61874010847502ea1d5498d9131010a013298dcf651dea0e641c78ea582f605dc15880d91d4911d631c84bd08ea109a97dc2e919894bd60bc817b004144c61c383950cc6090c9c8945504221d54023835f06193e661158f9891bf237c0fa4f998f42392a78dce9901ce397a77acef509c23a9277acef51c653a06740845108ae3e02740ce5508923942181c3031dfa1b92181c303088a072c7b2845908a23a0474a8e8b097a4e647cc4e8189ba3a0478d4f659c66037426e8e369d03190c7b243039d020c0c77e511d9dc63c267ae814f1e113f1e30d86e69f3339d40a78f5d1cf13bf607680e71d1d0c0e74083031dba039c74a4ea581c2039c7394e818606396c76e86e59dfa38ca181c17902f60c0c3728e331ca24874721822f26e6214c476817b02f24874721822f0bf91b9637280e71d151b9611d817902ea05ec90e80e71cfa18ac01485fd11da214c0e682e302ae057473c8e7500921b92181c30304763e6496d802b11264acc74080e71d093a0607381751cea4bd475243039f3218a47198e4b00620c0c10a822f0446390c7238e8111264acc71d93791cd53a0696f8e6f0ca642c2181c3030ca2194c32a8e671cde391c19790971d010c0e018862902f2) (q (ReplayFast.packedGroup 6 0x9723c7c3f522491e36021828703d9131625b84c50b2d1c8e3208f768e37014c43847158c5242c4969465f88d64bd22c1c049085d11d602e921e871f05e40bd80bc855b4bf40fa414d863623ca013c02708ea053472a82ad01ca38da0a6c2ad07320e3c8ff865f055a0534013847508ee072c2c187150cc639f438d879b1cc51c6e331820f048e11dc71b8e67053e392c9908e511cb60e1c1ca8ef900821e4c71d83091cd6145c97d47158b06009c23a814d1cb611dc38a81cb1cbe136c73386511df23ad40208e51268238ea2c1c65f004e11d41568e37029a396c0e58e4700ae391c23b8eb509b6394473386e51cbe11a42c146e58c521134472458382f205ec31c86610e36160c01081bf2261197e23b81cb001a398a156c06726c613741568475004e399c0a68e5b08ee1c5472a8ef90046011402080431ca238ec72184470a2e18dc20f889b23ca39ac47693270f26397a23ac8ff02f205ec030944100c24d8c030812311fe072c75f8475088a49d4264817b02ea02d413784971cc61c5475d846d1d6111d647f91b288db18dc433414d829a01842378ed8829b009c38a81cb02ea11dc23a844508ce11b42308e551cbe3944314814d1df2008c02080431c76390c44d8e6b0c82197c47693270cea399c32986a124ce1ca4737465fa3ca214c9258ecd092e09bc05d414d88c239442368e5f0c5211147238655214a432471b88eb112213a40338e470caa11140bc81771cce239414e805903e610c471f83150299162e19e835888eb11d4013847703964bbc2c58e5f1dba3a022c5c4770c7219842c58ef91d8a3afc39186968b1711dc0208e3b253a38fc3d281511c9511d6013847703960e1c1ca8ee31cbe4a7471f847500ce197c9b18e6f1df21e9473e80411c961b947218e3b06121e3a23acedd0b2a162c3c6847509d51e3671b8edd0b2a0e640bc858b071e05ec77c8e47055e0a6c4f280210f1a13aa771c027039611dc9778e510e2a19bc7718629001a3b9447693270cea399c32990a70a7239ba771c4770e2a072c77c8ee29dcb214c8f2862900460104021841f1c763cec7214ee39d8a3afc12b8c1e9db34bfc0914867806e219a44dc5ff05d6226a75dcf8101ca3aea758c08701ca3ac2766c0370c6e4942762c17502f602d4755c6d5016d25160339362804f009c4a28eab08ed25160138ef91d8a4d8c4a24ec580ce251275fc17502f60a1c05a4e7d84863a72156c17b02ee0ab403280d8928b03b475f490983fa0aba433c41d23b249423ecc4e9055d11d632e8944804f0034091802700de072c2ca858b0cc211d40f785830fb211b44a2936309d51f6602087d901da3b923ecc15d01da3e723cdc0130c721a8438786210fb2164636f80b10dc111d60138661001a072c1cc838f0b2211d438d846909ba48144dc8359048e1b94484800d02460104766447588ea009c00681230086010402287150f3603b43d088669213057476c48679f023b940438f6923063e723cdc00d070e0e5432f929d08da1e9418486e501da3b940438faf1e1a3da43c7c2e5063e348a2c8c027001a048c020879a8b0719840068123008605e42c5859102ee1c6c234922b1372094c3c783650f4a050c2a44475804e198400681230086011403781cb088a11d422785831d8a3d4438d89b90e471e941294583889e009c00684450cc2048c020804503960e641c785830e3648144dc8ee906b1160e2258f651dea3b9223ac00d024601040228ee302ba3c247c3402780de072c23b8027088a4bbc23a84511d0239f4755800d0082447223ac02708ee072c22292ef1f16112c7d08e63089e3ecc00680411dda053c7ae8f12817b06fc0218020804f009c07680e108ea3e82028c643008a4cda013c47700de072c0ba817b01da160c011802b0052009c77c8f371eaa02f475a828700a1160e0768f2b08ee160c38a87231df20114020804312111c8e23b80ed0b061c8c0e5817902f63d6490e8eb5010e3ea47a6862b10cd3d669b180e11d753ad6321905c8e47072c79b800d24e9160e07684770396160c00680671cc63afa2c1c0ed1e561c8c31480ed0b053aae73181ca8b074d8c0708eb50b06219e02988e48e4703b423b8ef9008203843918ee509ba3aaa391cf2b1df2010c03686290e2a03842c188670ca223b488788530e453cae27484db1d7f038475f4ecd81c23aaa433d3270b0716542c585830b22219c76647239e761c8a484c1771e563b8c3158f930ca219d447688531e62053c4844f559e563b8c3228e9d050e07b417f825a9e77043c0e64f37898613247c047d98fb20e542c887c70e693c9e24b8f238c5210723ecc6a10fb21c443864f1788be39ce25e92148e2b072c10a8ec90e2a39cc78b8e9d00da048a78bc23b045a3cda38acec90e2a085423b8e5f1d3a08bc7214ec9842a3b2423b8e9d80863a72764c7151d923e647214ec98f423c9a750cec91d42397a778c77f0685203e40793169d933b247aa821b1e6d3b2611482351e453a86723821d1c853a76322828703d1398e26192748e2b1c5447fc039001a048a38ac0612685072e7508fa50e2a072c73148df807604720e5c17502ee072c7db81af1d4217dc7d241cb9de2237c76480630395237e06d8e9d2596237a0e5c1cb0e2a3a847d28399070e05d4146812309ea02ea0e5c8ff001a010c0e548ff9d42) (ReplayFast.packedGroup 6 0x52b616b80f9061152ae1c98310a9530ea43e154a78df61f6aa52c263078a1b4c3e48301051909fe0ba827f073d47ce37f91f2a947499c15754a185aa46941f587b72439527e05391aca93b174447a549b80de097244dd46d11360c3a3ebc75d0dd61f5aa4cc1d1051d525e3ab81d9061d525636a828ea9271d3c3d3549184d64ef29f0c75d27c1523e43193870cd60ac2a46c1d70611522e0eb830e8e0f0fcc310943b0e0e0ae284bc75d10c5231e463909725f552263e3830ea90f0e9c47f529d84d20e7a49fd29d127d3b661c583931db1521679d9483a31e064a9cacf3b272a064aa3fc5d90dfe51faa40c57d0b1a134aa3fc0d7281951f60e293b89dd30f5477453eba7e64fac74c547b8132390a9e7c57b279d4f5e38593d6a8f3465441e83c10b5a3cdc72587c527630e4c9d854778f6e099c1cf54758782077c3ab830aa6e7171c9b954738dd61c82774c92712663ba494e546987820744a3454719962492c59d53a981664ea2a37c2d9061151b60ef8757061d513e069944ea8d7074435587371cc551a6184830f1cd61cdc35587c0a8cf1a440e88254a8cb0f740ca5463a32a1f12995c0d5265551860bc82d72341517e2d683b523120602a2ec68b0eae1e9aa1dc0d12875504e08c9412a82b095402f825ca313470c44b45018a024282361c6c30fca505213fc3c104fe4622a2dc069041d51662dd8596a8af045c08c8020a8ab0f041c982f7051551462888596a89f033401048c78c02231c032878ea82b5054a235097a12e231c03481a2a8931cdc3e185a51c21511e1618d14a82b5054361544187260e141cc9308a87f0e4c1c2830aa877032c0105415a82a4c5aa1cc2d90e69203e4078034a86f0c2c186804703d150d64e58620a8670d3c63b542f869e364aa0ac70b03664f5e1f991eea47b1dc491e53bd89221aa29dcc2d700414ede1e091a123720b6431053b3990e0af46744e3f876616b471f924aa75b0b1460753a98b6e06329d2ce9d06211df641b81688ef71df43bd539383fa0344159538785624e1c15a5391891a123c1365309a3724c241cf4c5385860b1c629538780ca08425e4c2c9058e2f229bfc2c1181d4dd616c839ea6e7031c0ca537185b20c428fed1fd06214d8e1cf91b904ce18829aece850ad54d46022842ea687006c0a4533785920b0c5ef472f8e5e1882179c3a9068a1ecc16192f51a2a0d741f98d9305e60f3c04c83ff111220f48ca8e4b0f8a16a499b4df58d561f142d285a91be90bd61e08175031a0bd48d042f384c60f0401382f305154cde70080b316754c8604a826ca62f0b1c65852fd83ba0a3a97dc5db07ea1f6a97ac2c918711dee3bd8620a5cf099c8c252e58ee6218a969c3cf23614a7640d83fea52713d49975243878e02cc148522b878e02cc8db46c38d86358274bc3ed073d34660e88e6b061130f61e081d11cd60c42361cdcd1c4e1a3c915924325260b2461e86ab154a0b0c16380271a3232d436186cf1d2d4a4e552874f05920b0c1638c3d1a3232d40e893db03fe0952942c1d904b949d61348e7ca49716b4a0552439b9a0b2416182c7187a346465a81d12483098c8c6522b9b9a0dac1648c3ca43f108c326521d8c4246f4103833aa3ff0b547e851fd87260a4a8ecc739113146f63b787770c413a5e7e8838b1d2d46260c28308a2631bcc37b862090bb0b5442e51298ba213aa892c3c103be4476131828c8deb1bd437c8620a23301049c3510f8f5a490a38ac4590e293a3e32a8e8ea1e30ea4a1750bf84864462838c44920e1429622490a49deb191c77a4edd89163b72740c5bd1d0142ae3289232a0e7189c7b9505f8b8a50d27eac3ad27593f461e093bc839300cc0e44fc3845e4d727dbc06325c924ae02990be8f5f015c49540f782e203da284c40f0a111a7e3d7869e903f05c440f480582e62012046c17301190b4e0de82d290d31034434482d881a20b2244c40d09113d561d88f549e77171c79d4f0d87b63c32784c5cb1e11392e1da8e4a9c8f16bc723465f80c2197a7d4c0372311079e32481e69f4b16949eb4f998cc24b9a2ffc44f25a500d601a85fe9f2701749484f8f80924dd27c5c63f26fd3e1e11190f09f030a7c34d86f09dcb1764772478d8c8a1e322c1c6470b053da6025935088f711ec8fe48f580da23d27b2c04b20e53d763d8817507961f2436b86c50b2e142c3104f5987c2464449a85c71e76064c3ae81270a913d562d594329ea34854977828a9e9b17ec2814f3b87c21f4a79bc3b50b5a20f48ca81812772225a795c5a5021a0ed40c04f1383f64a4a786c5c327493c2624584f709d53bd621385b728293bb62d3940a9dd3171c8c8893503260c7c3e948ff8b5623fa772c3f101ae068a771c5bf0bc53b7689484cc9d2f3a5c31087b505b2468276cc2d71ccd3a5e0ff86f923893a562de85a10bc524de74b8e950b2d15d609f8936864324d43ea87d10aea0c8443c4ec58b8a04bc0c94ebf8aa6159a75dc3db23793ad62f18eb1a4821f4a740c54d234d39f61f593929cd70e4c1c181d10519399e15882b5011e4eda731c3c127520c2a728c3c106d607449d493bc9c9716b40c14e47891613dc2684e43830638fe42289330f8938ee032928491e723cc2754e3780924f2a4f2c4f9265d23fe050818291e7019c945489b8e9e1882438c30910cf045c939479b83a2))) (q (ReplayFast.packedGroup 6 0x488468a53958b8e0f849ca55198f6a0e7a9cad191126a4e52a8bc3090c920c329d9c06b02910bce24584f909d61bcc1794cd987da336274bc2d51d2d314e62993b2aa2b0c2c3229436aa27212c41b8162aa23095412e805f23f14e469c8839eaa1f03f408e4885910a12b2a81c5b50da21f229ced39d036953c60318142a73b53c413f87fd2739533e2ea81a2a94b1dcc19e519da33a225aa51c7570e9e44c2a0fc5d928194e7615e8cb0a3134624925532da04e4064119902c85e713e427586f70c4250c432384ca84ff09fc1b583c105e6098c13f81d105164e74a0f932c85e70bcc1e0939d0b72507c3e486d3288e0bcc9ce941f2a060f042dc87c90da63722a0ac0a7282a0082a0fc75505e54e76a8181b4a6ff46bc1ff52f5a73a05aa17ac5a7283d09fe13f950305e60bd40da85b926fe529497a42f584fe540c17987b1078229249bf826315c606d40d985b907e251848d082f50eaa0b6405687c928761b6436394a3056953362d383a7283f04340c0430780b6017c157427fa6fe540c17987b107820c1c57181b5036646848dc85b9299a0bec17c818d0f6216e413f86c704c653fca30943b299e507c10482ae860f4dfca81933484ff0f04183827f2a1b0e4c17c828c860f0f041478307031953362dc87b107821f24a8683932a1e5334187550f87820bdca85550d87820e7c140830aa6ff540c99bd33726fd542e143818caa1349bc8fc5507821a44baa82c42f119e011414555038fea0bcaa80c1271dc953fe1e081dd2979536e1e081dd29b54b0e981803b258553f6333870ca9f7171c1f082d5067652e4a42c75d024e52123bbc0a102fd0bce3bb82f307ca4cd2a7cc0a7012d53de1da88fea9df08dc11d82212265467e37593f28efb1df44254871876a467a179c2f310e253bc1b5937ea9df21c41798777071a0e2c1e0937f03a246b495f8308a9c7142c3b6874f2871520e9ed93bda77a1882438c4030eef1ddc0d9887104c647cc3bb82f31b914b261f085c729064fca3bbc3690eee070443882632592538c0e891ad03fa533c0d754e3a59221c43bb81c1035e05d4a5093110eed53360c2828aa59321c43bb94cd034a0f0413191ad03a20a340ff81c101ae47b4350889b25923b92a66c8710eee05dc0e08263299a0ad4a508667042253660348ee4a99b035c4384ce980e253e23bbc36910e233a43fe87e90eee53347134df587c237d2a66cd93299a2eba3bbc2d506761ddca5c54cd87b237d2a5cc2d5067133a6438826329b121c617994b919d20b0417994b910e20dac60754b986d221c2721c3b50b5a390aa5bd1891c9551ee755828a90e30bcc1e0947b149252e49bf81d1296e0b541008309036a046443854b7a8f606cc179947b29724dfc0e894b729c552e6a3d94cd03a2094c0d994b7a9720bcc52481b5296e21c60e883c110e15336179947b26ff4dfc67454c7a89e4a7aa3dd4c729de51ec0e894cd04ba53ec0e894cd04ba53dc0d754cd83a207041e0805f297206bc438d4cf235a0e4c438547ba99a53bca3d81a529f9538e12e866329c647e2a7ec7fd167553e672682391cc1538e03294e2a98f53bc0e8825529f2531c0d7547b83a20f041da947b1fa20c2439b8107112e470c8cf547b8b5a0ed41c98e6b235a1aaca3d54f9a9f253ee3c98fd0a9f30744a7bc393235a0614a7ac793061d53ce02e8142a98f53bc0e8825304aa0694a5c81d10d2a1a0c346879300fa3f44728943f002a006416c91ad298e02da3bbc2d5078251d43bb87790ede1e0c1869291035e49bc0ba9476a9df53bca78c7fd1a2953be16087fd187152de02e94b6a97307441e0803b007252e2a76c39f0b26025aa75c11d061153a600780d8a9cf17141f08f0d0266520a9d1c3b52746467aa72c2f7073d538e034929ea9c30f040ee81190611537e16a87730675533e05694cea9bb01740a45479876a51e2a6dc0390515536606b82ae9beb098c15791c501821bac6fa8e98a9af077c7314835916a20d2a6ac0110291534e10382b0a9a3017c10854cf8782061405393b906115336179942f1b95532e05f8ee4a85f1ff471253c7a61e0c3a8c7c03b061d37d68c793f299b304ec9e346c390de20ca179c3f919b23894179836b29990bce17983d529960ea466c81b502ea5334361893310360ffc54e94a1285d1b0e0e88263078237d2179d4cb04c633641e086c3299a074414686ab05e6389a361c2e30d86532c1318cd9036a05d41e094cd03a20a348d680b3015a493431c86df0f6e18743508ed923420fcc71354cd99b24bd2a65ccd9288d53262088520a98f1b2431054c58ab605aaa61c26323e54496367912499b33364a60c263297f47cc0d94df585160a340598df4a3e70fc48f954bd815a0a2a66cccd90586345aa5dc127234f153c8d3549f8ef204fc19e5469825a0ca266cc1b507820ea499b81d129760f541b5869128ce09740e0805f28d224cc40d82c307fe0d3c66c82d504063f44184874f0232045c9ed9273051951a60e094690232045c0109273293d52ee99b81d1036a0f0417186c306d61a44a33825d00be01f4056803b297346b41c98308a96f016c94f54a78ba20fbc3bf94a6a96b171c2b5518b8ec21d94403918aa96702cc2db932ea9430b54a3a91a50f6a5282a58c3cf069e0ffaa57c357069e3002936d26d0e95231e2ed83f5118d) (q (ReplayFast.packedGroup 6 0x5356a91883ea99707ec1045403807a500a49dc1fb019250040cb8e7c902321bc43c825f1dca035c09382af03de0c9a088c3db0ece24ec78641098212044440854bf86620abaa5bc043295f18fc0f5548da32224d49ca839326a90bbe0e382eea8df04ec9fa53eb8b5a3f529f2c3ad0b4e044c0c053ad8b5a044c9f253a39dca21dc104539d907a22249b6c3cf07fd47061da85ad107a46548e0535587c24faa8e0ce4b23821f12926c75d27b109c61f88270a43f012c9aa51d1907e21b417642f1a3a20bc240cc93110323f528c4c291051a32ce021936c8eb308bc11690368ea3010c020830884ff41ec81980db216d027e13f93ad013e32ca35fd3a329aa02e204fd24d28de05d404f83c50f624e749d681b307e246e42dc827f0ea2540c3e486cb0d7e1c449c991890eb2063408c8117243d1d660ba81850eb146261f8839323111d661cf831104d2075c05c4751a75a027c9ce924d0f6206cc3a8875928914e960c293a4a8e310c4281524da75a4932a37d3ad036951261f891f3041207fca205435878a54543e45433a176421406d9042a85f02fc43253cd861a011c18553ad8fea027a9d1c015001a02e299ac5c707c2064a74cc3e11d314c7e42288c2a62f219401e8308a5ab0ffc8c994b4981f52bc6b78351181d4a7637f940ca4eb176c06b8ee509161c2c43184eb09ea208a191c2690152448a104c0d70645027e04f820906d6493613f8bc9190f4eb464349cb8dd6030415943238dfe0aca104c369013f027c19189cb0411487e010943b04d253b265ac13b27bd272e16a939d04fe487c1638bc90366272c789952b1969487e16a8c8714920b146078f132a5606cc65accd9032e04d493a802084130824191827f19674c5c6e44ca38c821b82104c20907260c8ca5f939c84fb04640f1830e84130c8c13f820919660b1c6e54209a43e0c8c04f939d0366082437f827c98ef24fc3ea427d87860c2c0df830d022e04649ce943b28460acca6c80208413027c191939d0786487c0ba87d104fe1d5c3a782090df250d43e88621058e2922104c74f0eae1cdc19181b304fe1e4c63b83b3273a487c8cf809f078605d43e8862104120c2465181c7272654ac8c481ff04be09a4159825b0042065c03e810508d615f4390818d0d56026413e4209a33e04641044ca3a73a32d498882b298ef321ca198c7719460f3c1d485a5279a0ffa104c1172876508c15982090041487e19193352739483e13493eea33f070c0e082b086474e7404f83c307ca05d419182d5034a09fc3fe87e9233e0c341858119022e06fc16a939d04fe389c5d794fb040a07ec98180211872483c674929ca33f0b543c1833b03f654d2191c323285d2196184951703d109f63e0886504f946261e1817526ea0ac454ec1ff0c410c8e04f8323153941e632286e0953b4e741f287e90ffa069413f95351b262a747138baf296a213449e8f0d27e6387437594e320f10c8e04f921f07664e741f287e90ffa0694a2489271b26389c1918baea0f341e41c982d7056a4cac08c948aa0f30f0c0ba952b0fa20c34185811703b24cac3108e3f83fe0aca65ac0d7273932ae16a87570e9e48723e8c7b725a91a2638187090c410c8e49a919f0f5a0f640b79191126a3a6419180c110f2097c15a467f8616011ca654321827604d4010427181ae3b94a988069055d027e0da939d04fe0ee404f82d50ffa54d4789827123121cdc18683198616011c05f427185aa0ee46598ae51e6e24e44e583e505aa07ec19d875d1e260ee43f487790f061e1c65a8cab061a0c2c12d85c3008e03e402e8f930f9e0084a1d86eb2845027e3fe867f08ee0ee49ce83e504fe1fa434486eb243e38947138d93167651c43d583b307b605b404f8e3f107609c449a887906421f44166831920f23a1c98f521f84fe1ff465846898ffa1a2490f809f1675487e13f8cb08d130ee49ce83e50fd209fc90f8737196238947138d93153a2cec3d5947107660f6c0b68e3f107609c48c8893510f23c341668e1d061a0c2c0238323175e035c772942328490c8e1ed85c71e760c8c0c9467f87724e741f2827f013219fc3f695350d12487c39b9185252a1c2c15a521fa31252da33fc27f01760ee49ce83e50cfe461494a80b52a6650a40bd826928461bac9ba921f196238947138d9316761eaca3883b307b605b471f883b103209c449a837f0fa20b3418c8323061a0e7c75c810701c24e8a90fc7130e221bd40ec921f24994dd63da9374a30b0104021830e8cff02641dc939d04fe1cdca9b94b723121a24a9c867e8d130e4c13480b50082523233fc0bb07720f94a8c825d04a61c6433f86890e26070415a9185252a0104a378620aa330f941dc81bf05f219240eb9295016a0ad40bd95190de954e61f28039252a02d437f9422a31338948c48b3aa96f32cca5b8ae4aa6f09fc3fe953598720b146585531aa620ad2a99d295016a005413494232a630abc3338210aa5f0fd42ed87db0a8e1e3aa09c5b70786504aa96c50d0b2d54ae1e18119291950cea198c86aa530c7c0b255278d2a01f2a92c84b2a4720dc0b35521aa2a0c2c0ec86e0aa3f06fc0e2830aaa3b1cdc083912ea77713ac24893baa93f0fb4a4f4a6f94de0082a8dc5c30ece3c342a78507026223029c1d51727060c229ced39d04fe546c0d28c52aa3709fc9108cb1057a) (ReplayFast.packedGroup 6 0x1b0632286e68a03139c2ee850109f2122c3fe81b50366504c2db95eb0e42034ca0980cd28fa065c0ce80d70b6e0f0c27c86c127964c8433c95b1030a163c082944f037e1b441845185a30a4a22280c4dd0a01326e1e1945728fa5672280d5d106d61a443fe85dd0366065c06980d70fe2140464d55f9a086440c0aa91489937096c3908c9b23f157463fe95d0a77b19f434387930e3250dc0e28393277957de3558026a7ef19b4a185333a7ee4ccc8a8508984ee09d48444c1789e6305aafad215084e202c323830eabe7410c0739084abe3055488155ef81d63fa2af6c5591ba944ee110823b227557ae38c92d9099557462ee95d0abd3167c2cd8dbca92706cc0699492abcf2c740508db4abab15642a98db69c1b15642a98e0ca42f156470d4501836606740da836b05aa0cf4a9587832925139e280869306d609740ec81d704b60194add87fd09fa1c8435580270bba13942738433242e1e54a49d5d50369485e2409217119e1b04a189255292557962d0859d0b362c9aad2c04b2b493ad62df8eb50bc60f7c1ed88d319ba3cdc57755e39fca03ac819550d87825432af0c995058e2672aefc0d7035d57762ac89a2abb716fc75a54efa9de576c1118239204d576ea77902d043e40daaecc5b50995514616b94509f8f18447e346d18f2e0c42365c6cb0da210ba280c5012baf1774ae6c7fd036951461cb82d928a1140603385dd2b9a14043fe87a30f2a5756ae980cd0365574e1e1947d061a0c2c0df94568a03573427e85dd0d1e1c842408643085e14043fe95d18366035cacd55cf8b6e132aae6c3c30bba0464ae687fd0f461e54187830d03ba0e4c0d991f32b3557363fe81190786504c27e868f0e4212044678013086617740d980d72b3653fc9ed83930e9e0c42addc1bf2b75572e2e0881d0321572616382c31369571e309861d0dcd4e36322938c9937183464d55c58ea202da007c00f001a03626cfc4f11b3d570eae182c905823382ae1cbd70586301a9b1c3c126c557064449195295156fe4cb82bb132956f62cf85a10b362ccaaddc1c104a54eae1e093aaa81f190c21353518c864d42996c34507fd49668f88192a2571704a078192a2271ecc16a9258a223065c08242318462444c888821d046a4cb2889c231047a089c9965111a03608a48864231a222444c10c82312659444e899821b206d444688d9113044a408280fd12b203e087411a902aa03f407c1149110a25744ac826821b227556961e08045009247f25b3d5a516cd52ae22186170a2149e693c828f051a0104a55453f8a7e4bca031c06300ca52e2adcc5dd036956de2cf859d173d56d62cf94a8ab530af4673559bab3656a2ad9c59f0b3a36caad8c3c302ea4ee68dc93b9073d56be45685e4ab5b0384072904296cf2d6c15e8b66ab570d6412d55a9ab520b0415e8bbeab5331241628bd4a27b0a7c14d913cab4f1b5427c94b2ab430b0cad055a5858e0b0c5aa55a387ba0b2aad0c4f309e233c260bc4f1182d567e2cf859d0b3637e2acec18d004215f408254118b820f4ca08559b858e0b0c1648bb8a173157403984f308b541f66e28c8527ce36b2297c5bd0a5d036e85c903501b641f2accc2bd1915565e62483b319d94d0e00a9342866705dc19981a2a80b1904a0286dea39318e48e454e980b653a403e558f8c921d6a199c333073d562eac794f0aa8f551c6af549786d6525aa5ec1d329790cce199958aab2b3f9c842815d20cd564e3a18113200d564601c9276ab1f006c00b80d88e5f1cbc2cb558d85c20e7aac5c0ff0e631cc417041338c821d6a088c13302214ea61e393a8a6e70f7c9b9548d87d65232a89d513032556263bc814485e30b3c178481187e22042ac3c047051556161d183a518cd560e1fc81b2aae30b6cab85581827e3b92991c1b9264607caabfc3a90f8955f62ea8175298e06142868105072e165a92ac66924a955ee27e8564aaf3043c897557787b20f846cb557580e603ba921c6d5248551a6167834b28d155ce30686452a2155c61b28f12aadf51c4894556d801e006c090556b815a0632a42c3eb03f60f842e38f13290a0ceaab4c3c9073d559e0ea8254aacb0a2c35095638c8a1b7a178c3ad05e24f92ab0c01d003203628e8c3ef0bae1c1438087da90570d2c194456d82160eb40b691d105da15b441551d1875a042c8e88fd48e0b175c310877b0e0a1f6a8e0d1c11111557e399850d05c155761a3936ca5ab0f8496a555b85ba0cea982c1fb07d637d22bdc57b260955660fd83eb2389555e1ea8c76aaab11ac03e55538a1e1cd2aa8c7892aa150ae167942aaaa31e5439a554f87e2035ca145527aa4e094aa15c347285555363da82df073d552e00d8011016d4d568c8893526a9471e3a185a5021e471a3e7c6eb0f9d552613180d71cf9551e1a38d94aa8b4f948e18fa4aa870d4c9bf8fd4aa831cec44c553f837e070412a553d89c24a7a178c11305e154ee0e980b1051d54e601c80b6aa6f1834386553582620442a99c2db0679548e1e783d51b2d49fe8c889351d324fcc060927ea8070954a01825aa4ff1bac15c427384e649faa8cc6610c410bbe39b82ee90db16d436889e4905721b441554fb8e160ac2a76c69504b54fee1f581fb06c253b4426893d1e764fcc3ae86eb27f553b61b083e10b8e3a640c980c1024e536673e83931e25))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7a365c06b0885155e92c85e48aa319b4310404d809a139e2ee92208463157464b411d90ca3fd40739062809b047402685570d9617743d183c10e225744a518e6303be44c4a718564823b01342ab87110d961e8c3ca87891cc607740ef83c12ba210d4118913105ee554c08e802124e6029c148423187825744731830d03be583a026c5570e2608c402686ff0dee1b2c3cd93c529de177444d87f10ffa0f0438895d10de617640bb87e509c6528c3d38e630eba208c0ef929f226246f492a838b29c616641868551030e3ad49d142318bba1b2c2ab87fd0e221c5c118804d0aae1bfc37b836b278a1e2c1af87970bba1b2c44d87f10ffa0f0438895d10e261bac3f294b92b3e4b0489882d929c6554c9d9929f079a139c89d93a3182e443a44dc7170e26120421a83c10e225744a5187fd0e2e08c4ad283c1119e49e41468867275519f6ad6942101da3fd22abc6cb0782155c3ca87a32a3e176402685dd0cfa306c367889a983701342ec86cb0aae19f43ca87a31cc6077c2ee8c1a9857240495d4c1b8782547c44dd3bd0ac919f61e087950f46547c3cf84fd086613ac39093db0b1a0b64aa845578d9601342ec867d281a4d4444d95f50ffa1e6ca1c871d25820f04ae894c32c1a53bc9de913d0aa3154460c854d183515462ab8551185544f602686cb11364d44a61960d0bb20f043fe867d0f365034afa94390e3a574496093bd29de135c27687f12b3e1f949d185bf0bbe234446b8935105216fc2ee913ca77b538c21d9482a5831d5ca49513d8f36570cb0694ef07824ef4a1b875d0f4e06d42ec8177227a01cc72e8ff5258203740c58fe8a27b4a7c1c68291013255d489e80e128de404aa1cd4c30bb25034390960d29de50e4ae1855717b60b0c6055439982e50cc14396028cfb0f0438f867d0d0e1e1c3c9871909d657442c6943929054d463cb86cb009a226c2ec940d26a21c74a2494b9ab4a10a2a24c04d0d96530c44d960d07824d4438e95d109da1e841af836b0f2e0d143f887fd0bb250343f2944929c610eca41949383be1932a41c62104ce520aa24d59f09ce512489d812727464a7c1e6910f28de42d689e829d216951be5ee813117a551262b395c311aa20dc99953518f420dac36594c30bba013444d87fd0bb2503427587210afe5834a07944926a206d2a24c4e72c054d461e082ff2a15226e2ec940d09fa10cc34784eb09021634248872128921b3c1e09351119e10bca4980491135512636783c10f2e1e2ca1c93db03865412a10d5ad21754ef616a83ed28de52e29d1cbe50586305289dd13b209a088c81553718c1a110a432c0dd01c23fa2365c5d9009a1774432871d0e2213aca06849109261b2c3fe87f10f461e5437395c70c8a0c3cb09929f036a01aca2b46cb8bba013443286cb0e22176438e84eb0922503438c96050fe21b9c3ab86450f4e584c411929e8d971c442ec871d09d6124c248940d0e3210cc21a93710d9612043ca87fd0fe21b9cae38645061e515c0da46cb8c861b9c3e386caa6e31c442ec871d09d61244a0687190fe21e8c373864309011b2e1e286cb119e004c024937128414bb61e287c890cb2194aeb507dab5e24f2758ceb10bc9219643296050d2209740eb928504b601342ee93a30f2a41f42b294e30aea4bb438b93bca5db1c8495886f70de6542283ed3a30f2a1e242a588652c0a1a44942825b2b761fc43fe84fd0ac21c84958907d09161184ae7507d8dee1bac02687e52b3e10d489892ed2872049c2829449283a178c46888d311764654298907ca893582c2df8ee307aa4f0e9e188d0a7475814432869104ba56ec94293a304b60134a2486ff2c195126b0288650d2256ec12e928527460134b0b874f2c3247cc1cd9448ac33583412d561784ba075c12d93bda77a5832b0ac2bd191958462df93d8ac170b0ca14c2c718b14ef69c983f12846574a9d1c5d902ee13f42408721119e138c37994a30b6e49543d34865abae4ef4b0287170ffa01341e188650f2a566c8f982b31dca0fc4a149423072601a4a2b830c90cb0f0c02693bd0e2e1c7c3fe96052b364e8c8f982b31dca52441f8942928461e9cb05839300d232ac0a4945700222192a1bd3d90fa62fe41eb8bd4a77b1ff42ee81b50ffa58141e196110d0e1e4c389943705b24ef2b09c38b07020c2ab08d2b12b354f169e2820f07da04ec94f560f85b244c2b06c3590aea23d2b05c5752621485e2df9216ac0b0dac3fe960506be0dac3fe804d26220accacd40b98036004405c5609842e08b481455d1837e574293cc3c124f1581e2dc87c8809b13a402656058dfe566ab00c36b2b3557fe1ea910ea70f0e4c16a9386abbb0ed46455493837e070c14553a588ae3f0a999c07302d13a5e22891528a0305dc74b44e78aba570a026c7fd0bba06cc3fe85010bba013427c86d5046352cc0da404d89ba065c06980cd0ffa140427385dd2bfe1c84a0793a50f3617740da940f032e067406980cd01ae0f04999960104620134a49947d0f2a0c24b0195dd28ad4e963fe83c106d61e5c0da9601009a51f49d2828b0386326a026c119015a0132b01d01f182e410c8a9916b08a2570ab00c1bf1d3a077464d55ff8ffa1e843c987191cc60774a4955fd808a10b2afdc3a7030557ae8219103029e4382ae8c1c3051956c62ce859b1b5556762ce859b19f5) (ReplayFast.packedGroup 6 0x96012862506253b2e252841c9d5f055478c4cd780a623620fac665264607d2491cf891f7a232633293228cef136c734414d80a61edc3da87b3037e4c8c31086230c922324669814d0f0214e433b414d829a3c8233bc65500a6053433b8f0b1e3e3c4449188ec99a7055478a4923a3ca17fa464c7b50f6623247e78f8d0f02113c29c8fb491931ed43d9845908a23e6c7c488958a721e02430d17b1ca51ebe31286728cb30c741928f0488eb11d47c484491f3d11d622684531f050c0e3258f8e83eb136c7c141f186063f5a02bc06100ae11149b3405784960904127821507220e5c430889103ea3dc47ab84751e2a015c9a3846f1f9e0cec66b943680af07d4127821510c222441258f7104823d5c23a8f150f6a1ecc32c8ec70536015c3d781f124e2193c18a95af1f9d19661278241049607d4491821510c222447b88f5708ea3c5401e87b70736164c1ce8589072216040df84e905623f247658659053a07cc44a831d24aa3f3a44acf8d1f6a19143248fcb0a2a1c84684447580b20c6c95a81f1246a3f220fac8611122092c10a85fd11da47940fa84750caa3e1c44a88c900b243b495a8eb909d23de2464cf051d5e3c444648f210f6e164c1ce85890b0206fc3349255264619143248f0b1e323c7c86484dd1e1d22567c38655112a3c1475793471e42232618e81f3053a13a478e48958caa43b495493471ef911d60fa82411e06092c7a3803d08ea01849b0447582b23d4a0fac2150bfa23b48f281f50c9e195466941f5842a218444887b50f66225423a8f8703ea407414b8315119219a4ad7c5470f01232618a824b1192233475c48c9842a21844489271119a3b4a23ac241049608542fe88ed23ca00f41c8839711920cec66984751db656bc7a58465249d56be02e93411ea64d86237807c88eb017423a843700f9334e120803d0f6e1ed40df93230c423d2c32481d91ec200d49468eda91931edc2c9839d0b1216040df8669268e208c92a93231ea611ac32286491e963d3c7ad90c91ec1225610a824110c217f447691e511221edc2c987b5073a16242c087b3037e000444a8669268e151c92a93230f02192418a88c91ea63d2c9598f6091933e1c0f9829711923b0c75e92b31da122561cb83910482092c19d839b112a334c120824b10c2224401e93611f0e3b4c18e8eb8a6c33adc0728f4f1d9711ac9274cd3872e0e44120824b0676085443088910f6e0e6c3da81bf26c20abc66995af1f0e0a7476786652646188475e864509b6473c765849d1d8156be3db87b5037e3adc14f8f5f0cca4c8c3108f4b0c8a136c8e78f5b093a3d3a669c21503e6334c75b846b01ca3d3a9b0c39707220904125833b073622569b088cc90c323ac44a82150bfa2182991c7b70f6a06fc3258620a19318b428a849d0835218612782411eae092c3db839b0b260e742c483910b0206fc4918f8d10c23f3c92a93470c46191432481d51f6a3f147e585152566106c0188497093a3a6c7d192a308d60abc763829b19e5218612782410496248c7c6840b1eae3dc410a87b70f6a0e441cb81bf0eba196c18e833b19ae188431186450c923f147e580350e4a3bbc8648fc910c248d614d84e91d8d21867ab831d0cb6018410a81f310c2229c3b5852b214e11d42378f1502b23ed2864c29d0d364c8a66bcf57063a0e6c1c8866505623f2414e8cd3086e11bc66b8fb50a5a057c78a84751ddd248e7ab8f710f6e0e6c2c987b5073a16241c88581072e06fc325846524aa18847e7833b0cca0c741588fc9053a334a471c8e31e8e3d9c32a90c891c71edc3da81bf11c618843278665219248d47ca49219fa64c9c7c848e38c8a1924471865512423d82471c8e312463f5aad6c6290c4e3e5a03fc05f048a01fa83ac24b01050ab602b822305360ab232ec27720e90bde32e866704ad03ee17b80faab4b195433b55a38cba1c4c34b42ad8caa0ab2a5fc393297d55d677184ab26d9554e08694d505e95536086887123be547aa92c12d0ad60d2ca9244218c6e1082659c30119654c5624684d091fb129401888fd262954d617590d4839f00dc0e7551f8a9a3a52989c05f262524fe49f93d8a0fb16fc83e93d89d63329435b8df69bb313cc2788dd8925316fc758442192521082a85c17f23be1782a84c12d07b244aaa82c5b3031947f61e081d123f94b5e43892d70325537e1679534a9af16fc1d483d50bca234446988dd126a465440d93d90f860ffc3ae8737068a1e9a76cc2d90d123b62976c75525d94f8e2af81aea7033e943a193e2841b0f7caed420b841a082c306938092770d8449d54a386be537a3bbc5ab0eed519e1b59466a3df0fc48f750a5844642929a8c3a726a1509e1d69426a41f033c90742df85be554aa48c7032921524e1cc80270d560e1c1484f5d8b723d72733d19f1ccd4fd603593f4a8df0f0ca2b947d062151962ae85591b41518e1ed8cd0a4b30e9c92c544982f25532a1cc63b29ad4f0e2df93c30bc550de29d86caa7ef0f541e883cf19bd4ef62ae855918314eae0e093f6a09b40ec224904ca7470ecc3e153518762577293cc3a928c549669bf8182a3874dc4216513d818e568a831d1c327cd3f7e1e98ec49d6b01a49484e63907a392c04c83c105220e4c79b4c1b818e519260bc0e101ba03947f3489b8b12164c2754865a5d20c2237bc0ed01d6)) (q (ReplayFast.packedGroup 6 0x896003808081ef001c71680f71cc2111495040f7889e112c22280071f463ed407b8225090a146a2a8c29d17a5146e78a87911f9e4c447ab832507360e4426d84dd1f920ae476382a300ea2f4a242c791000e0e6c1c88397068611ce9028e78844b14ec9ac40f7888a001c1cd8391072e3dc407b923500d63cbc29d8fcf214e19b49fa84dd1f923d5c15c8ec7044a0c741518bd280af1ed43d9866911290096988944b11e9001e1cd8391072e015c0038243047e0094222866d11ea4c8c242851b1cc2112c2278fa308e63ed228dc44511ea19b41cd8391072e114422684491cba11cc72b4485888a23d4336839b07220e5c7298f8d08ae11647c18f8908e74814a1b85390b15076e26e8ed0804b06fc00384d503b2076c0ea86490c8a19b428d848508e608fc12182150aa215b40128215000e090c11f8473090a06fc26a86490a3619b40ed81d90aa203de6698f70804b03dc0128eae81ef03dc99384db1ef1009601281551e3d180626d8fd8804b17f447691e5006a00940aa8ed5215e39ea2b6cf6b02aa3c3a2a8c5511f463eb49468ee70bfa472c01a45519e5e15b42a88f708adb00ac2a88f7b1ede4b6c9594551a51a3c6228dc51b090a11cc003823f1f063d9c336815502c23c2c7978f888a7b137475e451b800e06fc32584d58f6e1ed42a8448581da11ce003823f0486015c10a87b70b261ed42c081bf1cc2393433693230c42394c31186450c9207540ed81d90816399473685fd11da23ac8f2890f120211cc2428e6909b6395c2659265093a000c20d84d5097e194c3c48e7089ab1ec430284d50e92380c3fe83531b6513563a186af18c112fe47c91d90d7112167308e651ca6164c2c087b10dd6194434d84851cae1c84265849d1a9e380c3a1841a890b137495d8e3888e708547268e6d0bfa23b48f28e530816397486485152566395c20d80030062125c71a84db1cd21944375869b11321c9473884730c020564720447387360e4494482b4876f167ca6b43298f6e1ec483c86df050e125c71a80311e45023629e808c82e71ab4001889881ef00ac47691e51e46125c07380e11d0e4a2475c408d8f6a1ecc33583370f01001e02b821525c24d1c0038e4901ee3d2c22881731ea61e747b087911ec641cc47691e5011905ce22887b70b260e742c48581037e05cc7b192550c923d8496d85fe82e71144314802b0f6a1ec43298f73268223b476d91e505fe4accac78f60811b00d476d82ff010a061404640f780ae001c72480f701da3d3a07bc00700ae392407b8f5301ce03847418eb7097e4aac79040f78c9603b47a7847303ee02360738e82800f023402b934701ee23ac4488f871c7213a404680571cd2015c970808d042a03dc4758891256a00040039347068a3e1c71c865502e60db41b58329076e397424288ed23ca06e43c587971ce239b4313872525662264729869b1eca117c73282871cae121e0758e34890b0e6c1c887b10f6613a41588e69053a4ad467b8ce119f201641d48e4125aa065c5b443b7811a015c970934701ee23ac4488f871c72085432a8173062a1e4473892a91c8214ec9754329811a015c970934706d60ca41bfc7a31cb90ca6222839b071211342298e531cae192c82e8e331ec905ce0f9829d02e503de9a382150bfa023402b80f71ca64b849a38655042a111433986250c4e39947368e730f3a04ae72b84531cb903de9a38655042a18a4339408d811a224447593470caa4b8410a87b50f6203dc325921b0ce604ac22b85fc81ef0ca49c495ad01ed0ca60b893892b5a4d3a14cc62908a24b720b8c45f22f503dead2845708a23e0a046c053268e4b8410a808d08ae116422880f706d63e1c95a829902e20b4626d8f9482e305c47b242999f5613a4760417180960e6c1c48f3e825718943138fd71e2e3eb207bd2b5124502369709389042a014c9a392b51f0e03dc0468fd909d23b4207bc053042a4d1c46492b51f0e3e542748ebc811b014c10a92e1268e2324a8c88f101ce23b48f288f911de56b438d82991f0e195480e83d703720d143d4840b00563c8c96e80350a36144c959817101da0b0c15e808d11320b4439287390e7a1aec07b8487101204ac40f84d481ef1e64256837f115e0edc422817e811b085497093471192546401580ed11da479495980532b5a4b74289851b006a3c8c20580e7121e1c6c14c92b51f0e195480e81b9068a1814242869f0f321aac35688750e920b3c19492a902ce20cc04680f710110ca60e393470e3608549708299068a1954029901d07ae0b3c2b682bd05860e6c2c98389072216043d881bf28d20ca4093813106da322c5c58dc51636074cabe82908f3320e4402879902cd1a7e24288850d3d5466ad682152b494e263da87b10602563a90dc3010eb523260298215256a486c46480ed1f55486e991804b24354d8626e9518a68f4b84126934726c23c5279fd3891e7e0a429b0c36d049a015c73080ed01ce3e8c74d8157029e3ed477785f7257d4d1e9708365049a015c730839b072203849a38ec726c20ac2ad7c7a31f694d1e0709346aa330384763536181da13847d15347919a3b1a970c0571c5a096a91ac445104543b60b08fb49c5b06fc31f880d8f6e1ed4a8c417389d239a20b8c17102e638b40dc880c9f1f05847df4f2182ba3b6a78cc16102b63baa189d2a725c1) (q (ReplayFast.packedGroup 6 0x39c07b8e608063136c01841e5a566472c9224031800e0e6c1c8803108e6001c111823b1c9203de23592a080630a640f9800700623f4c74e938d1d46039c734403180ae001c328932711da479419480f7005600c4732865f1d3d03de194862900ae001c20f80f703d2079430686491fae00d49598ef31f720bfc2338f2f1eea3abc02740f780ae001c1c48581007a011c02180f71de60634233810d15990ca602b800727da1b040118f268533015c003839b072206fc7c88f950c8a13547a582b1053a236c5eb805308d6394a0f9c0570f6e164c1ce85890b0206fc0f98921264e191426a925511c63f6c9c490731fb107ce4758891037e07cc7e9864509aa3d7c7c384dd1d9d07ce47691e50c52015c003865103e6307c233846b01ee19143028329092e00ac20e40f7800e3ee473288930e2a03da0f9c8eb112207cc003822787360e4423941f3800e0e6c1c4871d05223d6c32f829d0e363992001c057000e1edc1cd85930f6a0e742c483910b021ec43d981bf01123e0c7168fa30a26000c7d386450dbe4f6c26a92550c9e19947a782b11f623eac111829d264e2f945eb88eb086e22445ee876703e5000e289826f1f0638b47d186290816015c00387b70b260e742c48581037e1aac1138fad05323dac0018fab0d36194485588ed11d623e435d8721047226ac40387250e763ec45f981df24a9000e28981bf0f6a1edc332862103c2077c7168fa305323dac11c82271f5a3e0c02b80070bfa23b447591e5006a3b9c00186550ca63d3c7d8806d10ee3c3c0aa93031cad000e7d68f8323ca00d47738fa30c52102c3d884990f123e7c95985150006106c6188bef0d5a550224ccf6b1f463eb47c1862908161ec47d8872509324c447a781b911b20c7440391cf0d5a301224cc391072e4a3419e42999c5a3e8c1138fad0a2609bc7c186291c5e015c00387a905323d3c988806d26de0c541978f0f1f621c9432984991f56242c760867111d6245c3b5852b0a5a429c7cf846f01c2395a24cc6530e4a18a4205869b21561da447688eb0f9a1f2c47c91e51132245c97b86bb0376000c0de876b0932128c3de88cb083d0a661138fad0a263e0c04486e903c20a647168fa30c52015c003873d11da479429e8e91055a4aac760473dab4a08a493d8e56853338b47d186550c52015c14c8ee68dd338b47d18655037218a42058057000e1edc2c987b5073a16242c081bf24aa078c3108fb11dce1994392803510863eaa113ce2d1f463e0c02b80070f6e164c3da839d0b1216043d881bf0c924de426a92550c423b9c327921b1f623d3c3148391072e3dac19d8227063a0c4c5fd93411cae11bc7cf45139f0638b47d186290112015c0038389072e06fc2898e910d823e9c29e91e511da1ba47d6864926f2079c9d084d5262e3d3c7478e568dd33e0c31484a508161cdc3748f6b0f3208e43a3873c8f331ec46148ddb0f3208f42378e568d831edc3d886c08f333e0c3d88f9f0a2a37e2374cf830c5214f48f288ed0f163ec432986708a273e0c02b800700861ba40f482e30c923eb428982ff1dce203c39286b98f163ec2289ce2d1f46001c02181e90c923eb474e8fa71f0618a42058e2f0112015c3d487b10f663dac35c873d0a961d1c6108c43185211bc2b184990946158472b8c3b186230dc2df81550a2622fc29847478e8e1e247d84747a0e61c9432988eb0e8e2f0c4c986ad100d1d1e35786b71342201a39ecfad1f061ec47cf8515184a2f1435b8c308d7308e47b5469f80be01ea335cec704463ada302c7b70f62558a2c5cfb91d3a24da2b6c0071fae3a74753455181ce3a4229ec0311d95146e0768e34890b4c0474f43259de63a7473b42a3984230643a18bea853342c401a41738c521c9433888ed23ca243c14c841f08361d1c0b98e6483c7011c8e640f79de64de47eb4089800e164c2c084cd1d3a132a02bc44500ae022407b4109853a2f8202bc0571c5a1114084917b1f19042602b844508ae1164084823b03c507e63b5869b120e24620f1d17b000e3e0c7c487951f2e078c7a5931111ea0c5426d852b0a723e547cd86510ce61c9499241e38caa136c7ca867311d62244495853c8213015c222917b1f121e54ad640f780ae11144304057837e1ed43db80570c42193c26a80f70892114431484450112395c72484dd1c72088c9538f8681e339a4724839b07220ac411185508113001c950405781ee11242268451088a001c02792a11cad013e32486450c52102c1c8839709ba0224027806b00da01847208e491cba39947368e390caa136c734869b054603c473887910672015a078c1b90e4a0c94305933903f1022630684dd0c921914314840b0822164c1c485810886136c078803d008e010c0f18e5d1cca39b471c8e691c7a063471a84d3286e14e4328869b0a3a12940448e411ce22c9c6a58a6900aa1c94084860a81e3183422184db09ba192432286290822001c1cd8593071216241c88581037e089472e8e651cda38e473494370a72194434d8e41034639c402a8725090a025c26980f109fe06bc64d829103c9121630684dd088650dc1c88589034606fc24284ff000e0e241cb858f037e06cc0d78185020a008405381e506d24e0a242c5f70a064f8c1cb858f030a02a496340f19c72102c1cd85931c6a025c01884a50112008453980f127b9) (ReplayFast.packedGroup 6 0x1c944818899101218b4016812497870b549ca4b278b423b8c25581f2935748dc469474787461d1a4d0c7791085264ea08829f278507ce1d381f292571b7c147492187c624821adc35b244d248e1f291c48a7b16fc29e492186b64542487c3e11d89241e2cf93a291fb102412e467b8cf608ac1178217226514560008f331e5a14547a148f1902a1f12477c00104ee021a457c39b115d238eb04808691b71694283810f270123661168217045e40b2465d10d0442406a464c3db221d144e2ac8512917f18a401b822f221522e636f911c915f000414648958fea06ca449c10d0eed060e1d8827903052216000839b07120a32430c15b2189217e7ef919328a5210e1b294009083154ca8448398bba20ce3f481b290570bd408692f48f97154c3e58fde9043154c097912a903f12ac1ff480f8d2601f2402c10f2a491f368ef94268f9747c42f047998262554a3b4d3e51172148a3a4c16b106e222c1ff474786a60ffa39ec12103191c6e3ae91508e2b1b4c88e46e98796063233ac3b90ce91b963aa83c506191b0616a83ef29491aee7358fd08cef46bc0c0467585aa0d6c186466b875252c2334c3e30671197e1b581d1061d19268ef8566832303040c8460587be4f0a2f6c3d52bb5162e469856da32a3e922abc3ef294514f627885e48a270434a8541eb849e07aa25ec2cf2759128e1f2925e893309d48454487a5a21482242c9130e91108601b842088e717041ec855688d717b42cb441d85aa0f049e9441b8b8649321ced0631ea90ca64698566864b06ec0de88208607234c41e8f2a86030b541ad8f3685ff0b3c41542998ae6179211ec0a1108108963f481b483eb20fc45b852083e70f541ff41e78e6e041ca2f41db8ca61134314922283631a8435282b482e7043c0858ad082e32fbc0868ac6821356ec4ce402f893e00ba07bc4bd0c82109a078c6a12a6e1b7a044c037083d001e13b822b24a1000e02580011df24d5a000c0010c96000c04480f11f3e001c7b5925702c2395a003c089000603c47cf80070002487c991864b1ed20c040f18fad1dce233c28c93a91c5a1994850834507121ec41b4835f185e385c5988dbb1b160afc1da936d23823422078c17100010226000935b00061e547d687a30002001c90f8389072e1cdc181830c81030ed48d88e8a800703dc0014057844608e47a3400381da001c0018e651d3a121a01ace71063a03c2018c17d0361000e27680012646192c00381bf0d5603b471680f71cc20e6c1c884d50cca39243908e690562088c0844001800203b400140019c5a000c00381bf006200d40008e651ca63a7432281f31c6a135432881e71c910006030800103b607cc02b8e9f000e4c0202bc00103b602040f98fb9037e1ed43db8fd30cca18843248fd70a2a18a400184ed0112127c42f91e511da015c338865502e63d6a0f9c003000e1edc3da81bf1d3a191426a86210c9e19947518f5f03cf088c83841db8f6e1ed40df8f911f2a19140dcc6650c410006001800700023e4474e80eb1d190006328800300ae001c31480810ce223b48f2885f0372224c000856d26f20c920dcc0070b2616242c0858f0b15000602b8651000618a433888ed23ca217c0308007037e4acc00084851d3a191426a86e51d050206030803d000e020201ac031000613b40448057000e1edc1cd87b5072206fc7e28f8d1cc23a743228e9b09aa188424f8f570cca3f24158829d19e211bc21b8fb519fa153c67d4031800e00d40184173800e39e437f8df6829b43248f288ed246502062378080806300c400180071cc239a4729814d1c9242942748e38829b242c0728e388063000c07b8e53093a102c73086510c4a1bac35584ed0112015c003839b07221ec41cb858f03e623f43908d011c6a309c70180310562010c674806726de4b7c7339389020a39c473682ff02e61d0c6a740f7800e00d601e927a8063309c375839b07220ad473c8d01053e19aa001c003006200d471680f71cc100d6716803126c2000a018c035006207d47ca4031806a000c01880f70ced00c601a80030062015c003814d2712136c7ec802b081618943d887b303b63d7c0dc86550452014c747871511da23ac7de91e51122119c3c88f23203a30846118fdb0d5a462a0edd311062a0cbc7ed86530e4a19c438a88eb1f7a245c233876b0a5623d20a6c035000600c431281e709b6119c3378057000e0e441cb8f79047a076c797802506723c747af8bfb063e05320f3c0350006136c7de81611ef1076e33686691ebe335c7ed4035800600d407bc03d00c211ac112403580061944018862500ae001c1cd8391006a394c11d867511d6224402784731e95013e14e871a806b000c32880310c4a1aac02b800711fa03dc0ed8e35196639b4858840b0ca2015c00380351c7a078c0278515256605cc0008e7111ca478c724404f9cba119c02741db80ae189447e86510d56001c11d932711da47940f38cb301c2076c02b802b1e46125c38a803505321374756429980ae001c3d882ff0546119c9558ec283cf015c003839b07120a440f38ea7006a39dc17f939681ef015c3378ce9264e23ac48080030ca200c434d800701ee1bc40f9c297053a39e472440f7800e015c0018031264e038447589010ca21a6c1cd83910de21374902829d1cf23ada018c0071c5a00c47e28e9d1d36)))) (q (q (ReplayFast.packedGroup 6 0x14a236cdf1164a3524aa28de486ff0dfc9278013101a1a34041437f8f3e1e1c1bf43b78cc60924a68437f8b1e16242a4912684eb08ac10b8f4683931a0c985408d80020e241cb807f8f260c2a029c04f00020e241cb8f7100a601fc12a805f06fe0edc18492ff1dde000479c822b0736164c1c485890b021ec43d9858f1d360a2c8ed8275039231ac6368ad910ae057c0a8810d0b5a244c7da8f150bf202346338fcf0b7e178c4699195112e18d441243b780a6000403f936b04a90dfe029800100fe095402f8f391ee20b949878eee80ff020c029c0011e723dc41158389072e398412e8029076e0c2c7e582e7230e2fac428889100a601fc7c6844b044e3e8a03fc0011e7205345dd827704ea0dfa029ce6100023ce47b8822b1eae014c938807f1f9d0ede7308f710f2a43b203fcf711046334a027c04f0f4201fc1db8e6109ba3b1c61880dd1d350edead780e71d36057420485fb257e3bba1bfce9b25de3f12027c46d0a36145c03f87970f161e8c1bf83b708b23f047a984db0ca63ef4953804e876f11b400087a10a3601bc12b851700fe1ec43d98c2118461e8c1db451b88da01fc3d083890b02136c28d8061186210242fd81b500fa00ec0c6451b87360e44158851700020e2472482571cd20a745f0871d051a0cbc5dc4517800208bc1118f2488db01fc236839b072248141b2835888db089c03f43b789da10242fd8c1d076e301a1bfc0010c56189c7a1412b8256115c22c8f9e81130a7c0ed8eb680ff01fc04492bd00c2022217bc22f042e3d5a0edc5930b1216042c7829b2885022603f87a103b6022417b832f8002391413b8e6485ef1e8403f81db011203b4156c8ef1f4d02260008089055a021c72b822f0c5600a4458885311da19cc32986b8855b02240ed814d055a039471c87a309d2465c72e42ad800216242c7845704762f0464982570e4201b447a866d0dfe47e43d1832f065a15220f2c00103ca30ec79e41e584ee09d474f41db829a00043db87b50f62190c97786e10dce1c449d582570112076c2a88e5683b70e6c1c882b103ca088c0ed41e5800239247928f5f274a3a0a0edc00103b6079472280e71cfd079613a851a83b72f045dc8457053a39a2044c0891f450536000839b07120a2c97788ae80ff1e8403f8fa3029a02241cd8389000218ba0a6c7a100fe3e347d18cf90f4201fc0a687a300023ce41168e61042a085c7ab93131dde017c7c68fb50a2e324413a92ff1d3505363d0807f1f1a3e8c0008f39005e3a6c618808981da398203fc14d00021edc3d8807f010e3e0c01b822f01123eac32882ad05ee22fc24b86e70c823eb40f281da855b0004043822f1f0600dc1cd838904de0a2c458885311da4c9c2288c311cad02267c18001010e1edc3d887110112395c22882ad04de183c65184971f5a3ea48f288ed20e61ae2156c4510e22000404380370f6e1ec423688b1092e216436f92130c823eb42ff81db8f463e7a044cc3100020e6c2c983890b021ec40ed407f829a00041cd8593071216043d882ad011201fc3888c3103b7133478d407f889200040ed8f41045e0dfc01c807f00fa3d7c02d90a51d9d076e00087230f2208541118f2526264cec76b8f4503b629723c8c651089218a400087970f46145460c920b048a239479247238ca211243db87b1045e00bc45f9369092e23b44298ecd04de1b9c3208723241a226a391c0370b2616242c0858f1d4e07943d1893686ff00047a0802f1d4502263d0814d055a112431480010f6a1ec43c880ed1c8a08bc1bf8e690e221c8c6f68e6d01123eea1bfc0011c8a08bc01b87b70f62194499388bf11da125c4298ecd04de1b9c3208e6d03ca0dfa3c8c00104ae1e440768e488f2311241cd83910446307c38882b117ae0a740768e68855b000479682ad04ea3a3461880ed1ca50ab60008f2d045e0ab47298457005222c4318c8531f750ab61cd838900020ab4317cc3105150ab60008f2d045e0ab472982f707360e446498bc10e2209147ca8f4b05620a7462542ad80023cb422b8029192622c438888531f2a23b43289368829b1e84000814d055a1e5c32642ad9f1a0ab417bc7a308e90ab67c680011e5a08bc7c882770c623e0c2c0859309960e6c1c4828d0f6e1ed46478c93137e2f0425087210c420bdc746926725463d2c1568ebc829b16042c984cb0f420004659862f0f2e19343c889c3029a021c4778037045e50f4458414d938600042248cd71e86053452ec7a31e65270e000839b07120a343db87b51e723e8c13b849d193a270c0dc87208f2316042c984cb00020e6c1c4828d0f6e1ed432786210f223ce47d18277093a270a3c8c1c10ca619543c88f4f093a29723c8c44908ea1e447d84cf9888e56ba66bc62f006e09dc9af4cb380023e9c79e8fc5045e11243cb8fc500021edc3da864d1fae32cc32786550c4207047ad4cb380023cf401b81e50f463ee261dc2791cfd30de10b822d1c91022601b91e510a602243a181cc9863018497f4c258c8e1352602c03b2519217e1a9885e82ff04340bf4bef85220a34047920682e70e4c1c2830882e305cc0b8469dabaa1a7244cc6451eed20261c781228e531ca4aad449f893e2024842849d2101202625084a522a5127e8b6908b093e457a34ecdb90a9e3702092c559195100b632b85770d3a148428f86f101e6) (q (ReplayFast.packedGroup 6 0x3da0e4c5f9183905362cf85bf11e100be02092ac805716949c04025800e013c0128052805300fc21440258cda23d40368397072250dc0128539067a0d64a1b8ee50cde00042c985890b02163c2af825d261e01f401c91db035d001e015804f0052070426a864700a619bc3d3804f005600a40e084d50c8e00041cb83890616190c47a802f000e16243d887b30b1e1d74411814d1a8e35243bc83591dca44745b88c5f1eb23c0449380c127ce350494e8d44829b208c0e084d50c8e01b41748049029a072478f82e71e0907260ac815700fa39320a6c0010bfe3ca2046c0f9259d00be02980011e66013c7b78e310056001c01481c10cde0e243d487b10f660e5c26a88f50c86191c7dc830b1f7e15446a48d470f7a1e9c3bc875d10460d646918f111dca44741ed831716e2317c1398f3a8057001c01481c100a6013c000802b1e663dbc7c4823309aa3eec0008f33006e3dbc119862b10a63b340e685510c8209dc7dc402b800e00a4029804f005e000479482391e5a01b40e084d50bfa23b447591e512020234011802b00fa3912046c0011e5a188c20f85150c823cf4932808709b613747a08eb30ca23e02017c029000e014c027808d1ece05340178f6703e207dc7bc81c91f863a1a0fbcf6700020e6c2c983890b021c5c3888f6b1eea0a342658277093a323a0e4c22f1ef20724328871d19ae3dd20f8c22f0f6e1ecca7e8cf51ef20a7c3288fc31d724834743402f845e0e6c1c892051ed600bc74381c909d2039475c41c99ef2226c328920c829b19bc0008e4d04ba089c0768f6a811b00a447a80070382014c337804f00021edc2c483910f621ecc2c78233011a09749888e791842308ca16877916961e9c7ac8cab124e03de5f58fa51831023602982330052070426a8623000e19bc027808d01ee00dc0a68631039905360298233000e013c01481c109aa19bc04680f711ea0b8c0a687a71046056478f414d8466460c32085890b1e1e0c2a48c051de63bec3298cd681ef00041cd83891f2e19041978277051a324c3ab87fd18be0d4c63f408d8e6e4e2c3d3882302b23c2a003c0290382014c337804f00020e6c1c48391072e001c39b830b011a03dc23a84d509ba193438e814d089a3cb41688ebd05ce481414f8cca829b11d426d808d000e189c0008f331f123ef411980370ca250f48c340f7809e014c014808d000e1cdc000839707120c2c0e0866f0f621ecc07b8f330aa213543218fb9029a09dc6358c6d18d21e9c3dd87fd0ff61d7462e8c6707f6576a07bc45308b2001c39b8001072e0e2418581c10cde135447a864301ee07c415680871f5607240a687a718d21de437f835883e301b426d92bd1cd103de0e084d50c8601b422c80f7257a399207bc65108a6116404680010d3603dc0958e4509ba08cc71c87af185623aa07bc6eb0382135432180070e6e00041cb8389061619bc0fb814d055a021c39081c918d102367b7831b089a018495e8f66800f07040038f6f1ef6113426a86471ecd001e07b808d0382001c229844d05ca0a8c0f884d5065f191c3208f9083e33eb40f88f9685cb113422981c109aa0b4432386011f590b4616884748547001c22980f7011a070426a81f71f5a191c23a41f78736194402f839109ba089c90282152c1a1ebc47688f903ee18943558f4d092e4bdc97f81e483ef13fc9104007838200047998fbf0c5607dc23a8f8909aa136c01b84dd0c823ef47618fb90ca21a6c95d890310a6001a0fbc0011e6608cc31581c10f6e1ed432391990c423bac327943d1e6103de0e0845908a23efc6128f88811b070472e8e6d089a3094729402980a619bc027800107360e241cb80570c5e0964151812b011a0c6c014832f1c8a3974736844d1ca6191c8cc80f703ee0c2471e8e651c6a0a4c172432f80020e6c2c983890b1216041cb858f08b211447998fbf1f12191c8cc80f703ee0c247758fb9052624dc172c2e504f62eea18dcf6f08b23932046ce4908b23d4a014c001072e0e2439b830b0cde096402b839100523914173832f10460ce4720831b17cd00a6000839707121cdc185805708b23ccc0148551230e023442888231122247c78842a380a619bc02780010c5e096402b83890f620e5c331830b05463dec7c78e6c8cc7013c02980570cde000431782590f6230841c883970e6e1e0c19d8bfb0d721fec3fe8c1d180e167c1d4866329511ae6029866f009e0004317825900ae307a331c933103652c2317c04f0002014c33791fa8bff056477f41c98aa2114c0e445519ede0b9c7df431f863e3c0a046c39707220cec7b78f53011a3f021bfcd6318d21adc6a7432f9ce200047228e4d07220e5c724833b011b0864462405380a60dfc3cf808c83933dac1738fac811b1ed4027808d0f2600043db839b07120724317863d0c720a3400087b10bfe0cbc2a886631e663d0c796844f054515463d88f7b0aa20a8a331c66304ee3ee47c88fd7089e4e3a331cbc117760b9c7cb844f1f7d0cbe2ff80011c9a3914197931b1cd917fe00085ff1c9a08ac722462f8f6a1edc0e4800107360e241c895a3101a070430c919f0d2e1c643fe828d0c5e09d42ff8e448c5f56fc08445ff800208b411b8f28839356ec0e445519ede3d9c2278e4c8a370d3c96a42e98002146c7948f4305d23b5a28dcef705ce0bac76f437f86fe) (ReplayFast.packedGroup 6 0xa1ca44463187ca0ee4067806508c646948d08263231a39aca8687c900860a542dc8630819f01941f2846323420ee48dc8263019e193e8c681df00863b62318d277002a54c2067c06507ca098c1dc8463019e02ac05886252771033e2558065050e0c3c32080cf07ca118c8d0826328c21b7c30a86a1270e399ca6d87930f35033e400809e80cb118c8d283e52342098c1dc91ad05160774032947d019e54c2032c3b904c60a2c1f28463250e19149ba91b90d124a0403289228957098c23183b907ca12aca2a9493073d1896033806d055d12ae1f284630082518495b42398956189411c823720411896255911b0476406a255c22b0eb1118e1dc83970f620e6c3db8001000e0c2c18484ab115e0a2c320818500a21ff43ca87930dbe189426184628bd725046fa896689570ee41cb800106120c2c3db839b0f6a0f94255802f056a0abc3ab926689570e5c1dc800106161cdc18487b70f620f943fe879319461d5c0f286250bd6046408b8631038212aa318c39b0c624cac15746318f6e1ed41cd926726560ad2312c0010f6e1ed412a953f153917ae08387b10bd64b0c67445eb979a517c5614551856a467ca1d44ab8cf62652231d2c30901005600a800d016d0c6ea6a8870862f3a140c943138b56028492c42e58f56169443d40c589561d1a016c0c5062635c451782c3058e0b2466d8c7918060f1c172802d062606ca172c2630516074c90780d707e20ad420b9449063503160168313018a06ca139c4f30acd03160c28189005a364c1898d7102ea28bc0628199032e09cc16182c70592336c63c8c0304c647b49d480a7015a0abc3758d83284a07f42ce81492bfe03fc93e8d9a84e706140168d93062635c42788d832752118a062c3131ae23b9429c402d805a1fcc6cc402d862635c40d38b7f07a600b46958747111246547d28d8a805b362c2d283131ae20c5c0d385ef0f562dfc1e9816f146228b417287e71b360b0c2e385511d32064c06280c3087a10c46bc855b0bd6221c44489351eb209cc45488b51e764fcc2828d8310f613bc209802c8bd735e403981a716fe0c4c6b882c319b60ea418b8a2f28a60b1c0a88c79082a098ca7f945700fa40022a8c3a9109246448ca88870f861f14a2982c70e6e1aac1ab8c791ca2300a29cc2c319b50b965bf82e51b210c5e2d983131ae205d42a5855f0ac636446c58d790a0e01cc0d385eb16fe05bc7ef85c5025e21244259195106e4ccc0b2834506a6041c3f98d2b1b320f0c3d585a510f6120ca28830d0e6e52a2189c1a516fe05d451781ab0806364c1898c79057a336c3f48d9b07c2154431288d123224d54762839b1b220c5c2e88d8304d210f42db848b1b16165c29c850d1a56504c010431386261fa46cd43138356364c0d28b7f0fea36642cf831307c24f0c16586eb0182031c9408cda8aa30f842798d790aa23b142188d908aa317048c888d1086236442a8862f8aa6178a313c5bd04ed189618985668c2f143409b85488037006c00b95d28c03154c74a45ff8b82306a2fec48b079616e436e829501664a4c77a91d68b131b7491545518b36362a29cc5bf0b3615642f188d311ba20f440d93e5161a14e45bf81a5093a35c229cc5590a2a36641f087470fea35c228ac5bf0b3620547d244cba5a2148a24ec3d50e8d105e13182af236e2264145441584c6029c06793ee862f16fc2ce84f10bca234c45488d1126a464424b85dd0f5a28c4516849d16fe05bc1f081931d324fcc79d80c3018a0c5c09480c10dd6195c63c956f014610c42418d7910fa12a42568417082a1c9c35893dc893b16fc2ce84f10bca234c41e849d034a2c3224ec0a102fe362a23ac3a70cee07ca231c2c718f1107e8c885e687f7118c3d3432f87aa0c7e1d185ad2a850c6e010932b12110c5e74c9373274e4fca189c5591b150b9609785c50ffe35c47ef8d8b1096141c2a782d1902e14c2156d37f05e9044e2d381130ed10a161408285073d0a8e30a835f05aa185c306921c83731a840dc42778b36178a139c5c703ed08ce41d8927044f392c74580990d56391a0fbc3e1232224d474c87d501821bac78441f18a0e16f429841eb872e1ec41c4800106121d6a0e4c5d709221c0427541a1808a014421786470f9103de1af922680af01a40d0833523e9014e32986270ce5013e01e81ea806b196418f8f46804b00047be8f4505ce3f72003c0070f12072407b804f00a60094337800104aa07c40fb80830caa015c00084e9006a115c7b580871f6218ac1894035800219bc12a839707220cec01a8e4c83ef3d3c22b80831c9107c626e81c9809e014c0128057000e152c337800107360e241c887b10f660e5c3c4879506760c2c12a82af03e207dc0e48eb90bf20a6c5f28be317be2f445e98bd50b3e0ebcaba41c980020e5c1c4830b03922f9c1a98bf883ef0e6c1c882af00020e5c1c4830b0a961ec43d98f471e4a3d8475b82e70bf22fa45fa8bf717a22fc41ea829f0b3e4f0a0f8c39b07220abc000866f04aa0e5c1c4830b0676015c3fe8c0303e23d1c7928f6105ce2fca0f8c001072e0e2418581c91d720a6c5f041c980020c747a28fdd1da60b9c14d8bd081ef0094029866f009e000412a804f00a6009402b800703921ecc0278053004a015c61187b11842001c2a5800107120e5c2cf85bf0bc6234c8ca87950616))) (q (ReplayFast.packedGroup 6 0x1e4618581e706111da697987598862001a380c887232224d426146e992c20fe43fd81b48dc3240c3784659868e18961d492d30f85187e4128379238d18662e0856a8a2f46741ff436782ee0d9a156c3a70559130e74c89cb27e51016093853087130fb40e081c5027e3bc21a4c59f0bc5067e2df87d4816b02d4012861d0c32184c0e08013003206fc1b5811b036a06cc1c489bd0692101452a8659079616e43f887dd0f42067c0ce83f10f921b8c386825709165554275440586d627ec1b28a1b059e0d148e38a4086930dac309861f0eb619641f88348871302d4012836b023606cc0da840509860e2432c44c38c26187c3ad4405816a0dac1b284c30e0210141e782c7138a20944e944c38a2e02d4012836b023606cc0da861d0c32184c32c83cb0b721fc43ee819f033a0fc43e4818d0e1a1b8c25d84c309d5145e05a836b0026007c09042fd833a0bf2203c55904ed101616389ba87130fc4ae44381878654121b3c7b307ea46e21a4c2bd13c10bde3ac879084eb0fcc0f2c1c103864e6205ad5bb2a7e0094009801900fa1a4c01a408d8702063203fc5b90dd100d62028a4e804b00d401283e50c4a265c15e8994806b0db419c4025881201fc05a87fd004a0bdca9f89ac804b187430987b10dc2001c0e08013038a1e4c3c38695067609d40f282c51332266c1748025011a00d213ac1c1037e26dc4ca89bb069209d4794407f816a0e240e281bf06ce0da403f4367816a0bdc1b387fd13590d9e1b3953e85ef07040df851705ee3ce205ac4070386071405a839e8e2f088c81046f78b5a20647454677901e54fa05ac013003200740ba80b5024519a60e181c507765744afb839e8cab1b741e495d086370d8c18d464f8dbe0a4a25ec3bb0026070c0df801d28f65742202c2c7139d0c6e0e08019003e07141f186550635100616489af0e2e2aa2113c83d232a089a178c17d035908660c781ac8237007c00982f10356046c0e08019037e12f4501875908020ce44cc807b00e23ff47fc82191ff51006009801908020db4202899900f619da25ec01f00260bc40d5811b0fe60064327834508020db4202836300f619a40858677135e268c25e899a8cef07040e181c5037e51341cf8c371dad19a6009801900f6184c30f875b003e046c4ab896512861d643a188be8c9f184c30f87f30eb6007c009811b00320ce403d864f12ae250c3ac86688c9f004c00c833900f6042c33489af1346042c009801900f6193c3a195930ac643640b090e88cd307040df83551196085c867464f8026006403d89a3133e01ccac943398382004c00c81bf2a4e54fa18dc1c1038a19a2178c2f114060bc43f9831b0672069c3f38a8b12ae0cbc547433986360d4c1d182f112fa07040e187e728a62a3c44382c325aa27a444c8a2085ff1d9c17f431b94820bc63f986130382004c00f861f038a1d6c09087bb0f5206b437b82f107da1f9c3de831b0b4a0ce44a48a07142a53342e1883b08ea24d41a293ff27b10ce6009801906a61d0c86c876906ca01ec45f8942863707040e28a110c9e259454b83ad0a9e554c415812700e20ce41b289ae85e31fcc3dd87a9035a1bdc309861f0eb622bc1788a110c9e25945198a97075a153c3cc42f1803e00640a480130242169418d8743218e0bc44a6813112b50bc6a6682f1107e289445b912e863725244fc8a070cee153c098831a915f1fcc3dd87a9035a1bdc45788c507521d0c4a489f9299a19dc9ce48c58fe61eec3d481ad0dee193c4b294cd107e20dc393843114c922be4578a1112ca0bc451948af915e517c4a448af90b2517c4a6485986a6205616791c68def27ec4a88a550dee169c3a1883f116e44bc52287bd143619dc25e47bd838207141f6813f0ef20d0a3d4c7bb0026007c09086130c3e1fcc3ad8019034e1ea442c8a5512ee1d0c3de8815218e05142af877921d2156c51d88af00f6267445fc071200d22be1b2889b8d2a1e9a40ac1c100260064093812f148a157c98690e906ca055c40a47bd92ee006400f81430f7a286a42cc8591316226c3f38ab091370f4c1a983a30382070c3a392d50586221c51989f311330fac93f485990b21f9c4c7889187aa209242cc3d3104b1ac47d2481580f6401a3dec12d218d1ea60d387f30f511eee3f98759021e069c3d4c9fb12de28442d287e7142a0b0c4ed8701075207041e395d11bea1aac1f587c51dd227e23c8c9570216280a3b4c1c121a206fc866835321b20d9410b89af065e26c23acc10d021e2522393c07329891c8e1e4828a8e2f1a44a9f46f78dee2542380c2c7136d1bde9f28a408d730eb4aa146b19266206c3a3467786960d3c4fd46638026007c0e281bf29d519660ba87b1079646e232ad5890675193e508835314a9189616281c103860b2416089bd136a273c1f2939885e30d1c17844ab83a6094a231c1fb244d0e3e60b86f71fe6039c83040cf81460284575406580ca524c1f2826307720e5425583090c4a0e3a032c46307ca098c1dc91b923420194067864e8ca7167c59e415b8ca6404487b815b2185194e3298fff02aa4352329c151029e40ca067c3e5077212ac0328287061e098c9ba864108c6033c2ee86310ca6518473380ad01ae491a329c287061e19043e391b928c21a8438885910dbe50ec05981ae8c630ad47bb82ae819f019425580cf0c62) (q (ReplayFast.packedGroup 6 0x445410e913f0436415210ec235043a40ba374c3c122251b068c88935266a4f2479d46bf87e20422349c1d5223919de3478006866b03440658021064255c2198c25b007a09520dfc33506620e7a02ac1bf004209a49399307041d002e0798055001519a63b782dd0679198e1e596068cab0044006814886570cb419581048c6f2afc7d28aba8c3b0f541ab8c7687130e24a1345e7874e221c4449191107a179c0a981808c2f435c0a790348c270fac1c982dd0c610bde1af82f683d71ed40f541f18a9a07c2142c001050917ae1d1885e82ff169c0bf44d5871652fa25ec34b29bd11ce32887ae84eb242c13a4401800242fa1fec70f23910fde01d923887d3175430b401b8022006a1adc3e306b50f661af86c0839f18dc0e74025871a00921ebc02d1619013e31f804e8383070426a43bf8d924b9a1cac0011e710d9e0c584c101750ce6056941486374d0c35f42f787d632aa14ec5d127750a26a0794b884eb199c9e241e5a262520a0edc39528a107161d1942a83870fbc382411b8c7255ca06cc35f2941022631c9438806b0f64a3440258736510200fc4f3183d007613192428033207c2f14013804a00d400987bb077657440e181bf05160224059801d0032069418d40198c3a184c36f86ab004e03640e08019003e06ac0d281432ac2071408d8a37143e28a41ef81da8237187430986df03820f5c0f2811b12f6263c0ed898283cb187430986df03822ac453b8aa103b716740f2411b8d5604b41eb82750b3e17040c98849232a046c0ed8a0084eb070455280c725920a7484c41db875e1f120e2c9f313ce277c39189eb12da16a408dc4f108e500761dd81c3037e0a2c04480b3038a06fc00e836910c903660e181c50f660fa41cf4089811212f45544089838606fc1dd828b013257443558e43097a2582009c025038606fc00995d1231a0f241e387a905ee29541fe8950802700d4012808901b20f3432a81bf0d56070400980190da61b5416189f313ce0ea42d487c5059224cc4cb881b07fe0d1433b825281b3036432a41098f6255a206cc6ab0da61b5406c82c313cd036601381c3038a03641cf83c70cc503663d98007077e0b0c4f983a90b520b243e2899712661a4c40d932d2a7d02263558027006a009430e86130382004c00c81bf13c2046c04c82890f762954721810912a228fc36f82c1133a0ce403e84450d2609d48dc87b314b20364375829d0dde02247928f57241a51147a540d9838203643888f5e81b3278400c801d0e221c740ed8fab01b213c40d38a4884eb2784160899d0026006419c807d0d2654fc40c827506ce1fac0d94275879a2784160899d0b52070452c81e51492069c1b283f683cb13c4887829d053e1c74859411b8d5600940e181bf05160f241e383c114aa254437b89fa821302640598e4312a100d608d8025038606fc084817d006a079452a8275108a24cc74586ab231a27ec1fed545148109d62d681c3037e392c7ea8099235627ea0f2d54f1d4900d63d88669006904263dd80250382070c0df810907ca248c33483bb09461ecc442828b0c3a184c0e086ff01ae1b7c05985ea8213046c012861d0c26070400981c3003206fc4a883c72ba20a2c05986df04ea296408481e5133a0ce403e8711056255641f88a1b12ee539c2188a44867307040df871904ad07960e0801300320854038807b03ca1e8446c41e5838206fc80c87190e2d04260f280130032042410a807b113107960e08013003206fc1a28109042a087c115823700f64062084c0130032042433b899c823700940e181bf03ca0d141fe87150f761ba41e395d105161aac05984010236249c30e86130dbe09d41a28357069e0ce44d8899b291a1f044b54401868a100238ac1e5068a0fe400981c3037e00740be80350e2a0f048c6879905163aac554471587f20d4c3d44035837e0f2438a803483cb07940be83f90cc7198c0da41e58c3a184c0e181bf0f761ba41e395d1051602cc36f81e50c3a184c3dd86e9078e57440e181bf051602cc36f82750d5607041f583f111ca23141d483a314220b24a3389ae91cb262c4bd89730cd616a493c888891970fcc1cf48c58382514c380888914f62ac48ca88bf8b5255fa3e0c1c323e5046e0098019003e07140df801d0f8255fc39b859f0b520c2c08d8a6e8e031c04a294111859e0442457c5ab24b122660e081bf042f232c10b822d204d20961e487148cd30f9433447bb8fe61ec401283c90f7646e43348f488f77100c3dd83f1104a19545274825804a0f2436995d09033006400e819d01b11ef6026809e8f771fcc0d940b5875a23fa012c0b5004a578416482c513791c8e4b6812d13bd195616189ee877f0f541e889f4806b004c00e83bf006a195405b43bf838606fc1df872300690efe0e181bf077e0a2c01247a985ee27ea1c4c83d11a6180217bc6e9074e1ea42d082f7151628449f2883d11a6547c54b83892a850bde3dd8a0305ee17a4aa6883d140e2224469866b080e27e42e087bd12dd203e27492fa8f7755142d082f70bd21ae441e83d3079e234c4be8a210c021ef453f47a98cc61ba45508a0b2a8a2a0a331c11b0f52198c1e083f90ff600d23d4c6e90fce1fec3d4438987a60f541e7898b15620e2451947a9955a0d141ea82ad150d1e661e087988227141c089446386ba118a3ccc1c5037e) (ReplayFast.packedGroup 6 0x103c46888d3117622d429888c3829e148244fc46108ca396243fc06126e2495a427c59b0b861eb4207840d2691116e002840b1d2621fc74442e58fd2254a0cac11f000a102c207819512be16f42cd862711a2234c45d88b50a62148428f8131020e043c39b894f129619d40da4195832a0b9422d8991000a2a9c2de85a5081e0a244278627142e1d7446888bb0a62049c0988a3907da0d7c8a8445b8b4a0014207845b130a16f4144862712e2234445d8531024e04c41ec897490ff11842b2484f881e14bc8f0862688b706942d282890816103c22d8521116a234c3138005095f1f7c506445b8b4a0a243d58005081e103425789fd141a0ea42de82772692234446e837b1176206c22d44af8fbe16f425782768fbf001404f44af881e103446888dd117621f440d853106f60dd4093813102a20ffc1ec8a1c85cb0014205840f15462acc2de859b04ee234446988bb116a14c429081270262043c51a83d914250656205840f081a16e41e581950b7a166c3ee899105ca148428f81070e6e063433181a501321aac52d827711a622a42578a7d052a0b1c4eb42e5916a494a0cac005154e1f7c54f411f800a103c206816f023e1714097895105ca230c40b884f032a064c1be887f0b362a9c52587e315452276207840d0f5a170c43e482f887a01f2002c7ff000a25722bcc40f1211116e298815107fd00163fd800483ef122c2d781770b963b9406b8f090e121b2c2a08009800e165a002c00514c600240d3845a80131f9c55783d5001229d43f98aab07520fe44c481ad0b8e146c1618175146227c40fb8887058e1d1c4e880d9141d00263f3800888b72a242ad8962847b202c9bb95048013002422d823c8513102c2078fa50e86497211ec5f9092e0014205840f081a069c2bc85a312c208f4277807312ce227c45488b5094e12a428f85210d56028c39b8107021e251c4a58c3d0512020c81d445b800a116c0048579800a297c0d3823d12b10026004882f000a116e2ad87fb14c5002600483d50f5a1fec54489890b8e102c2d1840f081a05bc43e88b30a4222740028a630af2053c277845a92ef01cc821423d89de08f24b3c40b00e6116a4b1c96712c525ce2148427001a4dc24b7c0730e91259e06f8a8892c3037c4aa411f8b8a254408f8fde800b1fcc00287fb155507d616389c681bf102c20785a7021a07d4a66400581be25bc3fd8961000a2a244c483d52a8a283c4b382ad069e2a541a2896b146125be3f3800892d70b54a4f40df800a037c0d387fb1311259e2a789649213242445e853092cb16b4205840f021a07d479549618ffe25763fd8a50922f1fe4557423d88161034a4385ab047906562e383e11d8a153c0ca40058fe60012172c5c502de103c206854f05ca25822bcc16f081e10342bc884f0325001600287e71566171c2188a990ffe295c7ef884b102e25442a78a8c832b212c40b8950800b1f9c00285c700131fec55740058ffe1f9c4b380050012037e3fd8962801300240b780df081a103c172882e81bf0f4c2b18849111206540c9896d02b206142fd840b122e454c06f9080922f119460b400994b605bc207840d12ba0f8448b40058fce1eac0b7840f081a001452d83e1001221ec48bc8491d8a10c452340098b4a290a002c7e7000a158c48b83d30f5605bc207840d10fa21ec443884912da00240c949178b4a20be3fd8a888013102c0ac815521ba1194800400592ce05bc3048009000a103c301840d12ca1ffc4b588491096464442682e5102e221c49e8a4307520f4c33583170e8e057c08a8951105e245c3b593d9152125962b18153029e05444b284090ac6054c0a7815112ca04b44b78a1d1486043c1af89fc92df1eac0b7840f081a0ea4a298887111221f417285a9152207dc535496d8752514a4b3c7ab0ac605bc207840d0b5a0ed443e887b1076221c493884910e20bd47ea87c30ad61cdc4b3896b02a2514c521496ba66a064c1e98a5a92cf041c4b39335142e19d451c496782a6053c0a8840912cb102c8a284652069258645e895092bb0b94521495b886225724abc2c913492546207812f0a612536038835502d5149629285690a5125260c295870241250e3b781a292830b541ae952b19b2008205ec26307060b6c14680bd236d1c061f581fb05621c041c98345290918de31b8ab4896712cc9419224926f1c5c148491f8b5214f2484c40d081e21ea481c3eb27f915c63628284805715647d2802b126215c445684069203019c91448f98b621f22478cc9918c22b7caa28c9e8f9f0f8c789940103f60e4c3ae87cf056123be2df85c11751192679585590c9123962ce853c918b088411691169133027c6a14335871646ea0e6c2eb24da0732009c013066906e600981b88547004c151486580262fba42fc0131db12036009880c903f004ca3741e58026079240cc01319351cbe009872e8f83004ca2b47bb80264952190c0130641070e00981c28f5f004c8e842f780260bda344c0130d110bce00982f2853b004c14e47a98026531a19cc01306711e66009932a8ef7004ca27476f802650ea06cc01301b11c8e009877a8e0f004c383471780264f6a38ac0131eb91bd600986f48e0b004c8de46f780265092310c01328610a1600986208043004c0104235850a07a2115c6ab28e5087e10f822b203108763b892fa8437)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c3959481265e191c90c80110a21103e1e081d105aa1e4207fc0ff081d119e2cf814d04564f0a22dc0ff09461354207c0690291103636985d902ee0a542da886d091613e4aec92490c8e02c40f2843308590df61be90a08817480caff437d8d1e48a21bbc2d506ba52120fac443002e1442074c36900c9001600280e902fa119a06fc3a72961001600287e901d20ddc0fa80df12ca2a421bbc7e301be245a0fac3f901be12bc55941958c8e109a002c0df03ea001206fc00501d21684207840d0f5a05b42df93490aba156452f840f081a001407485bf0b421eb40b6934908620652018c7750eda0a12002c005150a0df452580e901be153c54985a700620ddc55383d5055a1ae41a2834f141a25ac5154031800a0df401880e886fb0014542800501d2102c20785a7021a027c50693e5107e22dc2938743109d0dde00283770fba2a8a1bbc005013e283407495451509047e049802081d303a4002837715462a1408f8a0d000a03a404f411f8b4a043c08f437b8a1a00821bbc0e90f550dd61a9861e869b175437b81a286931ac4abf4329901e1e3a172c587225102be1e5845b1dea168c03f40a9815202bc01042898c7618e433141f58ab21fa4548411f8816103c3a18fa524b6149a074c11f01d206562a985591501047e074855d0ab210c452f40e981d20b941a484a7023e06542cf85bf0f5a103c206857903ea4d241bd95db0eba167c1ba85e311a646543e1873711ae228420581a5217225e44bf828912e20da42b0837c83eb167c0ca85bf0816178c46b88a103ea42e42188a3c83eb167c20785bf0bc6237440d840d0f5a4d241bd95db27861824301866b0ed6246448286030c0e0b0c37841958b3e16fc3d681f5141206544c081a50e92291a0fac7ad0b7e07d4536859f081e10342bc93490bc626041ba88d3029a465435586b70f86272439b8a810b3e0f0c2438107187a06944d38a4706ee0d141a693d1144d07d60ca81f5130106562cf8578823f0d2425387ad01d2047c0ca8981095215e20cac0e9023e2a64253834905ca065453685bf03eb2a042438107275206944e482c7148d065627883291501047e08f87f505ca047c1a484a7034a26343d6852f0af1047e1a484a70b7e1eb4172819514ae07d453c859d023e1d241bb898d14260d141a7896b146907d62df8a8d090e041c9d482c713a906561a484a70b7e07d408384870329116e02491992796198a1fdc7950cc507d63f88a510fe20b94253834907f601fc2dc87b10b7e1eb40ba840b081e10340fa85e32692234c45a845b0cc61cdc28f8a8888b7102c26484bb0a6e3e121fdc349094e0b942df87ad0816103c20683fb03424d241bb8f851dc214ec0a88f0683eb166c22d93a903e9121e205840f0b36121c13b44a7894e1eae00287aa894f00142538aa290f7080c142484f8fea2a8a3d5c7f1153d168e02886628a5f166c54644a98b362a021a4c0e9069212a43f487e514a112be3f48a56895312a43f28a9489531dc43f28863058627c2253c09f141a0a24542434985ca12bc002840b081a2acc553859f069229f4278852f14b6159c16388d313ae22a41e384a709520b0c3558099236e27da1a4c0e915360b942578349156515e6207840d02de17049a443499522168c3a18a170af2504c0028aa7069226443d587df8a1a04dc08b919a8f57001455383491322102c3d5888d114242e42188a668f570b0c33589f714721dbc2ba45a395220014553859f0816103c28f88b7125a001455395b50af3296c297c7fd155d12be3f887dd155d0ca62ce840b081e103419484a70d56198c39b851f25a2159a194c8a906510b96002895f095e00144af82e50b7e03a420585e311ae228485c895b12a90b961728968869317041a444af8b362562172c2e508cf00140da42e587f20b9222dc00507f62a142d18a7087f7166c2ce8a6a869305bc206840f0f56167c43d88d306910a262d28288823f103c206816f269103a6074811f12b10df61fd8f8486ef103c20685e306fa23441bb837510f9047e074811f08ce12bc2bc8a43024e04c4297859f08b514be2de8a2307da1d2450285bd081e178c46888bb0a5e1d748a8835d12ad1d261d1835306f915e60748467025e25fa1bec40f081a00641bd837d269112be09781a512fd11be19e833f05b608040104467823e16f42078531102e23542f1859f01d2116e54681958fe22a2208fc0e9000a2a12074c005023e0654237895f130a03a422d8aa3000a06943ef8a4b1122283222dc1a108b601bc2e180050816103c0d287df149628341ea83a306a601c4039810f1352298434a83ff110e222445d88b50a621494098873714560a541b28f6504b906861e585b9034201fc0248583085e190c33140e9800a047c237898512be0654074845b800a06943ef8a4b141a0f541d1810f06a61d22074c005023e11bc4c2895f032a03a42cc85a314e2116c08784ae88b701bc002840b034a292c0388073013e26a45308a0d09161a5427a8353099a12040c287a321a503a62958005081615e47c28565013e28340878ee108ce06147bf80e908b515e62e187ad0816103c44e85791166230a237c1950b8614ac002840b0b36213c43f8f850aca11bc4848e4e90ff0654427859b0b8614ac002889f0aca21fc4848e58913f0654427859b0b86227c484c5e30816) (ReplayFast.packedGroup 6 0x257421d86630db21b1c0188285125a0e4c45b495d878e05d43a687530e5a256ea3b895988760a124aad29f07160e3421d89550cc61b64363803112af24b414249558fe21aa437595ff12a710c46ec4951815a253e01d807e8d530f1c3ca874d0ea61e0c3e3858707d21aa41428441129602b40e982929297048401080a700fd251e2dc87b1125f05d4979850b087624bc498c89d0cc524be1e387950e9a1d4c3c187c707d21dec21d80ad03a60a141a3c267052503160628346925b142c39a491f815a24660e9828e922f0f543a38cca92270f5416483ff07460ea45fa48b7878e52f2423c3a32ab920b605388468ed7538c21d871703ca1a1c96041f98cae56d4abf872503f11cfe03095548e73567c6768cbf19ca22dc67146599b6636ac7d28d32868f567c1a382c319890d1e1ea85bf0ab2101c2f693c311a6237432b919510360b0c6668cc307521f0c3e2866b0e7e1ce435689dd0ed503161d183d50b7e567c48980c514d235fc67d8df9068e19641a495570e821cec416491387460f542df890986a6156400c40c587aa031429e49058b7e23942f185591b55238601688151b75230e5b587f116d922de7d291dd0a791bf637e923c915f011c149481586962052409c77b027a1b7637b92730db9182e409860a915705243d448a7802e003409048a5a47e2532451d08501ba42ea41ac63b0fea03ea292c525106a1c9a31dc63b0fe603ea07fc0ff055d0bce245924905e521f61df82848c7718ec3f880fa908f02b4010463b8c7621f2413c78f06460c823dec10f02cd1ae61348cb52ba518ee70e884704c6209c07d83c90f62228c6e18e2307aa18ec59c83a70b421ae43de8d5b0a0246b46c88099069e496231dce2307aa098c07d85890c7637ec2ce88e52bfe2374375881b0e8e356c3aa94ff03a246b41b5801b2c26399a451c1b327ae211a44fc07106aa05a244ec6d90d8e0a12433c35d03a20b544338500911b0d943aa91fe90cf05cc66c94e110cd18ee2fe863a90fb21f46564827904e370a441c62d001521fea7b91df123d21f61638dc2908f343c1618dc2905b1bbc376800b80164bda30fc82d0c3d20762cf85e523ba4f9a403c5ff108e3e923d5c1d129ea096214fc5c1103a17fa07dc0fb018e1fec71040fb818e0a7c07d82c70ff632b22e7c34f06250a7e06380fb053e1eac3f3880707f2173c0d6826328fe035c73e8827859230d22e7c0c701f60a7c3d587e7100e0fe40d68827018e0a7c3d585cf02ee16bc27b848b03ee3b949d981010b2e1ed434486db0846498a413c0fb018e0a7c3d587e7100e0fe40d680c7053e209c3d5484f8c5a1d2c4898606904f035c784480f8f6a48b2403c1a7003a201a3d5c0fb0f56031c14f87e70ff6201e1d487bd8592388c5d58c350a364c146c8476b8ed6229c30347ab853e098c8f980c7053e03ec0d393d701ae0fc413182c9055e37ec7118b39186a07ec05083d51b220d3c45747918d7a002e47d8706800b001400544bf800a12fa383c0051105187e00288a48c1700143054607800a228a2a8c005100d0a7e06387fb053d102e1328320853f0a7c07dc40b01f5149e72393cb2411102e3ff80c68597209c0774299821a4b5a07dc0c70ff6370a063c0c70596387c6e0809f1ab20d4c30f8e08818f1ac430380c7053203ec163840b07e2167c06b8ee529861bfc09382c90412508c5e381ef03fa07ec63a8655069e18940e2873718ca207c9b795d288171f9420582c318a1102e2cf95a705860b2467e8d1317ba0f5448f88d311ba465440d95b52afe1d1c39b86ab1ca2331a07dc6b10532181c063840b09da13c46fd80fb058e32b207dc3a929664ea435581071c161564015814d1ab6388c07d829e88170a6416382990d62031c14f80d707e2167c2938cad1c46098c2054527a7ae32b214fc2c31a1d0a66358859f0596031c14f8dc328fe530c6d68c8509e24f9c35b80a3125e24c445588ad053212b214fc2cb1b861f941658ce70d62181c2938dc7190a569c6d6891f11a6465414f8d371f4a36da14fcdc707be3214ad38dad123e167c278910f11ae20a4469919505820a7c60681d10aa203bc04c9499235a1aac3df873706d650fa2a8c06f0f7903ee1f887b328c2098c1e3817726ea1ba41cf85db01664ea42db941301f6076c3b78293091e12343c786db277201a438342d784c60f1c1f88177224a4dd4a7f86f5056a154408b946105ae163c8884749a8260f0c16a835f27a232d400d87c10ede0c8a395c55d26651bc605994948d63031c16586b11c411b7624994f88d63371416382c3195e530c6884607836a0b2e1658e1f018e069459b809f1ab2551470442cb8fd2181c16580c68c7713c46fd42cb8ffa388c2df81a5167218ec46982ca8c7720f47958e0a8c1320f48ca8f371c964ec474546078ffa3882301c29f01dd031e06381b28b470d3c9ae452f800a0ecc46888d3126a465429793f28af300141d983e10b3e179488788d111a624d48ca852f9e764e8c3e287250cae18b435788e08a4f0b1cad4451f85aa3cda063c7fd018e1fa471144bb8ab2383a063c0c70ffa3872063c7fd1c422eac063859f0a3e364425d95088a3f16fc1b1948d11a20b2e2038e0a818f38842cf8bab07c2343c06382cb0977156470544af8eba12a64908eb506b5129e38b80bc890f16d414a848b0dba)) (q (ReplayFast.packedGroup 6 0x1f0421c8441085a49bc364848d09a51cf603d825f282617740d987df0ef51b463aa8294899b133471b84d084bf17740d9807b0fbe097c2bfc0a7015a251a17ec36b0f55097e12f85dd036601ec3ef83c705fa15fc36885d503460e2c3ca87a3061915fe1e382fd0bba06cc03d825f0fbe15fc0d986d18da207743bd457f8baa0f1c0c6857d0a9215fc0d1838b071a025c39e83c703ba53843c283108dbb1e0c3c5830c85fb17740d9825f0dba1584405807b05fa1dac40146dd8bba06cc03d87df02321dec36e42fb878e05d43ab82fb28ee1b7a40cc00129c91b762ee81b30baa097c03d8119078e068c1c683fb0dba1cf621e88188dbb025c2c3849500610fee1c681df05150bf63ef85d500fe1d543f8811905fa15843d18f4d0ef6068c1c58fd107f50bf62dc92ed0d8e1b6401894e3113a01fc08c87550f621f7c0ba8587088219843e092730f4e0bf404b425f8bba01ec0d9819704be1f7c0cb837b078e06342bf86dd03321cf2457c70d01e20d1a3bac3d50ded1cf60ee83c7031a1604a718175087653fc1c983110eae4d8a37bc3df28c51b4614583930da205ca36ec13d0dee49cc04b425f8232097a1bdc0a712c101ee03d85fd2b4e0ce62ee880284bf04f409b86dc80f701ec2ee81b304be0ae419c854b0ac2001c457856711ba206c1bd8ee50e3a15d439e877b0ef21e8ca4f833f072622dc73c473d82ea143416d92f3030e4fe21bdc13f06f61c769fb87470586333a19cc07b078e17740d9825f05720ce4772873d015a10c4457871d0baa200c4aa818d0afa50b42a487750eda1e2c71d878703ca559c041894292ab02b4218800702ea061c023843b12cd252e0ab91488e3b1cf42ee81b3067201ec12f82b90baa068c1c68575015a0f1c1458431116e00f41b7871c8e7b17740d9833902ea1cf40c58185014e10c4003894b12a31dec28692f2929717540d1838b27f2251e21e80208e7b17740d9833900f6097c15c85d5078e05d4345942d0a9210c421e807d0e7a061c457878b12871c7426e815a915f13cc2788ddc8e7b001c2cb92f309ae0e3a38ec56f11c2036a345c57d0a1a1cf219cc25f06710a862bf83c702ea55bc33292b905421c32340c6810d160a1219cc5dd0366065c4aa80ad027e0f1c40194c308620ce40c688af0e3e1c7448f835906de020ca77892fa77a0472457c0ad0af61c4448f83fb81060e3a19cc5dd0366200c0cb9331008e258c1c7425f8bba06cc3f888af0ac2140c6ec825f07f61b6436380310b721e8c2b087b10baa05d43ca879f128624bc0c2878d0672020c0ad492f82ea16e42b0807f114e4c3c1c78535125d250e28682df25e6165c271829c84bf04dc12f48af8bba06cc4a185d5078e10f421d894707d215244a5850b113a198c3a98285015a099c457807e928f1db43c18930928717740d98137027a252c4a880ad032e16e43d88175128d23862ae85591bc91a1e1f889428adf0d3c1a98d2e857334fc6df8dd30057043c01542a185c251da12fc13d032e252c0568951071d01ee2ee807b0bfa569c401420f827a065c37b80c5a4e6448a03dc5bf0f5a17740d9807b0ade166c2ce95b11a960f541d183530e8e555c44386eb018a049c09f8199032e35fc16781c510f207bc12f82a1057233ea062cee5058633ea03dc5dd036609bc295807b041e04fc0cb8687018a241439c88d111aa24d441b895f11c234ea4afc955015a16fc1ef87d50dd6049c1e3843128ca257c083853b031a15ec4b28083023925960e9896292ab04f409b927312a9258605686f692bf05940398d311b4e00ac6d046878bba0deea618802841f01ec2df85dd03661754137852b1dca083c2ba929f018a0e2c1c68391079a241446889350faa1f4c3ae86eb087610f41e38175100625640f287170d0e0a44390818b014e135c2cb80ad06f5256628595510a91083e03d895912c2241446888d3126a46541078d3b1b9e24de7d28dba841f17740d98ee50e720f7c2df87d30eba02b4069819d078e10c44ae89650876257c107893692cb001c0568175087613744b2836f0106056c0c3804712cf4bcc147850b0e2d25960e988b7123e1a44a8883930e2e1e5c49649638e3a0a3a489cbf506ae244a4b0c52b04de17740d98ee500f603144ac819d0b7e25842188dd90bca245e16188dd1036245a4b0c779015a3b941e3843b12be39e449bc34307260b7449b495f923e0d94334871692b317740d980d31dca16fc2ea817504de1dec2868959120a1ce446883df126a1f4c3ae83e90ac2139426e800700fa165c0c387a302b625762798d9e91c323846e749598a1a05d429580c50862139416d80070b2e061c0824955826e0f1c37b8121014e06342bf80968d53098c45b407b8bba06cc0ba87b10b721aa403d8137027a065c4a580ad12a2251e26c838e80f71fc42ee81b3128e4a7c1c5843100f6140c04180ad071d01ee21e8431129601ec281850d071e061408249478bba06cc2dc83c702ea24bc285850d0ef602b403f8949008e099c14786d912b124be3d892f28d531fc42dc87b10bba06cc0ba8947120a234449a892f0d5204dc09e894b015a254429d843109b251946ec94328d531fc42df85dd253e0e2c1c683cd0faa1f4c375875d2ade1aa426b8663125a1b6414e492f8b721ec42ee892f0365251e4a3857512aa04dc09e81991296) (q (ReplayFast.packedGroup 6 0xa3a234c11b0126093c341868d0f2601ec3fe85dd0fea003c1b6846889671a8c8944469800e0eec57181af080617542ba81a3027a4cc403e830f007216ec2b6828f082f4b342cb415b83a250fc8d640938bba01ec00787f506da1ff4281811b0d1a1a0c04987871bb20eec0d781970baa0fa42a4850b0ef60a140e9826705164aac0ad4093800e0eec1c78ae3035e100c00a85d50aea47e412981d103a615b405b809328b1046e03d85dd001e06bc1dd836d0fea16ec08d82fb00b601f401c81d308760a2ca888393293d0bee0bb800711fa074c4a8411b87ce17541b687f50ffa15d40d1813d054201f401c81d3051e544408d92ae854315d41b695aa801f01ec3fa807b0ffa003a14dc11d26ee0a840398ff5205640ec14d8bdb08262f62150cbeb1846308428a8c18844714ec21e92ff02b5078e81482232089018e353870c801f01ec007836929c605d41dd806301664ea420182fa80c7003c03d83690806018c3ca801b0afe003c2b08dd90bba140c003807b06d2538c07481750776078c041838f05425154a3a843b26c50a869e882a080c7003c2ee806328e201ec1b4818528da062c0d294e301d211a42188007082d11a621e928a882f174414e84e30f0a15fa031c5dd28e2003c03d83690806078ca7181750776018c17dd45528ea256a031c4311bb2020c03d83bb031a100c0d2836901d205d41c7897500c61de4150c8cd02b5018e2c0844100c6562a0f1c1d1235a0a3c0b982fb287d018e913806312f1078614581e302830a44322828a801f003c9d480b302ea122c2e885b70862001c2e984b30b2e5024285843b04bd035610281412619003e00784f10e79003e03d800f0812177415084310a061de41f282630776105c06a81e128020cf421882db010625240ad41e184c605d41dd83e5101e105409c8021129220b40c6828b0b0207840df86891245105e131817507760f944078e7d2502128c20b8205030a20b4980813902b50a8603d800f07ca567c13189690fd20a842e085e511a246449aa856b1b1e34bc0158d9c854301ec1dd826307ca567c20487e911620a84375928112464814234453d8b1e557c1cf446981aa098c0ba8759073e47dcaaf843126224bcc354818700fa056a150c8c90059025e010882d012d082e2cf859d1a05013e218882e801f082c03d84090a7a25a42ee800f0e620a8433d804f295e25d423485028cf739e498690a929dd0a8620483bb1cf2255a007c5d112d214f403d8d090d02082c20484030542567c2ee800f0cf61a54121824f0a064c3409381410272572c4168c168d032db40158b648cf7074c0ea80010ef20a840ba807b0776177433d85610a061a04120820112f20cf416d812102b51a062b0930d249e096a33dc7790f4e1d6c21e872912f219a2105c53d0542082a2b6c50b2abe51dc14242a189e23402105c07b0812100c29e896902ea1fa41dd85dd0ada1cc433d820b054253bc218808285430a84a57467b8812100c1dd83590ba219ec3cf87930f0e25c4a3b892d0d02140c04188e28e6330bc5e8802b17c515b62e8807b0812100c0ba87e9077617742b683590e6115b61ac896a8a7b25a429e84f11c062e746fb88071a9d14f6acf896900f61fa414f8439ab3e23bc5ce88b10a7a234c5ba856d1765003e1dd840912ae1fa4100820308722564056800f00f200ec45785030af6063221cc3bb0812255c1008779080605d447e879f0d2a001c281897512f20cf42a482db087125e609c9273037d25d6056800f071d255e3bc80c9261a0a2c0a0813910590a8600880ad001e011c150818c8e6307540e989570f0e00c412d94770e62005c4acc43100f9255e4ab825b12b2158441749598f4e25c43ad89590862493a4abc79f0f261a0c4b8947712ad25c6aaf8549087a47da4b5c25504a61e7c3c386950d06140ca74882f015a4a6c45782e491df23bc2f288d1232217fc5d24969834a01ea452c10f0ab222942f0496788b2113481c4965963a374caf38e4a92c72c646dd8f2b1b9d0c0e181840692c335b46b584131ad10c663aa83190dc91e663c2879892bf1aac1e08d1892ab0b0c1648be0928f0f541e78b8292871044267492b85862be2485cac10bfe2bf2476d215010d1dfe346956686531dfc19448cba2f60a3a35fc2630d7d22c65d48b7700562eda429c5591721204e3bd80c48f0b05e4a96477188821524a04850b04bd01ee03d95b88d1715645d240c5818a02ac0104293a2f64f2c149462b8f66098c46545d392164ea221cc82d0d150726148828f008e49ca03dc5dd102610e403d87711026250c21885d30bba1f949d485031bb21f749da83c704de0634917819707ea04dc3c281c92c1a008c1c7803f010600f4315868d125518ae04382150c561e5c12a462b913a18ac458885311da228c2ae8f732b4a44e22e9c7710ba617742a081b30f6605d497d84e32421250e29d881380f61dc42ee8812921716dc059848b099922768bc917721c6455428e86330e4a0732409c32903651eae1618d008f0b204c3d4476b85862daa39ecd4f1c0600ac6fb434392160d0a37bc4f11b6115f6a808166891b0d7c4b544418afa4cf221cc37b03650feeaff86f686870b541a1425f8db61b2414240c5818a008203dc5dd0366175412f80b300f61f7ca09820f275216dc1e394e30e7a068c1c683fb2246) (ReplayFast.packedGroup 6 0x304077807308623382314c07b0fe20e8229ecc5719ba0e94a5845138cd60f5a17ad3511eaa0bd464140a5814a144a26dc09902fd110600783fb001e088a1fdcceb07430af464443679892028c671429da9c61d5c142424bac2a33ba111c2c3058e315210ec7c100fd07b60f68047008601fa031c039129d016621885dd036601641ac8063087a092c2ee84e9043a200c1e28755019a003c0da85b90f820634b00918480c7018c2ee805906b210f4125850329c6174411194cf0f1e06d43aa83c50716198c15c956f0b0a0a7424986a70f82545a15cd28f0371018e02c8359087a092c466806284970134041869106d60492031c541087610f40bb800700b2177428182230fba06d4a7185d1001e16e40318597053a124c3e094972b35088e2ee88030d920872048c5bf07f61f52046cda11b4e00ac698405986b202344a28431000e10f400785dd036a06cc0ce80590b720f2c979853d26421a9433187970f26092a02cc08d09d217740d9821d119a137421e843106b2003c401864d2b361c8410a8125281e0d143d1870d0742454c8b7916b226a440c31486510ce6016493092b4811b10f42188359001e177411185030e3e092c2ee84310446140c3f881b3012208743c587a3068a567c27685dd03663d242188007087a0d6400783a10ace237440d82b90b7e02341b384d9299e0f349e1814b216a1ce20a5c14b00310236276856711aa20dc1a285dd036606d408e806f261e05a409394cf088202321d0d59f28ca4fdc0a583ff111e22b42f285bf0d01088e21e843106b2003c26d864d0496174404884eb0922136c3f8800f086217740da81b3043a193439086e70c221aacacf849304da16147a48007068a1e8c11183a103121c3421888a328ca4fdc1ff90f1111e22b490b85e48c9b1a44acd44db801e174404884eb0922124c136857b0b0a17740d9821d036a3d242188007087a0d6440183cb01261f2437186110512088c125c1252b35088e3c587a30d4e0fa40cc958c81271d343a9829c812317740da8f49087610f421883590ba2003c37584db09c61b6c37d87f10e221c4c379870d0122049404194ef071e088c049412584aa4d9c12d40918e1a567c003836f0f461e5c092809103164ddc0c485970a1614f414283cd0c9a443c12588e128411c36ad0895c824b0e3c451824b28ca021caff908902491b6e2ee81b508760d6400786c90fba1c3435086630f2e1e4ca01959a8d9310c46ec84e309b617740da81b31e92001c2e8800f10061e3c2a0853b0b2e062c45194650aba46d2111c8e704450ae638e82b88d4f1e2c3d185488d030b1c09242dd84c60b7231fc03d0c7d19ee0e8879b0c7e095402f95d3014e056a31fc03b02e6536a2ddc82d030a4fe22c0d2151ea20a320f0d3a9016607822b6c3e3101d0b9e173953485bb081416e8809073d129e0af8ffe88ef009c23b86ab10a90b7616e8207094d130610284a28807168428942fba16e038481941bf8e2e0b6c43240b59c0e02d46b3405b83aa095a00fc7b504be2212007c00f00b6007c9f1853b1dc9007e007805b27c601ec02d879f0f4615843fa87fd001e0bec0418e7929de007c0df42fb80f6016c3d1840301a613043cf87950f12158417d877b00fa0b7c47e825b03aa13a4336887c85f70eec05881d305f619b42b6457f875e2c12260c05b0ac201ec3fa85dd001e16ec0bb8007080612ae29a92f2880701ec02d83e70667175429d81a285f7074c12a429b912e2cfa0dfcad3185e192461f405b8862016a044c60d255d016e03d808900b6001c00785dd2bbe098c1dd84a315c606bc17d81bf04e1022604484dd00b6020c03d87fd0536100c19984f3058233d2234c197035d100e14d805b011201ec3fe801f0106003c2ee81af032e4ef4afc43339cf253bc471863f22d10a6e204807a81e315646f0408980b6001c03d87fd001e0eec2ee8083011211a42e8848b01e210f43308697137218fc147828d016213043c2927281e301ec007808900b61024041807b0bba06bc17d8575027a04dc1ac80c529de02c4497408980b61774007807b0ffa140c04187e90fea06bc2ba835908123764078829b29c60224ad1829c85370e3ca5b88e3012503c62ee800f00f61ff4281805b01061fa43fa81af071e0bec57184030812001c1dd829b05420e7c07885470f4d03c6a7187572a1a03c414e42a187260994ae2429b8aea0d64a778093a77a0a6a02dc07b001e177402d95df0125046e0d886de8127128c1318e7d25020db41f280e9000e1fd43fe83bb15c606bc17d839f0baa0ccc09b82e10e5a184430d87a709b6092449284691171016e049811b0542016ca74807d0baa02c401f953b0d921b6c0cb84aa8543046c049807b07760a843c987870d06093c2b680b1236515b6147828b04be0e4c49642a1823601ec00785dd05420bea255c43b00621dc217dc1af0806533a150c36d00ba01f40e982552c1a06ba08dc09300f6003c2ee811b05421e1c346868305f60a1427483be85f7142c0d7819725310a861b6825b035e065c17d83590ef21102107c17910b5046e049807b06da003c2ee811b0f0e0a842e881af0806068c1f4960d0956083a234c38f054302c4150411b80f6003c2ee811a854302ac0d784030699046e15081ae812701ec3fa87fd001e0eec08d868d0126093c23495912736)))) (q (q (ReplayFast.packedGroup 6 0xd3c0af8d8518e2060c0a6421d8fd21ff4052821d1c090be6038835102d1087610e87fd014a06940078c9d0b7e2cac4a99416843b08743f487fd014a381210ec7fd00b2029414b85bf001e2e745398c9d1bee1934203852f0fea380a0c8d40b193903be1a587bc814b064402c80a50e16035ca9740a589e20294077821d058e238210ec0a5058e255c052859d0b7e179446e881b093a234c41e95ff0dd603bc007819100b2521c57382f905922f2c9c98c6906d61d544ae91850196087217cc02d0cd632da0fcc36b12b903be3f880a5058e03bc02c8191001e0294ac08cbb18fa19ac44788ad086208c42b340ef814a0b1c05288e511ba206c46a883711a646542ce907d2bfe01640c8800f2b020a5c2958ee50862049c077834f0cd61cac64a40ef83f231ea052c4f101de064417c81a51ba201640c880ef014a0be42b080a311ca234c45482c50b7206440d287b102ee167402c85dd1822238c6b888c90dd63b9406b956f090615f2471c13f134115862dc81a50f62003c0bb859d0bba323447288d311aa22a441b958118de23243758ee501ae049c09e956f1906120c24985590ac202642bec4ad0d56198c26c80928ac30f2c2dc818d043a041c62e834b02cd0be605285dd05eb1fd40da40a581de02942ee8803034a0642052c0ef014a028c2b98b3d282e16fc71540a5801e03bc17a80a515b621fc64642f591c616fc00782f515d202842018ca685eb21fc57340ef89e2064402c895705ea1fc40d282f912b606942ce85bf0bca207446b88d51ae6028c414883711920b143758c130d2203bc69e834b0ac103be3ef836b12ba03043b780ef03ae526a2b0cdbd0ab234f4087857c85f306940078c8b18de323400781a50b3a16fc2f288d5106e23241ed86eb1252320c0158c5d07860be41a2835112d22efa17cd4e30ab21d741f8817712e201bc0388073177e31fc348836b0ac210dca2e825d1ede1e9c17c930892e315644b5d50102d125a606b895d87e20ad4a1183932a560d324adcdd3014615ca17ac7f1001e1ff417a495783221f3eac0805886c30d843e7494f8a163db237cc6f91c7d15aea488284832320e4278819109ce2ed4007856b17120b1c5b0456b801e16742df85e511a646543fa88b0832313c427385dd129e06cc02c800f0b3a17042f288d3232a20f44708f55058a4f9c46891910ad62cfc71581911881253e27380590bba06cc2ce85c10bca234c8ca800f129e0b149f3856b27f61fd461f494f8b3a17042f288d1126a3cec3ae800f11a2464499a81270b8216742b593fb0bce2f2c63488a5194906462dc87b102ea0f941b081910a7e151ca6c44d599722074715419183f6500419d8127032213524a3c2c5182525161f5926a925f2d0c5b18463093a2d5a492c1fb224239f2491c81d1911239e00082dc8bcf0d7c9a9441f874e239c2f394531076056420f48ef869e0d5c105c20b1701239e2f483a70bce057ca29485b971612c45ad48058b8220122b5c8d111a6464441e856b10b520162ac880491730d44a89405980b2239c45c8d0091cf016400788b9057a327242ac40723be3bb202cc4f100b10a7e0158b7480b3215445c8059053e028c68d85738b3a15ca14fc0591172003c62a40599172215402c829f057a238e3f488e1801e32e246dc5591c2d0a7e007859d0b7e17944699195053e22c415e8cb710fe069457348cd82fe329a45cc7fd00b122c65d993e716c122be2ce950907ad228e5d98b7500562e922bfc3b50afd199e333945a90fb2eec9f38bf490cf15742ac8cf281e31574078485b87ae3d5463c48558fea0162386c10d19491bee15e8b608d030af465c405980b21bec218870d0d0120be1d283a9193d20662ae95ec900f05444d547cb869e554a0f0c3c703c1025e93980968ee30f1c43342358c8a08d22f3c5a10bcd1d6e20482388df7125c37d43fb84460fea3a9c2c307410ae695c82b8865304fc1944305860a20623a6c3c127a9189e2a686268e7b153c46d42ff87b60bfa398c3d3128d1ca6007883488cb11948f5471f84c639f2231c3eb08c50a8e1f582a2897f18b425f4517874e145a18bc3d3062d0bfe09882fe8e3b17143e54713818216147ac471187921b4c3e4470d89e60b0c67846fb89e20162379c59f07520062373c3a9074e2cb236dc3d107aa3412233c3a908cd1b261a983a300311a0602c865188622572326c59d0b3637da18ac3c1107a07cca6683450c122e9a105c3a911a623748ca881b2afe1f0c3a3866b0d561cdc5b78e51169101ee6b993e718dd016694b807b0a561934007865104161a043648059062a50a42df95ff20fa17948ee81f88d93003c3268059294e088a340c2c718ad1946161864d80f656cc3268ce319da003c62483670ae720749f386b70ae64e7a326c07b2b66003c326824b0b7e179446991952b32194440e93a31b561d0c02c848d1a65194603d800f2b32320c02c802b091a3172326c00f0fca0e8217ad5b3014a19342df85e511a620f417a8adb103a2c5217ac64905ea36aa052cdb31ba62c6c6de8c8b0b7e0292326cb1d0c9236fa03dc64d00f6003c32883d50b7e0164246959d0bca237440d87470ce70b1c622465180f61f74326800f28511936161807a8c530d3c0f940a58b3a029203dc7dd0c52338c677859d0b7e179446b882900f6312402c80a30aea) (q (ReplayFast.packedGroup 6 0x12c44a3420f89e21674249855310b6239446889351e1a234c8ca807b2996235441b8bbf00e20d544b540918122073e278836719da15cc6244091857a322c39e8c82811b31742588d3c80a7167402c80b50c76507414d808d11ca234449a8f0d00a635c41e3817506be0b54a7094750dee0fb4a3b8705244e45440348135105a49cc28081090002193a029c059016a18eca0e829b011a239446889351e1a35c414d8059016a5074046863b252e014c67581190122304208cc6a900261c7a048c059011a18ec2a9929711ca235441b80711dca049c0b483551a75014e1f688e511a622d4278826f0f5a154c2ce83df1a7608349e18a4d0eba1d7c3b186ed1b76141c39e88a5021e55e42908dcf18221cdc3a2841308320d9433185511b4a2144475869524a2014c0488185039e074c83b8f350231073e94695330241024603f878d219502362ce80590c76124c47288d1126a3c34046809116f20b5c66882c117f20d64a334091811a01641e3817506be0b54a709475252e0fb4a3b870510ba04ec09a92730a02164c7db8096811b016431d88e511a224d478687f10aa64a5c0468d731a42530c47288d3232a16741d787c30e76053435986ad1432235c450882911a224d42788cd10eea024416086ef17f2154434888eb045611cc27e8d6900e611742528602811b4a5c1e3817507da02340dfc263017a203c36787170dea534a046c7f10e7201642ce863b11ca234494b83ed11760f1c2a9820d0eba023469a82c117d20d940e7819701a60cfc19e866904060e4c0df41cf87da177c94f408d80b218ec2a9859d07be4f0c37686eb041a1d8c3af88e511aa20dc94b83ed11a622d427887f1078e09bc1508a531b7a141c452810f2af21484609874508261a442a8808d10a223ac27e81cf0ce21c841ca808721c6074c140820f02410a862a9820d0eba0f7c46991950bba1cf41d782c118161f0c1b286910e6e08acabd87a6817b098c1f683c702ea46dc1468885014e0b741cf82af01a202f214dc0b52b7107ae1f6835f05aa51d41e0817728ee1c148a881350276049c913821500e2059408393d1061207ac0ee80550a0102d602c82a1106a02d43fe87f50b7a13c426a40b580b202d441a87fd05360be40d2859d0df90be6074836900b20ef40ba83e305aa0694a3a94770e0a24841ad8069252205143a68e78853706942a9829b02fa22bc5da429b834a0a6c2ce85bd0aa6178c4689191176a417c0608c410e3e179a14dc1a500e216742de85530bc6235441b8bb5025e05a41aa8d64819f04c417c40b580b202d406787fd167e13c471185bd282e100c65440b589e2167402c87290b7a154c2f088d111a623548c8883d232a20dc3fe8439016a0da407487771622242c09883e705f22b5c3fa81d116820a6c39b815b061e0054aa5804111551dde3bb94f7021a1fd470d40b591a620f405a44398ffa1674394855309e216f42f088d3107a02d41b182d50b3a1ca42a984f10b7a1784469883d167e1ddca7b81070dca38aa05ac7f5167e53dc05a42a188720a820e7cecd129a073a21cc7f5087120662508fe8900f1d9c4604439834a10e2066c0cd064110e621c8059106a16742df85530bc6234c8ca84930ffa22c23e7cb55103a2db221cc1a50ffa10e4074859d00b220d424988a288731ff402c88350b3a16fc2a985e311a224d4786802d00b220d43fe84f10b3a124c5b585bf00b220d42a985e311a222ec249820d0eba10e44908ba50bbf049c0f842a18fea13c439585bf0542177c3fe8b3d103a2b9a3dec2bd15cd177e2ce85bf0aa6178c469883d014221fca0b88cc88b7035c22d8ee485431fd4278872b0b7e154c2ce85df11a224d478687fd05420f5c43f8d9885431cac3fe8553248e1ef415087cf16790a861b183bb07ce05dc16a947528ee1c1436f885d027604d4442850105424bf493947cf960a1cf459847bd8b7e16742ef88d3107a028443f817f1c2d0a3e148828f072609940e9832106791cae02c88348dfb366c711884117691bde5c484931b8519461af875528ea4f34382832122a1179e5da80a51a39126e39b912e845723444698935232a1f5411587c489270f8441042a3971a33bc0528dc68233126c9a440a587ba208202cc059276a046405287bd0546124c32883a50bce3812328c00f1939179e2df800f0c9a179a249c7f10925179e13e85591bed124e052800f023220bc3de82a32b3e10c440c827d0b7e0872151c3d5079e361a13ec019069e124a09cc35706a62fb206ac77907d605d41e1835f05460b54a7185e701aa1f44142813905ee545c13e8021061615f6134830489270b1c638421d858e32820fcc3d30b4504662be821d014a01642ee872b07e256046b581f90fba36d432886f72b6236ac48288c90ab2235437588371dca035cab7812709260be4077834d181234cc08c836b03ae1d5418746518fe207e610e80a51b620874328821d014a016439595811ad61bf46da85bf2b6636cc0078c810afa179446488d311aa1bac8ca883727461cdc6d586590ab21f7c0fc80cb01a21dbc3e082c518120daca4541f987e2533c09382f903f230223dec7cf0e57177410e81b28bd30b1c64e457d843a56e220fc3a70b4217041e9841f0bc60064403912a8ac33f54699452f962a36d46408dab0b7e21520f9c8d311ba20f440d85e903e6) (ReplayFast.packedGroup 6 0x167427885e111a222ec46a88370fca099402c95b903e20a3c13a83c727ae231c1fa802d0262033c60881d106d60a4432a94ad0ef6537417e8259030a1e7c34a850328650a46a9e90f5063a43da147d2fb05031d7413ac02d0262469c6dd41f183e21ca2132d3d70e521f943d9877325f656e40f885570ee209d20f8cdcf1a761cf46dd41dd8bba06cc05ec7e900a502465f181cf1a1501560e887b30782140413283ef05aa05dca3b81df03ba1c8c19092fb06861e3a029c05900a60fe402a84f10c763afc46e881b012202f41638c7d197219ac3f88cba821315bc0f8936d058e31f205ec05300aa01641fc863b0b3a13c438e8091021202f416482c7179e532c65c4109858e2d8a05ec09100a60154b05409180a601641fc863b09e23afc46e881b05920a6c0be8055012202f4084823505ae144c1e3826302ea0fc49ba82d7188238ac35481d10f624634a3086d90ede18c211ac3f9252d042613184f11d7e237440d88d310d6167438e81750ade08d41f8828102120b3414787f11ac90a3e2dc83a3108e00b441282ef0e210a061408d2f0cd6359a140c847298600b211ac7310e8e2dda05ec3f90c76167405e834f0586337a05ed3f70aa616f400c82c307520a0468e409180a601641fc863b09e23afc16488d3232a167438e829b00aa08d42ce828f2a92310405e80910d5655fc621428f96a6556437f8bb4846b0a6c1e3805300b20fe431d84f11d7e0b2446988b50b3a015411a82c317ca073c686423580a601541618ccf1a3a08d4140c7f11a3d08d61ba8d0c8417154c00c41f1874a0e8c63641cf85aa0d740e883092a3a3f42048c6d3017901ee16a83ed02ee042413283c128ee194202ac05307f2167402c807b09e218ec38e907d058e1d9c164829b012201545ac8bbd0586311c0e7823518f5073e1b588e511a646542ce84f12bfe1bac02c95b50e6e4e4c00d81491dc9015602c805300f60a6c04883c311ca237440d82c911a222ec1fc863b0b3a13c483e875d058e1c7416a82c300aa1ec42dc835f0fe21d549769435039e118c5aa405585aa0f0c0ba859d20fa1d7438e85bf06be082c1f6885d244e04d409d805506be167483e875d10ba049c0f88c4e841724bc3e7409191ca0b24469883d290e167427895ff0dd60fe431d907d0ece1c7404882c3041608d63f8802c8417237440d83d50b3a082c2898cdd23de2e02105c8d3232a08d416b820a846b2f4c66e836b0d2256d40a5c7370cf502461e1817507f218ec2ce84f10e3a0b5404887b10b7246941af87f1111a1d5497694e102960c2c1f6823481230fe431d859d09e21c742a988e505920b0c16a817511a6465483e875d06be0364a3a828105aa53841e1817507da2174a3b9227026a04ec939882d101e0244142820317c50a065a288c31fa21cdcada405588c61f4417b830b27a24f3402a830484571d540e792ec841f0b4c30341c983a224520a5c14b111a2d420a5c2bf16d50326205885c81233b8c46991950bda1d741ea85bf012102d68ca83a92b6a1f1400c87370d560d1435d8e63159102461e083a92b6a1f1400c87370d560d149e8801b052207241c680c900d2454203dc05311ca0b1c46e881b093a01ec634807b00a6239446e881b093a1674278805907f218ec83e87671a56239446e881b093a167427895ff0dd60244aac82c917e5024648b88e4811b55645fa407b8fe2014c47288dd1036127446991950b3a13c4aff86eb00b20fe431d907d0ece1d742a982c707aa16fc03d814b18b60b0c1a28357188a240c43e407b80a6239446e881b093a167427895ff0dd601641fc863b20fa1d9c03d83a91a5a0b0c6669559122501ee02988e511ba206c24e88d3107a521c2ce84f12bfe1bac02c83f90c7641f43b3875d0aa61c741ea85bf00320b0c1a2835700f6023447794c3197902361e3808d2ab233345b2814d07da1aac147891f014e0c84237408d97ea2d1c5e8814d0d5602f203dcaff15da55645634053816a014c6e887f10b3a016405a863b0aa6507402984f10bc2235441b88d3232a20f46e98965096205d4646807b012235d406c808d0545024609880cf182a0dac348879b0cf601bc39b81650f7e041c4af408d878e05d416a835f07da07aca3b9475182a1dc4a3387b510f501ee6e98d3f0e7a36fa029c059016a18ec029808d012201ec47288d1126a3c3414d8d710eaa198c1e287b1252e073e280835f0d4a4804a1f407b81220234029859d00b202d431d84930aa6507427888e510b623444698177126a4654786807b05aa0fb4adc835f07860e8410781ce812302340298059016a18eca0e809111ca234449a8f0d2b7232241fd8d7100b218ec27888e5058a028c2dc817511a622d445488d111761ec42a9859d07d64a5c60881fb06ca34ec2ec8ee5024e04d411586ab095a120c2bb85970a661d74aad85108457198c39b95791b75024627889231b9d02363f8829b011a0f0c02c80b50c76239446889351e1a234c8ca84f102ea014c2ce84930aa6507442d807b07da0b541af8091041f1f4465a82f7279a0c34185857d2ba50246278859d0926154c42d88e511a224d478688d3232a01ec45d81cf041a1d7442e8127012212c4acc409183e2320a046c059016a18ec029941d0fe2239446889351e1a234c8ca84f10b3a124c2a9885b00f6023404894cb041e))) (q (ReplayFast.packedGroup 6 0x722053c0b50fba02d402980a70fca380a053c053016a029c2ee8059018e06440f9821d0b3e09d446e881b0cd61f946d8421d82fa1f941eb41dd8bba08920e6c63503990516098812f16f9029e0c880b503e6051405383c30f6614040ee87730aae015497d82a707f5029e05a87dd032205140f980b500a601643f280fb2b3e09d446988dd232a206c32c80a71c06070e2cf957e814f1f940e186ab0bd2176c0ba83c70c5646dc16d80a68387353c3a383d11a0105160e182d503e60f0c05a80590ee60f642ab835f00d20514948801b2a2e1d3c3d741dd8fca02d20e1d29703861f8c05a41c3816a014c02c87e9043a08ac02c8053016a08743f4827511a246440ee81c316e61cf45cc41c384ea23448c880b500a64b940e1421d8fd20872115c59f2b6e56cc2f58d50843b37f46d68d4d06ea37ca0f9c1912b7107765cf8fdf1b65070e7ef80a519c501561af82d502ee0154374826728ea1d3c0e141918fd202d6029807b016a381203dc0b503e601ec02980590c76360c0c1c5530b7e0f6c3b381390ad2576a03dc0b503061ec40c885b9079608740ee826500f608aa132c0b503e6014c10e826507aa154c2df8d4f07460d4c326801884cb014c6d841dd80a6077210ec1f300b218ea0c8c21d0aa607cc0c180b500a606441f68265078a0b541af807b0a5e579418c871b0bd9099602995e504ea234c46e883d10360a3c24e8d4e843b02d402980591bf507ce3fa818283bb2e74326849283232e7459585a10925060eacf81dd016a016407d827511a224d47868183032200b4029827511ba206c46991950aa616fc6d88e0307aa0ea42f680192b6a12743ae83450e6e09946a74191830606940ee418380b2014c05a81dd01f609d446889351e1a234c41e8553032207cc0c18d8283e72cb46d994cd1bf1060e8ca8db116561b9c19781832b6a353c64e87370159064602c8053016a03ec13a88d1126a3c346c18053016a016407d8e0300a609d4469883d165606447ea83bb0602353a0eec053016a07742cf8e0283bb014c05a872b09262e7205ac7f12b3e02d209ccf0d0262201a05ac7f1016a05d4029805903ba04e46ff8e0704ea0ea446888d311ba46448ca881b1fbe56d4a588ba10e6e361c1f681f307860d7c16a80ad27a24f341858ca1060a0aec35c8d0483e7014c70383a92962361c05a8d530e8e1b6c05e821c8273077405a805300b204e41e181f3106a154c13a85ed11a61d9c45a919504fa36146fc82c91852532c0e78c9f0576340a13ec5ed0eba0f542df8053075256d4abf80190e6e1aac1a2835704ca2ff4728827c84cb0f0c0ba83ed05aa217405693d1279a0c2c190830504d20b0c1638c4c83e704e41ea85bf07f2014c02c81f30aa6124c13a85ed27862e7c469875d0ece1bac1d4919516fa053400c95b506be1aac1ab8737169a240c7288b6683e70f542df8dfd17360ea42d18d8106be37cc2ac827713262344a468cfc82730f54029805903e61cac2a982750bda4f0c46988dd0ebe1d8c3b39195103612746a889ff1a4a0ea4ada957f07fe18b434d81390aa2532c47b8cc305761af20f9c835092609d45b988dd103612720eec05303ba1ff46da41dd816a07cc1e1817500a6016441a855304ea124c46888d311aa24d445a9195106e3c340ee81a51b6635ac16a835f07da36ac1328c8127461cdc9e8830b060a4f3414d86b919c50a6e2a9827511a222ec106875d0bbe4542132c1eb039e30220f9c05300b220d413a88d3232a124c0ee81a50cb107763fe8b84816b579402c805304ca1fc437380b516522cbc0ee8b2d0b7a154c13a83d50bda053446980190ece1aac8ca835706a62c243e18acf16061cdca658e5115ea0aec56f40b58dce0a6c13a88d311ba20f48ca881b2bf653347ea94b1016a381c6a98d872afe0afc13c8ca0816b1b9c13a88dd103652c4469883d1faa53348ca85530b7a0f5459385ed27860d5c3af876305420a8c1668d85016a07ca166d19507aa4f0c15082bf059a327c61482bb2996340a166c3d5278605340c187c30d36270442742bf878209646fc42a3883e2e7c18a818316bd0a864ff8d51029a1f0c34d884e853737fc6fe85bf060637ca0c1cee3029a234c41e818284cb57943f8826504ea234c8ca883d11a224d4923805305421ff46da8b151b663c3444b8d6b0e6e02b414d420f8f5a0f7c10688810ebe1d8c10742a184ca09d4469883d00a61ff4147429ba4963202148c26900410a3e2b08b1484cb014c02c87fd1b5909661af851e83bb2cbc2498ab8837f04c40978b7881df1b0c07740c983fe082205ec3ed078e05dc0df40ad878205dc1f6835f05aa4f449e6830b28ee51d418287050191014e2ce8059017a0fe40ee8053017a096405687e502fa1f7414792e50a260992147c053017a02b43f2822284cb0b1c65b41f18dd6240a0eec88f115a09d431d40ad817a167402c80ad111e22b413a8264815b014c05e825903ba1f943ee818f015a0b0c0f840ada7ae05f428982c3050234241ba8cca814f02b405383210d0d0a063d987730ee20f642ab866725f509d62de862e84cb0fe431d41f197664f5c68d405582ee1ba41af8055287d02f6029859d00b213c40f880bd0c7616f42a985e111a222ec12c87e507f6218c972828084b302f4adc41f180a61f7402981dd017a177439485bd0aa6) (q (ReplayFast.packedGroup 6 0x3a54469883d2836026c07a8e9511a620f43d885d902ee386465c84db090d033e07d85a11d2a234c41e919511aa20dc0c08dd1197238ac1da8e4b10e21f0c3e28099020e1cdc355867523fa366c0678c4081eb17742a9820f018d022e24585d9092e16840b681770f5a16fc1ef80f504b21ee43d885b5041e165c9e1820d0bc6141437688d3269220f445a82610ebe0c64086817f225e14840458633090a122218cc6d1194909863948cac84b316fc2d0817d01f6154c10685e30ece234c41e8963077222d441e82611e5609646c542619c2e32dc6cc810d093602b207ac5bf01ea5064107c5dd0fea1a7204dc5d902ee122c13087b10b6a165c2828319001e125c2d0816d0f5a16fc1ef820f194a15649e1820d0bc64d2437686ef11a6273441e88b5021a05fc291852101361c94319861e84c3098418cc00f0d01098600785bf04c2083c1818ca485fb10c40784261801e32dc107d41b107a234c18c40d382fa00e42d0800b06ce083c07d80d304c20ed42a98e9511a620f48ca8e4b0f8a026435582fd29320ed42d08e9511a646543e18737107a21c408388d5106e55346df8c330cea033c6c7426189f2168465d85530c021b54469883d116a386c283810d02fe148404c8942807317640bb840d0071034e1ef87ad092e16840b680fb01a60ed42a98e95278608340a688d30dda1bbc3af83a481a703ec1ef84f90bb216840be85dd0aa64f0c106875d0ece1baca0680d306fa322c63d836908d22172107c5d902fa05dc137803901f606062de8553283103d607d83950aa60f7c3d68261076216840b68e95278608340a688d111a6237437687670d6a21e441e8325041e03d40c0439581f616f4706941886cf002c1b381770bb205f4007803908620af465d8c97195213cc32443678b7e05dc0be85d9001e00e424b848d08620d9c1d08395060631ca1cac3b507be16fc3d685a102da0e549e1820d0bc6053437686ef0ec2234c1d2d195064a1f0c316879087431ff46454367886216fc1b343958ffa51921b3c7fd28ca50621adc5bf06050d0e1eb8f0d16710bf6aa68ca885f3041c0c2850705f90bce3f283fa84db166c68542318fe202562fe83fa807316d41e2886d2a06013417980392529002e00582310686029c1ad82f90b6a1ec41f6817706be0b541e287550da24bb428093cd061650d436b86c5050609b404a8705067a489c200824104061e9c797838e86b7002c118830106871fc41a182c319990d0e2ee848d018e154c161835b11a20fb41af87e51a3e0d0c2838d0a86b7189c68543438b7a24d445d96110eba10148a84231801608c417c830107f2029c36883fa86330c3c2df8407061b10c46f043018586346a118c2c304621fc46664231814e1fc466e823111ba206c29e80df05922bec5f181d10de108c63f882310fca347a118c5bf037b101c68540558ef60c04a0686cd0371002e118859f0f72177405383190586332c1af848d0016031c2ed877300aa0f642ab85bd04ea154c0de8c55026a01a44699419116a465457c81c32b6a0f0c2db894101521aac39b8d09061a4f4218cc2c304621f9405384970752167c00589d9199e0f5418a82750aa6234c0a695db2786465416387630ebe1a6c44195b4862b1ca4339400b814e125c2cf87b90bba0d7c16a848d018e09d42a988d3107a22d48ca81c32b6a0b2435587370c5a02b400583d518b22f949258cd915fa0f0ca0985b70036574c68693d101520c362478507020e0bf6a6484d28017167cb0582c72bb64f0c4d987630ebe1a6c0054231846214e411883f904160aee39483fa84631f949fb8231014e0aec1ab82c319be2f4c34882fd0aa613e423342fd8e520b1c62342bb814e125c9fb823105fa0ea42cf87b90bba43c41ff86ab110e22244478935107a465445695b504ea031c18685bf0576101c66a430d84ea1ca41868c7c84631f94118420b8b7a0f3c1d4859f069e082a118c2fd04620f3c1d4859f0f721774053834f0cd643c431288871112223c355862d126a20f44568275018e0c542df95752aae584420385e50aba1bac32b869b0e4a13b4390874b0d1e24344f18550862b09d43948c59061b0c54139c7df060108c617e83cf0b3e1ee42ee80a7069e19ac24b90f10c4a221c4478935115a09d4063872905760c342188c97046209ca186c5dd0f72167c335888f115a09d40638889107a0c3418ad40b08622c94187c55d04e50c362ee87b90b3e19ac44788ad04ea031c3ef80a7069e0f3c87886ab060316dc4f282ff887a02a215dc62d0b7e1f54b0884070e4a1d2c48888fb05764bda17ec2fd058632f217ec2fd069e0ea49b6888f115a167c13a872905fe333c2df840719890bfe15d8c6d0b7e101c63142fd8fca0be61618cca85af0b7416b42ef8f0e4bea16ec2dd12ce089216ec44708a6115481e42d7a09a410a169c14f21c90b3607c926881df0bfc098854f01dd0a9e1f09191126a3a6499a80c1024e501c3eb82a6857f153caa942a787d624920f6c3cb0b724fa40f642a387260a8616c8630851f1f1ca8a427d8d1a075412e41bd87de489c8a886670fb506ee0dd81bd10f1079e48084ea82e70fac0fd83650e0a556a0adc1d1235a056c0f3817284cf204441d426589ae150a115d50d231108968aa916b089e411210ec7090cda07ce26e82b28393035c30941918782) (ReplayFast.packedGroup 6 0x34a00bc0310a560b8c02c83f10bba01e40d285b728260c8c401875525da1b4436b80ff06d607a440f801727663b9207fc7550786574c07f81fd00ee53b207fc1e9051e50fc15040798062154c171805907e205dc2ee81b501d20ee41b487f5033e026411880ff0f061e2409b811d00f201dca3e80210fa21b74185907901f209040d182b309be4f3a0bfc3930db903fe1718059006217740da80e90fea067c04c82312b7a09d446983690b7a0fc40bb817f0d2a03fc3d3873701a7034c0c181d881a74654ade8e2b01a64e8c57541d9ab7a09d446988b5107a0f5ca0d826081ff1fd41b483b901d21e5407f847d00f201dc23c947d099e1f44a9040ff8d2a0da41dc94ed01fe23f494281fd0002075ca3e802105be4c220cfd5bd04ea09b41eb8183167d05fe0da813786d209ca018c2e300b2035c141817f0f0e1e0c1718059106a067c2ee81b50fea0da41dc872907e2533c09e8137043a00c49e388fc80630b8c02c83f103b20a6c018417f85c6016406b85dd05c6016441a819f036a1fd41b483b929c61ca41f894cf027a04dc0bf821d04b21e9c341868d05c109663fa83690f26096409281ff29220a7210ed53105020a441c9826b04b21d4414e821d22f60b34184421d843a133a0bfc83505c601641f894cf026e04f42ee819f036a0da41dc87950f3e0a440bf81ff05e601f401e918e85e720d4171805907e217740cf81b506d2538c94282e1850a0a6e0d89490852354c4140839327990a0e218883485030a44a9842738a5601960328ee484db234c41e88d1126a1684a058e4b18f63c3465d4261aa0e31ca07fc1ff0d0a096a032c06507720fc40d28655285e0e4c07f42598362328a125d43f055d08c61349122833f0fc43ef94130ede0c8c1a640a58c2218343c0408b90c2404a02cc0590aa616f401c808b07ba04bc76280a5109615a4168408b8116002c01c805904621ff43f483e30fea0da45d98ba5033e2ed2118c08b001601643f487fd0419083e3d985d7263108365bf8183176907ae34a825c80a7125c029405980b220d207bc43b0d2d016602c808b00721ff407b41bd8c42279207bc2fd227a166c21885c118364644468856709e6378202cc08b0072002c0f585dd035e016421881bc80b301642db820d0fea03dc1dc86050dd6174427c8431091623cc266818c841b1fa400782bd16c5080e2df8b6128322af20f5c00f0df5076e0478020837b157442941818b3e166c70b40f78b3e166c5d340f58b42166c59840c78b42166c57b403981ea031c0058b6519961fe4666859f01ee331c249803881ef031c07a87e9199e332c3fc8ccd00162d942e089d9001e31142bc84f30862330207ac0c7197e03d4063800b16ca1fc466683d30b3e2084063831481eb332c063c00b01161ff43f48b6b018e03dc2cf95090b82167c2f188d1232234741f095db266a1d74093892119b5031e2e087f506d2347c06391910c3233741f18bc2819b13d42b240c791a206f2048c59f04d9022e005929680731fb4667400b8072002c0458cca8017002c045803901ea06943fa83690772031c0078729019a234c46a88b5106e06042d086090aa6347c0c18cdd03d602420c0c55315fa2bec0c1859f15de07ac56281cf15ed031e06380f78ab23422063caf90b42031c2f185bf1a39031e469883d283631640638c5681eb1fa400540cd95f21804687400b811600e40058cea81171f943fe808a818f0d6c627408b8072002c65f8cef016a05dc2ee87f119da167c04580c70aa6060c13a8cd111a623541f682d506be22d48ca8837019a0f04056947528ee07ac3a782850e0a2f5410180f6819b0d7c16a83ed19da167c2df81771892565ca0c8907029a2bc439b86ab078616dc9e880f505f23392045c7f119da16fc0078c492b2e10c4a329419029a2bc43558272809b1ccc17040398072002c026808b0fd234ea045c7e5009901ee583941918d5013601c800b00f6022c06681a50fea1ca42a98d65160a01346b140cd8072022c066417f84b6017409240cd857a31a2045c03900161ff403dcd3f00f6022c3948d3b0aa634fc3f88d3d009a569c580408b857a317201cc0390fd2022a04dc2bd1949022e01c85dd036a0fd4179800f0502029ca0993a9022e4ecc3d440558aca0472026c3df0b42576c9e1875f0ec61bb404d40398116002c02687f5014e013402a80391631015611880a6809b05fc05381812b72504c066805501f6154c1ef80a72bd24f0c375804c833f167c14d404d8b6e504c1e181770bb2122c27c819f283e076c08b818d033a065c082858f073e0a0c9318465009903360bf81812b72029c2ee80cd0882031a066c5532826060caf483df041a4f0c1eb875d0dd60fb41af80f710ba0334107419f8ef6507a0c0c0a702fe2c740c0833880ab538c3ef85d500a90606ad3824a82ff06940bf87fd001e1ef20bfc1810ffa03ec2a983df0b7e029c1f385dd02fe234449a87d3033e0d0c3ae86eb01ee2484234820f8916176427584f52c1906060d287fd167d05fe32985e281eb164c9c840d3907a034c70d8eed1975034e1818e188117022c05a409b8b7e16842f188d3107a5064a7b809a819f181c383850910d24d2204dc5bf0b42178c469919527861eb40b683b5029a1f0c19288828117002c069809b011603d4067817f0e521a020bfc09b01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac0058055016a1774031c0d71dca0c8c09d8135064202a4031811d019a0e3a04ac0950ffa026a04ac0950056031e02a8e188137025401580551b7d025604a87fd00aa02543f88dd2812b025402a87f51c55025602a8dd08123560441a4059878e05d402c403984c60fac40786f50071016620a86ff0073098c1f5880f238a081c47387170519002e06980390016025402c80f101221fe407d80c7013616fc07a9427107a234c2f1843110cd03d601c8091012a1fe402c80d300162bdc0158afa81e3016407a8091ab72016601c81a5012a1fc4069800b0122082c1d1835300b2068c2a9828310cd016606980390016015402c409581e216fc04a80d30072002c07f88d3107a509c57c40ff81a6101c68440f581a600e400583890fea03d204ac039034a0aec01c81a501e216fc069800b0aa60254048820b07aa1b2204ac03900aa02d40d2809481e3034c02a8d1c81a703fc3fe803901fe069410182750b7e03c40694275807203fc0d2800b11a620f4a138b3100561fd459e40ff8bba03fc0da41dd91a6237441e881b284e12740ee40ff84ee015405a803904f203fc13a8835037b17640bb843d037903fe02a80b504f21fc4ad382bd01fd09e610185bf04ee101c1618dba84ef015405a82772b4e1fc413c41bd8b6e122c3ac87850876165c054850b037909e610180390016237440d849d2b3200ac15e8c8284ef080c01c800b11ba206c24e8055016a36ec01582771b9d080e01c800b040600ac02a82790e520af4654427980aa00e413c800b040600ac1c48b3484f300e40d282030072002c0158055058636fa101c20300aa00e400581a5051e1ca414887f904f10a4602a8e2b0fea080a147c05507121fd45a042038bba06d401c800b00aa0a3c3f88dd31c36080c1e883a306a6156408785bd12de18ec2188df08233043c08c428f80aa38ac02a80b504ef17f43a9420380aa374c70d83d10b36080a135cabf07122eb2101c3a3121100e6273803881d32edc0158ba8813701541358afc80b3347c0158d0c807300e45d2809b1766016414f409b8072026c02a8bb504ee2af4074868b040503a639482950e6e1b440744277813600e45b585fd0df5026e13b8039813600e42ee8d090056225468d42738f0a02a40c6930f0239082e01c8ced005633920c0c5dd112903d601c8afb03ae2bda04dc0a70416166c0c080f50bfa026a105d13d0bfe464446885c101e303c42a984070862382a02ac0551072082c005420f8e160fcca47420ba4ea029a0eecb1b00562c5a02ac05503b904662cd86270a0e153426540558fca015441c80a724ea1fa41fd40558fca1ca402a81d70b3e16f441c820f014e4ea40838553041609cc13a802d1a12235408c8837129a30ba02ac8390fba003c70682e30bba0154053420f841e003c3f287e9276a0fea107c7e91072177434e82e30fca029c93a83fb00ab16dc0ba820f275202cc45380fd102642b4912803b25f619e427a84e100a908a680f852d201643cc11490ee85031774a3f81ae84f30af465d41139ae620146de40e98a562e94074811316e909de0298b9c84e70d4c1e886f284db0d4c0d1426b80723434aa28d1e84d3492416f419f8b4a067a115c393045504e62e1813884c3152c16e41738c2205ca12cc1770d7d092e3b6894e846300e4664405985c60162026c103009908be4a48084839b05dc4a840338066073210ed089010d083610682790cb9083624c912c83d3140c17241d9845e08b482241a38b7e068a0ebc58b0c4d068e1ea8018833f1d0c7d2925b0a5105fe5878fa5161504de87082eb22e103fe2cf859b194d03a65d2854d1755034e07a85e2803736347868e1a802f005c2ee81b300360b8c074805881a3154c25d401b81a21ff400d4079aa5205aa00dc0a7002e4a5c00d80ff01a6005c03c88350aa604bc0bf859f0926208413a950906e22344469802d117646543f487c31c321cdc09b417f8302124c3f48e2a826f3a04257867480f303fc00d817d01a60b8c02c80d503020f5c17e95088037177400b81b301fe504c069801705c601645d98b610b3e01e45d5827511a222ec00d87e9041901e61d9859f002e261c24b82e300b20a5c3f480d5176a1a2c5d28b7f0b7e09dc0a683db11a61abc9e195db232a195c48384bf0dc1006e2de83e506d20f0c0ba82d50fa22e9417b867500f2006c254826900421d74a5d93de81ff005c92340d38fea03462ee80170365032e33e85d109161e6203cc2d5128a00041854017814e0b8c02c947f002d019613181e080630b1c5e5401785c601642ee801700621fa41ec81b5032e504c4134031806206943a48755100500c61af82d502ee0fc40da83b90fa20bdc33f8674802f0b8c02c927505c601642ee8065034a16dca0988030eaa4bb436886d70196177403281a5100616dc97686d7002e1b443aa9413006214ac2b282e300b20fc415180d106d6006c372818500f2537477240d185c6016415183c30bba14ac2b2808303d20c440c280798aa60472032c0170bba00c40da87f52b7a17740da82e300b203a42958553033e09d404c88d300f21cdc06b8369077217742b282e300b20fc4032811d01a21e9c069807d258a05fc18340d383ae463a068c3b7049e092a032c36905c6019402c40cb81960344ae9881f06d607a200bc2e300b2035c00b40798b7a) (q (ReplayFast.packedGroup 6 0x357a0f8c00b1ac107ae0058cb083bb002c5f841d7801630020e9c00b15c9071e0058b1e8387002c61641bb801630e20d1c00b19fd060e0058d148303002c700417f80162cea0b7c00b1c2105ae0058d9282cf002c5d8414d801637a209dc00b1b9904d60058e268253002c71441198016379a089c00b1bd504260058dd681ff002c6a140f580161ffc6ae40f18fe6358a074c00b016e35941f08d5d01e2356c762884d127a1fcc3ff8f3b1ac634ec3ae80e881e3002c05b8d650b8e35742fd85f9035634ec3f98d6307520b0c28d8ccb1a561de40748e99266a030409382e510861bac30e8bf281d302dc6b283a90a3634ac1618ccb23222134443893d12da0b249f9834503e22fca05bc00b0fce357201cc0152ab200e4067871f078e02da069c54f105503462fa8596802b00541f583c704c605d4407955903f60d943bf8688802b1c7c00a80b78776010e06b81ac80731bfcaac40158e3e023c131801500720a3402180b680731aac367802700710056aac871f03f6098c04780152a9649dca9c886503a64d1431c8256819f098cab291b6819b202c0248526818f1bd401282b4816b18e49a240a789f623d204fc7b50f6e0a1204dc00b163e55146ef409580162f22048c2d704c20244112844b22b9024622b8e96811b002c629407b8016561203cc00b190d018e17d80e501da3fc202ac00b236a368a029c3c724e620b4145402b8016511a00cc00b2a8d005e2e58596801f027c005c0170016015400780b528fe0232007c00f0032018c2df802b0606355a007c02b001e2c1200cc02b003201e4031800f012a491c0bb8055016a16fc015800f00163b940298729012210c40038541018616d403d4091a8323192029c055016a16fc015800f00161774295818300a61fd403d405381ae05dc22d84a304b2014c69640798056003c04d8b0680c7018c015c0a70056003c140800a8057026c015855305fa03ea029c263077615b4103825f110a03440d7402b805616fc066800f013656f401585bf0bc6234c8ca805302fe0244067800f2b7a16fc2f188d1126a3c34048872907b6576c16788d5106e234c435851515d2043c1a583ab129a01e439382ed15aa01bc59181c706da07aa048c00f03b900ae04d800f00aa00ac1c480fb284e20f4469856709e610c42364053801e026cade80530b7e178c469883d284e014c007809b2b7a031c0488b17019f1ff459840918136024407d800f2b7a014c06385bf0bc6235441b88d3232a002c28a8b1b021e253456a93fb11c618da048c00f013656f402980c7010a16fc2f188d3232a23448c880a70016033c58b8b33121e0ebc0a687c315761aac39b836305d203445708b3129960b1404840d182ee0fac13183bb23aa0e7c05880ab05b61dbc2608020819f14ac00795bd0b7e178c46a883711a222ec49a9191001614542838b1b121e043c135894d01220d849f0893a80a7026c015800b071203ec06685c12b02014a015c00f00aa2cd40158b40819b16843e685e2818f0e8c136409b8fea025600795b88123003c56881d715a90236923800f80aa02d4005809b28fe003a00cc5591aad003e0638019002e0b1c046800f18d1023604885bf018e0f5404a88d1126a1f5437582c70592234c8ca8019002e20d40c18c690032005c02a80b500160f1c1318589016602349d781c2811b023469640c78136069400b80191a75026e27385dd2b06026c00c801700c6031c00b801916e9031e2df859f0032005c24988351a76355c2ac840701a62342061c48b2461026e00c80170302358a04ac019002e101c6ab40918032005c031c0551ac9014e02a80e88033015405a80190016014c1fc809a8033024402983a306a6015405a85b702ea002c00c85bf093a555c44786eb115a101c0318ba50baa122c77280d7086213ac00384d880c700642df8053093a223c456840707aa02441a98055016a002c41a8553097a1bcc6c58e170bba018c5d2401980320154063802b1c55006600c80910186002c02a80b5002e0252061c05517690256ac080ae8033014c1d1835300aa20d406885bd018e166c015810f080e046400c88d311aa237439b837910d620dc40d82ed02ce05ac093822d188238ac02a80b50016162433180950d8a1b5c3828842812b005c02a81088123014c0c7823480a702443fe80530aa60bf441a4053819a0ebc015859f012202542df85e3029a234c8ca87c30e821cec07881a5174a16fc2f188d1126a46443d6805302de0f8474c933527e63cec0dd80c30252195c34d80ce81e3024404a80cd0b3e16fc2f188d12322243c01581a51749033604880cd0fea236a066c091034a033404887f5176503360488095019a20d42df80d311a2101c187830c81a7174402a80b509160ef42db8175232210c474c8007087a14dc0608272819b002c25e8493121e04bc2cd884b1b1620dc9fd889f185d0246048800b00aa02d404dd47f252d0246048802b1b7502460058055016a024404d87f1022651fc5c5409b8016024404a85bf013636f42ac810f080e234446a8837129a304c15394cb1715026e3f880918122026c41a8dcf002e015405a800b252e02be2ea83f107961ec42db8175091610c4772843b0f0a165c057813d0e2a1cb4054850b29021904984409b8122025425e802c8123002c94b8091252e01542ee88030aa6) (ReplayFast.packedGroup 6 0x3c17a81a5046201fc049832300fe0bd40d281a300fe0bd400781a500aa1f94218830f01260d4c05780db85860a32057c10f0826156c3a185248127003c17a81a500aa1f94218830f044a09b4147826b021e104c2ad819e811b0f1cab5407f80aa06f417a4019829a080c14180190746043c2ad896e80ab0bd40d2805510064ed4015830680ab10c40468ee50a760234772813d00b60bd403f92ff001e5604057850303420dec06b85b90f6206942ea81770a82165c24884e30126198c371828901220152046c2f5034a00ac11a405b85ea069406d838b07e20fd4218843b0232016c40187a30f161e5c125866306160ae40ce819903d1016e06d83f105ea069404680db07da0bd40d2800f02320dbc07b83f106b210ec4538431261e0e341c5805b116e142c3b6812107d21e7439a411981b60fc417a81a5059a03dc06d83f107da0d6400788a70862049207bc0db07e20fb41ac843b001e229c218930f07ea0e2c17a81a50232200c3c987a104960a2449880f703da094a08cc0db07e20bd40d2832481b710c406d82f5034a003c08c87e50641046608c80db84ba0734024803b05ea111400380db030e024206dc44504fe001c12e81cd0082012401d800f05ea06943c9843b030e056c4dc80db0cc613a4177880282b70bd413f81cd08761e840208047034a1a341999581027e0ca43348803050a056c1fd4333839a00ec3d0804706663b941ac82528667065c17a8445000e073401d818700820e3a13fc1cd0076012412e833300820bd40d2800f030e024434880db01ae0b3206dc57506de0b5c06d827f088e1154818418782ee137494f818709b10cce33b80731cba394c2268e6084bb0ccc06b81cd008e00ec17a81a50f461e7c12e82cc864b1a44166432385860af2187c0ff04c20a5c1878112864303fc130829702261fc4187c89102990736007956d05ea0d340c38431000e073217ac1b5001e0c3c17a831527d6211449981b50ffa0c667d2816e862b06d43fe817e862306d4187c7fd016d08c61878230834709ac16181a28147028405181d285eb573417a82ba861f0b0c112430d830a483c3e041e59b56028458b405b80b60792185c6d70ae10c1e3f28234856f3b9406b8863066e0ada133c35d083905b60b6834b059e099c7ea43038e7a0a3a17ed0f7129640ca16cc3c105b21d3c18542fb8e4a182a17cc53729550bde0a2812d173506060c0835706a235aa0c0cc09069e2ff20bec64711f1056e1e486c7068d035606a8db10ffe060206ac7ab0302005459591e905ee381406a8dfb0bd6539c05b8d8306ee0b2461340d59bee0be470183a90302005459581a7173a0bdc70288910586146c06a4015830200543f98e02802b005405b95451bed00560be83f9035a056c41e8889002a123406f8d8282b753346fb40159bf60bdc70282f91c060cbc05b82c9058e309c64e836b058651e40ad8d01127200547868d8285f31fcc0c042f78fce060206ac0b71a0203546c141cf8782073a179c3d5127d0b462868120843355140f5c1eb046a1fd415d41eb8ffe1fcc6e740e9a81e232a069ccad043203a45b082d103d60bcc64480d3034e074c3f38cb90b860b245e58ca5299a20ec49a93d90eba118c1fd40d383d6069c1798c89016e0d4c1d180b703a6042c65280850a9e034c86b807106ca2f2a179c1a903d50b460748b6103d60bdc0f580e916c20b440d48c8885a30b4441e888901be31e2168c1eb05a21fcc65b42d18e1a21c2074ccad01d2074c1688c891fbe212441e94cd19490b463ff81ea81d307ac07481ab191103a665685c503d60f4c762884d127a1f9c2f582c9197203a45e594e70fa60b0c016875d08c6315210cccad0a9632941798b610b8a04bc283821903a60be46448fdf05a2212a17cc1ab03d508660f587f3196e08641e983e119121fbc65c42f383d632b417982f7834e074a179c1eb194a158c649854b021a0bcc05b87f3196e21c441d883f126a20dc17b834500e605940938131035231e464487e710ba106c65c42f7821a1c9a179c1eb194a04342b18c9327ca06a441f8c89106e0d4c39341d383a61fec57342ed809a165a0c9c5c707c21df40c942e99d62329a172c5af24c5022e172808b02c2057c7fb42e5a01a43e40ae90c085c7304c5f48c0b2a8a2b2a14cc12f02622dfa105c12310120e641c380270d563bf207ac2a30ab60a4204dc14d013603fa078c2450d3d02de10580f10532356c07a8b750416355c05b8d650b8606a40d382e31a762c1469594cd07aa20ec15682c7126a0d5c63487d505862fcc375955919950b8e14c8d5b0262153c07a8b75041606a40d38d3b160a15fc3e5429984161f9c10580f516ea0a640d38b048533359407a8b75041606a469d83d5053234ac6ab82ad06ae2fcc16188e319950a661a782ad1aad08662e2812f053103d607a80e90431002e005889885c3002cabb42dd8016548a16bc00b181d0b360059336857b002c68b42bb80163892153c00b1a510a8e0058d768543002c6b7429f8016365214dc00b1b2d0a5e0058dde852b002c5d1429180163622147c00b1b710a360058d068507002c70942818016385213cc00b1b8109de0058e1c84eb002c5c9427380162eba136c00b1b9509ae0058dae84c3002c6d1423580163722116c00b1aa908960058d388417002c6ae42038016))) (q (ReplayFast.packedGroup 6 0x26e07680e720f501d603a800a80b31c9401940158826002e00580590ffe005400787f5013501660638260802b005402c800b018f1fec6d2405983560056015800b0ffa0982005c00b0fce002c00a87fb1bdd0056163800b00b20344063801502cd016600a82c700b20b0c6254059818e005402c83d5058e2d74649947f191e0cbc18981090251031e06382c3002a03ba063c15b002a46a4163851b018e005464986ff02b646a41648701178101660ad8015058e325200ac15b002a05bc6f640158016005406880ff01660164a09852680b3005406880ff00b2351400e82c3198103fe02c80ff02fe03fc00a80d10752045c063851b029a0b245a5411787f2005406880ff02ea001c8d295c281ff00540688175000e002c10a80ff03a2052c06381a7234a0b541ae826729c23f4408b873702d652a449382c300a62da410086c082d716942d48dd48297085407f801501a20ea428d834f029a2e545c785a90d220dac0a5862481ff002c00a80d10752016407f816b018d03fe02c826f058603fa0b5c51b034e2dc200ac16b018e18a42d68889107a00544448227001505fe1648bea82d705ac0b7c7fb001505ae02c80b70592307c0a4c35d081d01660b580d102920e8c0ad816f1bda2e5c2e382c303f233dc02c80c682df05240b580d106ea2e441d185c7058607e467980c700b237820b5c3f905e20526005816b02920f541a9815b055a378a0b5c00b07aa069c18f80d082cf069c5ae415b8fe6002a0a6c1a7001504a61a780c680170fe4007800b064200aa005c7dd029a056c0054081869e0f541d4831f055a020428b82f30252555a0adc375052d05260d380d08213002c1d388ff0586001c41d893523220b2423b80ff234a46d45e087eb03f6325c261820916b903fe07f80b719822fac62f87f700710056a4395fb021205243fb80148293521c6ed8f2b1ba900560508014828b024c834412b86aa0d446904113894a128486d40ef858e312a068c0d11646071c3fb8b2081a32c840e380d110022c4a068c0d102262c92068c0ef01a22adc1638add29862c82068c2c315e60b2456680d1058e031c9828adc8227071c3f58b2081df0b0c57940d18f72468c28d40c785461fec6bc4055818e10c402a40bb8d461e1202ac32d267e031c2a280550122150405d801925363be406884290032030c2db81ae81a304ac7d18fb508aa398205dd33f0a8a0154063854101220cb405d929b1df210a4003811c81774cfc2a2805501220cb4034866d23f2035c1c781f726ed0156336832d00d208448fc933f00aa031c0f78127293a150408980ef034e07dc06b8177071e02ec8f784e3000e0342077c12703de0cb4063805500d219b410880ef1afa0dac1b68d49038a36a2077c1131d760d143fd87f306d60db40778b7b1ad235ec08dc5c7028903be1a280ef064e21d44269335172903be1b982cf16e203bc6984113868a006413a811305460b8499a884b06d621cc9f880fe80ab102406387e500aa1f9c0d940558fce0152063c15b0fe60cb41ac815b00d2082c0639491267e151447a84810cda05240a390a3034e1e2c3cb82df050a108caa5838e818f4cfc2a288f50902031c19683590cda01a432181c10292051c85181010426047408d40c7865a0d642a292b10fee190c196835925c6051c851947f29863f1c063415ba67e0cb41ac802b028e035ca3f94c306360e3a0a2c3a9062d04ee3f287e70055031e1f886f9018d04d6131820e82531c9434d8765109d03ee0e882d881ef049c09f82bf01f503be2e38316812b04ec15080ef051d00d601a87f1005501e604a8078806b00d414f8167001e080c07b802b097a1f9409440f780321ac201ac18f03661ff4015c03507f207ac07b802b028a05aa01ac17f030603dc11a83a3005605ac1e78747110e21bc0ad82730a3600d484b813482b700ac0b580f702de1f740ad416f805605ac0b780f682ff0b0c11a416f828a0aea0adc135097a015413b40f7801e02da015c02b036603dc3f48135001e02dc15d802b04e6056c9b98849232a0c620adc0f70fd204d415d802b04e6003c05b816f03065234493831881ef0fe43dc81ea805700ac3f4802b0fba08d4007815b016d03d615b802b81ee069411a802b034a02bc0b7800f026a069411a80b707460d4c1ea8747110e24d444588370b86555c9ec86eb0eba05fc0fd80f5037505fe1f6833f0676065c19a40f782fe06d400780b707f203da0b7c409046a0d9416481ba81eb03d40b7415b85760dd40b74145902a05ba077c0ef003209e209ec2f7028a3602092c09f261104762d7848b002d046606a8bcb0d6e30fa07bc21902dd03d6087854f129902f605e81b4819312f4057c0190c75024e049815d02a63f8a049d06502ae3f8203fd01502a6400a03dd2ff26c9016e86d815121f9006600c87f100a9006602a87e50862016c17a81a5001e01fcac094c300f61a4400c407b861e01cc041836f05ae3ff404a8225021e0a3a00cc00f05ea069402a807f0fca10c4a3f830f1dca04f437f94c32b02035c1f8805b02ee032415a8209070a0e6c04981ef061e049c26c94370a8e16640c58019048a047407a855b045a071414740198f4e1cdc03d8019069e0d4c153407b844a09b414788150541006603d82dd07fe570400c40938dfe15ec9589437031a503c97f809080ff) (q (ReplayFast.packedGroup 6 0x1cc02b80ed01fe069c565813518263cac4228933027205341e082e2829b098c1f68177073e052e9df888482730b54aa28be8826b16c412c83c9018204ae0a687c88183030412c40ff80621fec03a40ed80ea03b407ac7fb006103b6039817700ae036403a8073034e02f40b894c315a602dc2d383532a8a30fc3f08475188101d603c807300ea015a05ec073017a530c0d140bd817a0b141648c82817b02f460540c18db2072205ec2c7178a068ca61807280eb02f407a405780ae01d40de813500e501d6166813500f1015e039814b00ae01cc3fd803104c609c4218863b0346070c28382c91ae237442a7813880e70b343fd818280c706140174057810603b40958477009603fc031815700e6393402b903326ee40c4073816f206a40dc2f884ab120101ce03a817b00e501d60ae836f024204ac02580ed00ea0b240b386e7159e023c41540759b5630246d98b15076a01d2039c15d06de048404180ff00c60304095804b03020b240c78073002a1e9481c81d911d9063e6de8b1703ca0ed416588fe830303fc0c081a30376302a0c0c7a300e5059e0dd81a282bb0dbc0ab808301fe018c095804b08ee0f0c0d3823d02ba0b240c08e572072059c808818f002a06bc096818c831f2d340968bfc830304ac0ab817b0ff603520aec083025603fc031815706de069c1e1823d009611dc0ae8e532072059c0bd900f1ad604b45c2415d810604ac07f806302ae069c025847701da25840ae8e5702ce40440968b85002a063a0b3c5b302ce53c20aec04b02f6039c06a8b85025a064c3f28db481ff06040ae812b0096020c0e6803101d203542fb80fe839b13fc0ae418182ba13fc0d1415d82560b3403c94c10a0504ae0958157859a052e03c826304e206ca095c4f70ff600c40c1826301da020c0958271035904ae0f080b300ad03b616b87fb05ae03b4018818304c609c427b85d3035903b60a5804b030203b40708345010657d4095414b830205ec02580ed01c20b5c1a280832bea052c60580150bee40e20a5c2d701c20d14afa818102f6012c076808306a235c44b084ff207104ae07f81af06a2302a07fc08f039903b616482d7069e1fec60140e181fe04ac5fc834b17d1026e5c482c916a1018e07087fb0062018c0c1826304e20384076809b028e157c33e81a30862023a076c18300620e3c031826304e206b40c2814b01c2054c2fc867c81c3003c100409b81364042031c06f01c203b41c780630cfa05740ab81d680c717e403141d7a1264b2c84e4063805601bc3fd800f0406018c11b81d706960772101c06f0ff6003c204820185ae0dbc03141c78992071a0f6d0851fce056c84341e9a0b205f482041cd802a40ea0e3c7190121070e6208c0329ce2d420e0d07f210e05f484241bd8fd600c20c1c955030500c601882c9058a3222018c031182106ee16487fb038506be5ff82c91ad9068e6dd82c9185d06860309300833f35c40968b88833b3da48378e9d23cd0666073903480eb023c03a882a831f2d3c0c782c9170d063e3ff8294831b2e943fd82948317199436541119ba2370c05b8b89022235c20c3d16501ce45fa0c1c1291821002e227800a82ff1144005417d889a002a0bdc4ef001505ce225800a82df1124005416b88aa002a0b0c5550015056e22c800a82ab115c005415188a6002a074d37701d105361c1822a816b1c3c05a41438c3605ca090c7f3001d045e04f872e8227027c9db40ff86ae0d4c1a78be681f34394089906681cf111c00540bf9b7602dc6e79545163100663f380191065026607782fc811f156c005408b92562c6202ec05d01f2158c03584fb0902012401080bf2ada16cc0d39291011e172404587a680bb03e402e88de811f03e40a18779252101761fb80f900ba0d94047405d81f20174047c1a729e5017602e8779034e3e4a02ec1a701f200ec090805d252217242b187a70b6603e401d802101171d5c0bd84370a820a7404f84950b2d01ce005808309de156c4bb404b80e6002a017c08b022d000e8bd845f000608fc325925700da012c047802f02aa018a017c08f009602648bd845f08c2000c11f864b24ae0bf4076802e811f012c8bd845f08c2192c92b80e7011e03bc33e815f02c24b2c7ff40e7809645ec22f84610c96495c047867d02be05640b0814b2596026e0728fee811f023c025d17b08be000c11f864b24ae0e3c02580578136578a025d17b08be192c92b84610096015c07680e72b29015e02b815f0299015e7ff80eb1fc1012e0258ef90c96495c8bd846108be041c02b80ef01da03ac7f4815902b5015e0cb8057251a0a94182408f8096192c047842e811703fc045408f80da012c047802100023be48bd8461000608fc3259257098e054407f8167011500be000804b1df245ec22f8461000608fc325925700da018c7f2808f004210bc2638167005e045a0b3c10125e5056e8bd864b24ae000c036815b1fc23f8c0cb84312521056e0a88ff702ab065c945843121210546047864b25d200be01781d122310536af795f282973ffc0728fec82530b241608cea81a300fc06841178116185c0a981571ff903be07781612be1042eaf5810b02a60574808410ba1c2430c0ab8ffe81230244240800a82132e240978dc281ff05440ac8155200103be82181592021034648e817d0855031e085810d18c5) (ReplayFast.packedGroup 6 0x744424047801e158c00340378cda084200fc00f000200ac0d383c704c64bc4145804702cd007631c86410f4d005e453800f0036017c034802b000208141b783c7034e54142fc801e80030414007801b03fe07ec2d98175002e000400e80370f02029430d85cb022d00de00783c70b6605d43d985cd05da18aa00ec00f034e006c0fd8001028e005c0ff81fd0056007441687e725e211fa00fd2f1005d007600785930b1a006c3f983c704c624548db81410486090435186df003a12dc0c080908003003c00b801b03fe1fcc0fe86a9078e098c3b6800100a6007c8db814104be4b3200fc01b002e007c00080b300c600da000c1fd078e000448a83970a8e16ea029c00f0b920f1c2d981750b2e1e14168882d2a09007e0fe86a912b1005e007801b03fe1fcc0fe81fb0d520f1c0d385b302ea005c2e4855f003e01dc078824904821e9c88e80530c82143404f8416803f003c2e485b302ea4ea400f91f505a2161c2cb4077801e005c2af85c9003607f435482630b6605d401b8415004214342a484d907224812026c4fb001d00de007855f00360f1c02691d3000600dc48a404d801e157c2e485b300361fcc0fe86a9078e098c2c0800701223e2c346911d00a602ec36f4017801e006c0678016803b01dc9d44017809a007400d8017012e029e2fd800e802f003c026801d003607fc3f983c70b6605d412482410f4e245488e864101661b7c04f86a3002d025e00781a703f6051c0ff81fd078e098c0ba827d013e047401780970122474c91440978b02160c44d404d80361aa41e380f1047e091c48a80b3009a025c01b8090812f029c007404d819e003a00ec00f034e006c0fd814703fa1aa41e3826302ea16342c7804d073e0aac154809701fa54149d48037003a03c4123812b019f158c47a401d80a200bc39f85848037006c13180cf003a03840d7825b0d1a0acc15787930f0e0e2c496868881c3003c00e80cf00a2006c0c783c704c6069c07080e5022203f41174111801e16cc0ba92f281cb1d6400e40e1801e16cc0ba802f29e214343b44063801e16cc0ba8264803b003c06780510036063c01581a700c600740a3863b01ca0a640704063801e069c0c78147005618ec0678051003604ec03180e101cb012ca76805680c7003c0d3818f028e00ac31d8051003606941e3813d026204bc0df8b6f17021cc42d48063237e0d22070d00d20260384a768160819f003c028801b019e17ec07287a10121039600793a9078e00dca8240cf801e00ac0c7836f0d52014400d83c704c6069c06792f1051605041268091082a4c7421a80e50041033e007802b034a0f1c0d392f1020a13dc06741058ff6003a067c0cf03e501de007826300ee02cc9044077801e158c1e38193009202cc14940518bf2003a00dc00f0bf2063c015801b01c21aa48d9800f0056063c00d80e10ff61aa41a28415034a01dc34a802104aa014407293a9119d0396007800102ea03f408e88ce80a3003c0ea80010b66172c1e38263034e05d42188433028e06141c5805125e203f48db9209082d014600783c72a0a0414143850f01c900de02888cf2239006e00d81af0d52013a00dc00f04c6063c0d981af0d5210540d2802b078e069c2d98175028e0184232818500fa00841c88433006e0acc979850f01fa039438b83cd0c760a6400d40e58d2615aa00dc63b0266006c2a790ff220e1474862401b8c7606347629191109a221c49e801b12da044201bc00f0b9616cc354873f04c606141c8841500c2008403e8465034e051c31d821504de05d427484e30dfe165c287868903aa066c14c81b5006e153c88180e5213d06d684d80e521f906ce1f994fa835f063c0158056835717dc00741a58fe6003a0c9c00f0ac616020c7c3eb04c606163ec82b0825704ac00741838c72203201bc0372281060600785b302ea12d42354171a412003a0b3c263278246da0aec1b70c6a0bec8c34157842e08dc10f402b8ffa06ac01541359b761fec14740e3841a127c47840db810e0544073911e8193032406d943302b645da06dc16b01c642f2064d05120ae054482440afa2ee45640be9170812b02540578fa102b63952057c16b02a2397a04ac1351cb500e60a7906c806b004c01c400f80561ff43f281b3001e00d40f8822d012a0a9ca8d80ae812b003c01a81b30622055ca658230806b06cc05780350fe2057201ac1b50366055c04a803505861fc4a6582bc812b00d40d983750fca0a04197831502ae532c06d40358fca00d404a81670fca06cc01a809510b20324140416785362244148409583661f9404a415d860609b20abc1a500e905360bd80d4829713643654143a2864524005903281db0b4c076413981ce05cc2fc904e826b3e740aa8fb2825717ec04840ffa63e14c207bc0f722be056c8b140f782fe002c8be40f582e605ac8af40c7818e074a076d16d286e4412060d0431032413a05ec377016d004e1b2871f028607ec009953b06621a0c12f40798b9246443898e98806300c43fd807880eb01d407a80ed059201d403981a7017a530c58c40bd81da0b2403a8073017a03043fd8dcf0b6209641e4812a818301cca6180bd01da0b2403980570182373a05ec073017a05dc02b8f2b108a24cc07b814b234903de03994c3017a0ed43dc80ed00e6015c05b835501ee3b92076c075017a)))) (q (q (ReplayFast.packedGroup 6 0x1a4001821500ca01b489d88d900ee01fc0b5917b204101fe89b822103c501de89d81510476078a036c06126990196034801f042a19e40d0806500d201fa032c21500ee007400186610e321e844dc847102ad010e04f8423000d000e00182151cf2010c336937b1dca01b403281ac80db08540188003842a01b4049934d00861e84001875a8127085400f806900da010c3d0867900a24c040484043842a024c02180a3820a3e62021c215012601a400f801d0cf2060c764811d00a218e49a593111cf20fac0368069038e1e1c0d28063014602a40d6804301c206c41fe85911025028e08081030679024e10a800300da01a400f8239269a4c0433c4003800601da046c105016d01fe02880908073042c075803880ef007474e817080df0764043404181fa543c934804102e1017e1618d1c80b700dc8ed40398126051401c8fe8804f007c02984c52796009c008800d05f100f60038052806740cc2539042804f12dca07400f820a0532005c0a7001e01442088139004e002c823401d803e01a4931400f839600cc01e805f00b601a4067800f008a01bc96c801c80df01a4007848b003e14dc029405f9f8a3e4431e880c80b7029c01e805b22ae014407a405b92e600f4019843b00b650dc405923b21d6053c884405ba476007600e9174807b00cc81f90550c7a109c31e95fd019d00ce01e903f00a2413c0a890470066416c0348194806701448278151208e39940e5803311d201a40b38972806701448278151208e1c940349215204601448278151208e399433781cb211e10a440584271fd60034802860d0a320bac0198077042a086c06a80b726fa03c4051403d82aa00f402f806f12e6072c02d406f82aa056c0e5853500de06ac7d3811c80df202c213860d035603b202fc15502b6029c8b6405b83563e9c029c0cf023a011421686110c1a07d201ec1550cde03dc0d59156802f016c00b806f00bd005e02d807f007a005c029403d80b6023c030846525fe01f401e808d016a01ec4748171014e036c0d2827b020a0ba205ac46500c24bfc04ec17100090236846817d210501fe0b0883480bf029c02f40539cde016c0f48e7100be109c405860d2012054c029901680bf017c8bc815b2095017e0a8816b20b1005e034843d002d016e2a5816100b601a424587a1106a10f402f86390c7a04c202fc54b00b648a4034820b0a96016c034880d00be007c0618541013200bc073816b263a410202fc54b00b600fe03092ff00fa00fc0b8405b80be1984041847b04a20184346805b25fe4c3c40680e7024601fc26e808d212a0374835408d82a6057c02990fa80ff453c0af90e680bf012c91d90532082039c053904a80a7014c0a5405ba28e05640af91012662437a02cc15102d601fa027c4c5000900ee86d817d21c5009e8af813922d9008e46288d9204900160118061000a1f1c08294050c1e1e5c31f807c8047029c013805100b10016082804f0c1a014401380a70c8602440308443015e1914311805f000e0534041807d25fe4c3c043803b0382085401181a50c1e09bc928885110ae20c4002808f00c61e2c3bc865f026a051c173834f1a4d00162a381b71f3a454c88190e1026e14fc28e842101e6045485d809d0009013e0828027014e01440278059a81e0242027c14d014e018402f800700b24a9402792ff007a0694307805b0a7e0e1c48a938480b71b7c9a284b280b3009c053805100c2016c36f86e307920344041807d007708540578023007a00ec02c405b80c2185435186a1088644a49948083261e1194011803d042a02bc02cc08700b245cc87091530e4a14740194059811e22740be915b00b2436a013c04700be029c02886ab000e198431c87190f2626e43c38215034a018c3d0860f0dbe02d434c86a3281e079c0778061049e092401391290b2e4ca42a0814d261e008c04680870086016c8a7914921aa4534392808f0065016e0a6805b0286023c0a04143a2e645c489a865b02b903be0f381431cea165c2a0814d01dd05be00a808f22a5059e0298264828334241618140828f450c8a5817d229101e649a93f30dd601e2057c0af030e05440b791608287050c0a381730331051e818816b228905066dd801501a9003e172800e827304e4007413d833a003a03cc079001d0346068800e80bb01740074133a3ce003a098d06f001d047608e800e819b0334007412f8a4e003a092c227001d045e0fb800e822308f400740f18702003a072c233001d0386784800e819f391c00740bb8b92003a052c1a7001d025e0d4800e80ef13fc007406989ee003a031c7ff001d017e2fa800e80a717cc00740478bde003a01bc5b3001d007e2d7800e803b05ac8be401b801e172c34487bb04d1005e00d8017003a412c0b79058803b05fc0b991788037003c24584f70b5e006c00e80371f9a45e47e7816b003e460201bc00f091613dc2d7815b02aa3ebc8b98fb1003f14dc8e1401d801e006c27b904b20b20544829855f2385006e007848b09ee16bc008801b209641647378e7102a2047417c90528037003c24584f70b5e006c7e691791f9e04740b582f92301006e007848b09ee16bc0ad81551f5e45cc7d882f90239005e8b3904102aa456a000c00f02ea098c1e3801b0002005c00f9505105a00dc1f5880f040e0b6c092839f0b1e246c1958877008e) (q (ReplayFast.packedGroup 6 0x260828dce8003007c1fc81ad020a007c015800900220074000803b014e06943078431020a012c06a817b00a20034037808f002a062401480c0803b0414008813b00560694180810501aa0f4c1d485a90446011c012851b110e249c0168747117e1f0c1b2946b016d0046032803107f2007402b4009820a04ec00f802b0006069400480590092171c1d482c303f2013c016801d00610026082801f00d204ec01b802b07f20024218863b007617ac05980b700b601ac21980208013041403483d300a20fe403c85d30076002405b8747110e0044013403b858e019a015c3f9035a04141638b61020a0fe403680010ed500961fc80510021007e03181ad020a00ac039805307f604140158053034a373c644813b1ba22e2401d802d003e539c31d8009004a36ea01dc105005606946e7803b0006010a01dc105005604ec6e88b8906ee07ec1b280b70d82249c49b401f820a2e2409d8dd10b8e0f84016819f296a2124425884d232a20dc49e8f3b0eba01c4021801f00961a546dd85a51f4a4e8c05b873706d600ea00fc105005a01c4021951302ca0d146dd85a5011e4e8c34a801e80a704140158b89027637442e383e12752041c029801d00be00b40cf804300e301c445c4053820a00ac0d28dcf2752041c0598ceb26e6212403c8171116a10c42088dbb0c7616940294073820a00ac5c4813b1ba2014406a807b029a069400884311b9e22cc493863b27ce539c644802d00e624dc05b4073820a007406a802b034a373c2d48dbb039e01ca00ec175003901ee08281eb020a03540158b89027637442e383e100a2004449393e7191201ec218863b02123b14425881700ee36ea03dc105078e03540158111002a36ea000c001078e00ac354819103a20dac9788309292e217a03cc0690056174c00d40778a0e153c2984011a3220044487863a80df044400a405f816601ba023c10500bd00f60828dd0803f1cdc01d4015811e005200ec0d90001005600a80a700a2454a004c047091605d400f801d01e20bfc28684310011007621e830c803704141fd4013822e035c77280130caa011c03492f90e121c0c245801f086a0314105803d0036097c211801c80df0644000406d820a026a035c36b01f500c61fc803080cf04140694065820a255202dc0691db901660828c40809f04145f04049820a30fa022c10515a5010e0828c10807b05e4021403b80a21e9a01cc3ad02d9006608280d48023029c03c400d820a069409d800d1b16041409d8e1905863424008835706a602f46174011820a069470b813b1c320b0c68485c70752018c08d82f3024e1d7442181a2801b04b41a78e1702363862005c0a700a200e400f87a100320254048800b0076132425b8047001204bc008800d295500ee005803900321e840288091012a00f201cc0510f420064048800b12e50066005805108ca01841a092ff01060db40b881050c7606940448161093e0352005c7a100a200641b580a70076002c232907500c201f497f930f02661e5c0828005015e053403d8087043a035407c816f1d51002e01d80a700320dac05d87a100a2024404a800b00920b4400480370109002e0058051014e1e8404a803b017600641b68039003e4ea40d6878b07d2001c2cb850b003e10ec21e881304be02c4268403980a203a4048400b80a2029c3d08091007600641b5803926ee202ca07800b001e01440488f650176021c0f6810b04f6150402d806c8073014405387a1012a024401d80bb00320dac00f80070f0a165c9128541021601443d080a7012200641b580bb003e001c01d80390d56134402280950b2e15043c29225020a0db400f800707f601640654039803e014405387a1012a02ec01d80070b2e150400c836b01221e14912800b099200e201dc0bb014e069400c836506d61e84028858d0b2a164c3cb81050d4e01ac032803b025601bc033804f001501be2c985950b1a12e405c8045023d019e2c985950b1a0474033406d818e012c7ff406780a204ac7b28105034a05341bf84e5019a021c064804b05d63ffa01dc06b08ca41d403e92ff261e4a6c052809d099e0534071803b043a031a032c58d0b261654032811d0009019605d858d00a2029c353806b00aa00643d0806500f601f2032c0510256019490a825680cb164c2ca858d0239009608780b68033029c08280630f42019405d8051003e020c04a8091000e006421e811d08761434285854100ce009499780a9008a06b42168ee5251d019e245801f012213ac0338edd004200c2033c04503b501960418105000a06943d0800b00a2024490a814d00de03a408c40538a0e153c29040438f6a143c08e404180820472011c3a70045009e65c82c71ba1008e1da8dce8043007c142825f2629000e0328021001a10d421680650042019c070821500da028c00684350046009421f8043087a000c3258ea100a5009632181b8804718442164021842a01940518027086220d42118433008601a4105811d0042143c142810108c2000c03694ef0812041424588d9025200940d9868905620efc1f5813d0f0208a4011402180ca08540518027000601b4a778409084a008403b80ab006101de03282150146009c2128021000601b4a778409241e01dc409927303c206b203bc2152b35009e003806500d2122c023801f041601dc29b802680ef) (ReplayFast.packedGroup 4 0x6e1ed8038802f51b40894013814216ac1ea9259069e009a007c09700e9002e0868134800f00040018097022e10c4003801300e9001e00080970006045c218863b034a3b94093813b014a001c01e85c3001e00540058134801f322c0e98125117a01dc641400b9dda153c28380fe800f045c002c4310075000e00080970036000400180a7000e0294002802300160184987400b801e012c0058051012e40cc04c9043032e208c0b0808f002e583431d9029027e0c7402b402382ee0102002c00b000e01440bb8005001e047401f802f032e03842a0818a800b029c028800b0066020c2328c3100c205c403e80051231000e09d84310002029404b8029002a18ec0d2803d00460024001801911fe20ec422893512663c3444b80250e6e02b402740038012000c0728043126a013c7868149004900a600080970c76069402980750586011c01b802d0b860cbc040808d029200a2029c001014a025c0294033809600ca02dc6ab00b20232018c00d00620f3c2e74059a482077c0894057820a362a011c1050045014e082808a809f041405f4049820a07aa01bc105060100c60828d9a805b04144f6402b820a0f5a014c10519b5009e0828d98804b04146b84021820a2cc200fc105191100760828c78802b041458c4011820a2cf2006c105167d))) (q (ReplayFast.packedGroup 3 0x1c2401881a507aa004c3a3805b117d005e3558058801f00040038003014a006400782c703a6521c41e80671112560406f801c801f00040528097000e006400f8015073a0122002c0a5012e003c00c81a5000a002400f839d0029003e0528097001e069400b803500e9005e09d8019006200f2007c263009a06941f88ee501ae0144052809702ee003c34a803523da0abc381870903de015402e8017004602347728127004e006c19781c51611006e3d68b151ad616b400d40278f5a3b9409385a9004e00941ed8039102a2c5a013c32f038a00aa011c1a51dca049c00c808d0046004c0e28b0e80471eb458d8d730b56) (q (ReplayFast.packedGroup 2 0xd2c004808d002e3a2a008c8930269002e025800b02c500360258ee5024e04ec06b80a5012e05dc009800d07aa00444458837003605a4047802080370d5c1a783530056036438f8ac680230b243a38045011a1c7c090802b0cd60042009c26302760fc406b8177290e20f44228889126601d48f78e7d0e06) (ReplayFast.packedGroup 1 0x2000c003800f003200140528097001a098c772812707e2035c0bb8015002220fc42288371266002c03a91ef1cfa1c0c3848025034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38394 : (runProg 6 (evenMask 217) (s38394,get4 s38394 0) p38394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h99 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3310 128),Z6757,(R u1 Z3 1)⟩,⟨Z970,Z4434,Z970,Z970⟩,⟨(R u80 Z1638 80),Z5358,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2492 49),(R Z5807 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3596,Z6994,(R Z191 u76 76)⟩,⟨Z1128,(R Z4651 u106 106),Z1128,Z1128⟩,⟨Z1870,Z5455,Z1870,Z1870⟩,⟨(R u124 Z2662 124),Z6050,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,Z7360,(R u65 Z447 65)⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨Z2068,(R Z5555 u56 56),Z2068,Z2068⟩,⟨(R u103 Z2827 103),Z6242,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4231,Z7821,(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z5674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z6538,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3368,Z6800,(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z995 24),(R Z4486 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1737,Z5380,Z1737,Z1737⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5858 u56 56),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3656,Z7082,(R u8 Z262 8)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z1940,Z5480,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3861,Z7539,(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R Z5153 u56 56),Z1375,Z1375⟩,⟨Z2158,Z5587,Z2158,Z2158⟩,⟨(R Z2889 u88 88),Z6288,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z767,Z4277,Z767,Z767⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨(R u45 Z2333 45),(R Z5710 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6606,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6846,(R u65 Z66 65)⟩,⟨Z1018,(R Z4526 u106 106),Z1018,Z1018⟩,⟨(R u99 Z1811 99),(R Z5414 u56 56),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2553 113),Z5968,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3722,Z7177,Z300⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5072,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1965,Z5511,Z1965,Z1965⟩,⟨Z2763,Z6140,Z2763,Z2763⟩⟩,⟨⟨Z558,Z4122,Z7625,Z558⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨(R u99 Z2230 99),Z5608,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2964,Z6388,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4333,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5317,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z5738,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3180 u64 64),Z6648,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3503,Z6893,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u29 Z1044 29),Z4571,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1846 99),Z5434,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6008,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3767,Z7265,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1304,(R Z5095 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z5532,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,Z6193,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z585 12),(R Z4174 u56 56),Z7751,(R u12 Z585 12)⟩,⟨Z1444,(R Z5218 u56 56),Z1444,Z1444⟩,⟨(R u124 Z2276 124),Z5646,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3012,Z6440,Z3012,Z3012⟩⟩,⟨⟨Z928,Z4378,Z928,Z928⟩,⟨(R u29 Z1569 29),(R Z5336 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),(R (R Z5770 u56 56) u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3293 128),Z6714,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z6762,(R u1 Z16 1)⟩,⟨Z981,Z4447,Z981,Z981⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5364,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2502 49),(R Z5838 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z7011,(R u1 Z195 1)⟩,⟨Z1141,(R (R Z4659 u56 56) u106 106),Z1141,Z1141⟩,⟨(R Z1894 u39 39),(R Z5460 u56 56),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2667,Z6061,Z2667,Z2667⟩⟩,⟨⟨Z465,Z3825,Z7383,Z465⟩,⟨Z1354,Z5129,Z1354,Z1354⟩,⟨Z2107,(R (R Z5568 u56 56) u106 106),Z2107,Z2107⟩,⟨(R u103 Z2832 103),Z6254,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4239 u56 56),Z7846,(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),(R Z5264 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z5688 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6544,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,Z6810,(R u1 Z38 1)⟩,⟨Z999,Z4494,Z999,Z999⟩,⟨(R (R Z1760 u97 97) u106 106),Z5388,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2525 49),Z5868,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3672,Z7088,Z282⟩,⟨Z1191,(R Z4714 u56 56),Z1191,Z1191⟩,⟨Z1946,(R Z5493 u106 106),Z1946,Z1946⟩,⟨Z2731,Z6094,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z513 12),Z3874,Z7544,(R u12 Z513 12)⟩,⟨Z1383,Z5159,Z1383,Z1383⟩,⟨Z2162,Z5593,Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6360,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4295,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),(R Z5297 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5716,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z6614,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6860,(R u65 Z70 65)⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z1830,Z5420,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z5980,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3737,Z7207,(R Z326 u39 39)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5076,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨Z2770,Z6150,Z2770,Z2770⟩⟩,⟨⟨(R Z562 u76 76),Z4138,Z7705,(R Z562 u76 76)⟩,⟨Z1415,Z5196,Z1415,Z1415⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨(R Z2968 u60 60),Z6410,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z904,Z4347,Z904,Z904⟩,⟨(R u93 Z1535 93),Z5322,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z5743 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z6910,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z4593 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1850 99),(R Z5439 u56 56),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6016,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3774,Z7275,(R u8 Z366 8)⟩,⟨Z1323,Z5100,Z1323,Z1323⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5537,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2786,Z6206,Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4187,Z7761,(R (R u12 Z590 12) u16 16)⟩,⟨(R u124 Z1452 124),Z5225,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3021 u60 60),Z6502,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z932,(R Z4394 u106 106),Z932,Z932⟩,⟨(R u93 Z1583 93),Z5341,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5781,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6724,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6771,(R u65 Z21 65)⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨Z1712,(R Z5369 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7039,(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),(R Z4671 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5466 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2672 124),Z6072,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z476,Z3845,Z7494,Z476⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R (R Z2133 u97 97) u106 106),Z5575,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u128 Z2868 128),Z6268,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4251,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5270 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z5694 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3088 124),Z6552,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,Z6829,(R u1 Z42 1)⟩,⟨Z1003,(R Z4499 u56 56),Z1003,Z1003⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5401 u106 106),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2529 49),Z5926,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3703,Z7093,Z292⟩,⟨(R Z1196 u88 88),Z4730,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,(R Z5499 u56 56),Z1950,Z1950⟩,⟨Z2744,Z6114,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z522 12),Z3878,Z7559,(R u12 Z522 12)⟩,⟨Z1400,(R (R Z5174 u56 56) u106 106),Z1400,Z1400⟩,⟨(R Z2211 u35 35),Z5598,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u113 Z2934 113),Z6372,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4310,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1508 29),Z5305,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),(R Z5721 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6624,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z6866,(R u1 Z90 1)⟩,⟨Z1035,(R Z4539 u56 56),Z1035,Z1035⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z5990,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3758,Z7224,Z343⟩,⟨(R u29 Z1267 29),(R Z5081 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨Z2774,Z6160,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z568 12),Z4146,Z7725,(R u12 Z568 12)⟩,⟨(R u12 Z1421 12),(R Z5204 u56 56),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2247,Z5623,Z2247,Z2247⟩,⟨Z2979,Z6422,Z2979,Z2979⟩⟩,⟨⟨Z920,(R Z4355 u56 56),Z920,Z920⟩,⟨(R u29 Z1555 29),Z5327,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5749 u56 56),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3233 u64 64),Z6674,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3574,Z6949,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1099 24),Z4603,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u99 Z1854 99),Z5445,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6024,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z406,Z3799,Z7312,Z406⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5542,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6214,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4203,Z7800,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1468 29),Z5237,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R Z5659 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3031 124),Z6512,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z957,(R Z4407 u56 56),Z957,Z957⟩,⟨(R u93 Z1593 93),Z5347,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),Z5788,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6737,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,Z6793,(R u65 Z26 65)⟩,⟨Z991,Z4469,Z991,Z991⟩,⟨Z1730,(R Z5375 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2514 113),(R (R Z5849 u56 56) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3639,Z7055,Z247⟩,⟨(R u24 Z1149 24),Z4687,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1930,(R Z5474 u106 106),Z1930,Z1930⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨Z502,Z3853,Z7514,Z502⟩,⟨Z1364,(R Z5144 u56 56),Z1364,Z1364⟩,⟨Z2152,Z5580,Z2152,Z2152⟩,⟨(R u128 Z2877 128),Z6276,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4262,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),(R Z5278 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z5703 u56 56),Z2329,Z2329⟩,⟨(R u124 Z3092 124),Z6562,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6840,(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z4511,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1800 99),(R Z5408 u56 56),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2549 113),Z5960,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3715,Z7121,(R Z296 u72 72)⟩,⟨Z1200,Z5064,Z1200,Z1200⟩,⟨Z1957,(R Z5505 u56 56),Z1957,Z1957⟩,⟨(R Z2755 u56 56),Z6128,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z554,Z3882,Z7610,Z554⟩,⟨Z1407,(R Z5179 u56 56),Z1407,Z1407⟩,⟨(R u99 Z2223 99),Z5603,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2952,Z6380,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4319,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5313,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R Z5733 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,Z6636,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z6872,(R u1 Z102 1)⟩,⟨Z1039,Z4550,Z1039,Z1039⟩,⟨Z1838,Z5430,Z1838,Z1838⟩,⟨(R u49 Z2588 49),Z6001,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,Z7245,(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5527,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2778,Z6182,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z575 12),(R Z4163 u106 106),Z7745,(R u12 Z575 12)⟩,⟨(R Z1435 u60 60),Z5210,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u12 Z2255 12),Z5638,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2990,Z6430,Z2990,Z2990⟩⟩,⟨⟨Z924,Z4369,Z924,Z924⟩,⟨(R u29 Z1565 29),Z5331,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5757 u56 56),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3242 128),Z6692,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z183,Z3589,Z6960,Z183⟩,⟨(R u24 Z1111 24),Z4615,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,(R Z5450 u56 56),Z1859,Z1859⟩,⟨(R (R Z2653 u56 56) u60 60),Z6038,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,Z7346,(R u65 Z434 65)⟩,⟨Z1342,(R Z5111 u56 56),Z1342,Z1342⟩,⟨(R u103 Z2059 103),Z5550,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2820,Z6226,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4215,Z7806,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),(R Z5668 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3035 124),Z6520,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z962,Z4422,Z962,Z962⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5800 u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3305 128),Z6750,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3314 128),Z6758,(R u1 Z6 1)⟩,⟨Z971,(R Z4442 u106 106),Z971,Z971⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5359 u56 56),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2497 49),(R Z5812 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3602,Z6999,(R (R Z192 u72 72) u76 76)⟩,⟨Z1131,(R Z4654 u106 106),Z1131,Z1131⟩,⟨Z1871,(R Z5457 u106 106),Z1871,Z1871⟩,⟨(R u124 Z2663 124),Z6052,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3820,Z7370,(R u65 Z452 65)⟩,⟨Z1349,Z5118,Z1349,Z1349⟩,⟨(R Z2082 u72 72),Z5557,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2829 103),Z6244,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4234,Z7825,(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z5676 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6540,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z6801,Z35⟩,⟨(R u24 Z996 24),(R Z4487 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1750,Z5381,Z1750,Z1750⟩,⟨Z2522,(R Z5859 u56 56),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z263 8),Z3665,Z7084,(R u8 Z263 8)⟩,⟨Z1167,Z4703,Z1167,Z1167⟩,⟨Z1941,(R Z5489 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2713 113),Z6088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3866,Z7540,(R Z510 u106 106)⟩,⟨Z1376,Z5155,Z1376,Z1376⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨Z2893,Z6350,Z2893,Z2893⟩⟩,⟨⟨Z776,(R Z4286 u106 106),Z776,Z776⟩,⟨(R u29 Z1501 29),(R Z5293 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5712,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6608,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z6856,(R u65 Z67 65)⟩,⟨Z1019,(R Z4527 u106 106),Z1019,Z1019⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5417,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2554 113),Z5974,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3724,Z7180,(R u8 Z302 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5073,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1966,Z5512,Z1966,Z1966⟩,⟨Z2764,Z6144,Z2764,Z2764⟩⟩,⟨⟨(R Z559 u76 76),Z4126,Z7689,(R Z559 u76 76)⟩,⟨Z1412,Z5193,Z1412,Z1412⟩,⟨(R u99 Z2232 99),Z5612,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2965,Z6392,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5318,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z5739 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),Z6654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z6894,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R Z4575 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1847 99),(R Z5436 u106 106),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2605 113),Z6010,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3769,Z7266,(R u8 Z360 8)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5533,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2783,Z6194,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4175 u56 56),Z7754,(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1446 124),Z5221,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2285 124),(R Z5648 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3016,Z6444,Z3016,Z3016⟩⟩,⟨⟨Z929,Z4381,Z929,Z929⟩,⟨(R u93 Z1580 93),Z5338,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5772 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3294 128),Z6715,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6765,(R u1 Z18 1)⟩,⟨Z983,Z4450,Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z5839 u56 56) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,Z7017,(R u1 Z201 1)⟩,⟨(R Z1142 u88 88),(R Z4666 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5462,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2668 124),Z6062,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3830,Z7390,(R u12 Z471 12)⟩,⟨Z1355,(R Z5131 u106 106),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z5570 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),Z6256,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z712 80),Z4246,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1489 93),Z5266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6546,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3401,Z6811,(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z4495,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1761 u97 97),(R Z5397 u106 106),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2526 49),(R Z5871 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3675,Z7089,Z283⟩,⟨Z1192,(R Z4715 u56 56),Z1192,Z1192⟩,⟨Z1947,Z5494,Z1947,Z1947⟩,⟨Z2734,Z6102,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z515 12),Z3875,Z7546,(R u12 Z515 12)⟩,⟨Z1388,(R Z5161 u56 56),Z1388,Z1388⟩,⟨Z2189,(R Z5594 u56 56),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6362,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4297 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1505 29),(R Z5299 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),(R Z5718 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6616,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z6861,(R u65 Z71 65)⟩,⟨Z1029,Z4535,Z1029,Z1029⟩,⟨Z1831,Z5421,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z5986,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3739,Z7209,Z340⟩,⟨(R (R u24 Z1223 24) u56 56),Z5077,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1971,(R Z5517 u56 56),Z1971,Z1971⟩,⟨Z2771,Z6152,Z2771,Z2771⟩⟩,⟨⟨(R Z563 u76 76),Z4139,Z7706,(R Z563 u76 76)⟩,⟨(R u12 Z1416 12),Z5198,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2242,(R Z5618 u106 106),Z2242,Z2242⟩,⟨(R Z2970 u60 60),Z6412,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z906,Z4350,Z906,Z906⟩,⟨(R u93 Z1536 93),(R Z5323 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5745,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3228,Z6664,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3564,Z6915,(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1083 93),(R Z4595 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1851 99),Z5441,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2616 113),Z6018,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3793,Z7278,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨(R u103 Z2027 103),(R Z5538 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2787,Z6208,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4190,Z7797,(R (R u12 Z591 12) u16 16)⟩,⟨(R u124 Z1454 124),(R Z5231 u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z5654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3023 u60 60),Z6504,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z933,Z4402,Z933,Z933⟩,⟨(R u93 Z1590 93),Z5342,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2468 80),Z5782,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3298 128),Z6726,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z6772,(R u65 Z22 65)⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨Z1723,Z5371,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z5845 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7045,(R u65 Z227 65)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5469 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2673,Z6073,Z2673,Z2673⟩⟩,⟨⟨Z478,Z3847,Z7495,Z478⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨Z2144,Z5576,Z2144,Z2144⟩,⟨(R u128 Z2871 128),Z6270,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4253,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z5698 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6554,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z6831,(R u1 Z43 1)⟩,⟨Z1004,Z4506,Z1004,Z1004⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5402 u106 106),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2530 49),Z5954,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3707,Z7099,Z293⟩,⟨(R Z1197 u88 88),Z4731,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨Z2751,Z6116,Z2751,Z2751⟩⟩,⟨⟨Z531,Z3879,Z7582,Z531⟩,⟨Z1402,(R Z5176 u106 106),Z1402,Z1402⟩,⟨Z2212,Z5599,Z2212,Z2212⟩,⟨(R u113 Z2939 113),Z6376,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4313,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5308 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z5723,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6630,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z6867,(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z4545,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z5992,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,Z7238,(R u103 Z344 103)⟩,⟨Z1278,(R Z5084 u56 56),Z1278,Z1278⟩,⟨Z1975,Z5522,Z1975,Z1975⟩,⟨Z2775,Z6164,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z569 12),Z4147,Z7741,(R u12 Z569 12)⟩,⟨(R u12 Z1425 12),Z5207,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2249 12),Z5624,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z2983 124),Z6424,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z921,Z4362,Z921,Z921⟩,⟨(R u29 Z1556 29),Z5328,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5752,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),Z6676,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3575,Z6951,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1102,(R Z4605 u56 56),Z1102,Z1102⟩,⟨Z1855,(R Z5447 u106 106),Z1855,Z1855⟩,⟨(R (R Z2650 u56 56) u60 60),Z6030,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,Z7314,(R u1 Z408 1)⟩,⟨Z1335,Z5105,Z1335,Z1335⟩,⟨(R u8 Z2048 8),(R Z5544 u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2816 103),Z6216,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4206,Z7801,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z5661,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3032 124),Z6514,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z958,Z4414,Z958,Z958⟩,⟨(R u93 Z1594 93),(R Z5348 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),(R Z5796 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6740,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,Z6795,(R u65 Z28 65)⟩,⟨Z992,Z4470,Z992,Z992⟩,⟨Z1733,Z5376,Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R Z5852 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3641,Z7058,(R u8 Z249 8)⟩,⟨(R u24 Z1154 24),Z4691,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1931,Z5475,Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3854,Z7516,(R Z506 u76 76)⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨Z2153,(R Z5582 u56 56),Z2153,Z2153⟩,⟨Z2878,Z6278,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z757 80),Z4266,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R Z5704 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3093 124),Z6564,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6841,(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4514,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5410,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2550 113),Z5962,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3716,Z7145,(R Z297 u72 72)⟩,⟨(R u24 Z1203 24),(R Z5066 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1960,Z5508,Z1960,Z1960⟩,⟨(R Z2756 u56 56),Z6130,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z555,Z3883,Z7612,Z555⟩,⟨Z1408,(R Z5183 u56 56),Z1408,Z1408⟩,⟨(R u99 Z2224 99),(R Z5604 u56 56),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2953,Z6382,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u106 106),(R (R Z5734 u56 56) u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3175,Z6638,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z6875,(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z4551,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1840 u35 35),Z5431,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2590 49),Z6002,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3763,Z7249,(R u8 Z354 8)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5528 u56 56),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2779,Z6184,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z579 12),Z4166,Z7746,(R u12 Z579 12)⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨(R u12 Z2257 12),(R Z5639 u56 56),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2997 u106 106),Z6432,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z925,Z4370,Z925,Z925⟩,⟨(R u29 Z1566 29),(R Z5333 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5759,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6696,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3591,Z6984,(R (R Z188 u72 72) u76 76)⟩,⟨Z1114,Z4618,Z1114,Z1114⟩,⟨Z1860,Z5452,Z1860,Z1860⟩,⟨(R (R Z2654 u56 56) u60 60),Z6040,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z7351,(R u65 Z440 65)⟩,⟨Z1343,Z5113,Z1343,Z1343⟩,⟨(R u103 Z2061 103),(R Z5552 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2821 103),Z6228,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4218,Z7810,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5670,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6524,Z3038,Z3038⟩⟩,⟨⟨Z967,Z4426,Z967,Z967⟩,⟨(R u24 Z1611 24),Z5353,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5803 u56 56),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6751,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6759,(R u1 Z7 1)⟩,⟨Z979,(R Z4443 u106 106),Z979,Z979⟩,⟨(R u80 Z1644 80),Z5361,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2499 49),(R Z5813 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3613,Z7009,(R (R Z193 u72 72) u76 76)⟩,⟨Z1139,(R Z4655 u106 106),Z1139,Z1139⟩,⟨(R u45 Z1879 45),Z5458,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2664,Z6058,Z2664,Z2664⟩⟩,⟨⟨Z455,Z3821,Z7372,Z455⟩,⟨Z1350,(R Z5123 u56 56),Z1350,Z1350⟩,⟨Z2083,Z5558,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6252,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4235,Z7835,(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),Z5259,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5678,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3082 124),Z6541,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z6804,(R u1 Z36 1)⟩,⟨Z997,Z4490,Z997,Z997⟩,⟨Z1751,(R Z5383 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2523 49),(R Z5864 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3666,Z7085,Z267⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨Z1943,(R (R Z5490 u56 56) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6090,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3868,Z7542,(R (R Z511 u76 76) u106 106)⟩,⟨Z1380,Z5156,Z1380,Z1380⟩,⟨Z2160,Z5589,Z2160,Z2160⟩,⟨(R u49 Z2895 49),Z6352,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4287 u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1502 29),(R (R Z5294 u56 56) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R Z5713 u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3098 124),Z6610,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6857,(R u65 Z68 65)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z5976,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3733,Z7181,(R u8 Z305 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5074,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1967,(R Z5514 u106 106),Z1967,Z1967⟩,⟨Z2768,Z6146,Z2768,Z2768⟩⟩,⟨⟨(R Z560 u76 76),Z4130,Z7690,(R Z560 u76 76)⟩,⟨Z1413,Z5194,Z1413,Z1413⟩,⟨(R u99 Z2233 99),(R Z5613 u56 56),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2966,Z6396,Z2966,Z2966⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4342 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5320 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z5741,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3182 u64 64),Z6656,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z6901,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4582,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1848 99),Z5437,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6012,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3771,Z7267,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5535 u106 106),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2784,Z6202,Z2784,Z2784⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4182,Z7756,(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 Z1448 124),Z5222,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5649 u56 56),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3017,Z6494,Z3017,Z3017⟩⟩,⟨⟨Z930,Z4382,Z930,Z930⟩,⟨(R u93 Z1581 93),Z5339,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5773 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6720,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6768,(R u65 Z19 65)⟩,⟨Z984,Z4451,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5367,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z5841 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z218,Z3617,Z7025,Z218⟩,⟨(R Z1143 u88 88),(R Z4667 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z5463,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2669 124),Z6064,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3842,Z7490,(R u12 Z472 12)⟩,⟨Z1356,(R Z5134 u56 56),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z5571 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6262,Z2835,Z2835⟩⟩,⟨⟨Z722,Z4247,Z722,Z722⟩,⟨(R u93 Z1490 93),Z5267,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z5691 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3086 124),Z6548,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3403,Z6812,(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R Z4497 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5398 u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2527 49),Z5902,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3677,Z7091,Z290⟩,⟨Z1193,(R Z4718 u56 56),Z1193,Z1193⟩,⟨Z1948,(R Z5495 u56 56),Z1948,Z1948⟩,⟨Z2742,Z6104,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z518 12),Z3876,Z7547,(R u12 Z518 12)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2199,Z5596,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6364,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4298 u56 56),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5301,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z5719,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6620,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z6863,Z87⟩,⟨Z1030,(R Z4537 u56 56),Z1030,Z1030⟩,⟨Z1832,Z5422,Z1832,Z1832⟩,⟨Z2574,Z5988,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z341 103),Z3741,Z7212,(R u103 Z341 103)⟩,⟨Z1254,Z5078,Z1254,Z1254⟩,⟨Z1972,Z5519,Z1972,Z1972⟩,⟨Z2772,Z6154,Z2772,Z2772⟩⟩,⟨⟨Z564,Z4142,Z7709,Z564⟩,⟨Z1418,Z5199,Z1418,Z1418⟩,⟨Z2243,Z5619,Z2243,Z2243⟩,⟨(R u124 Z2973 124),Z6418,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z907,(R Z4353 u56 56),Z907,Z907⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z5746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3229,Z6666,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3566,Z6925,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1091,Z4599,Z1091,Z1091⟩,⟨(R u99 Z1852 99),Z5442,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6020,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3794,Z7285,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1328,Z5102,Z1328,Z1328⟩,⟨Z2030,Z5540,Z2030,Z2030⟩,⟨Z2802,Z6210,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4198,Z7798,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1457 124),Z5233,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2300 45),(R Z5656 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3028 124),Z6506,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z934,(R Z4405 u56 56),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5343,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2470 80),(R Z5784 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3299 128),Z6731,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z6773,(R u65 Z24 65)⟩,⟨Z989,Z4466,Z989,Z989⟩,⟨Z1724,Z5372,Z1724,Z1724⟩,⟨(R u113 Z2511 113),(R Z5846 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,Z7051,(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R Z4679 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5471,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2674 124),Z6074,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z484,Z3848,Z7496,Z484⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨Z2150,(R Z5577 u56 56),Z2150,Z2150⟩,⟨Z2872,Z6272,Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),Z4254,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5273 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z5700,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6556,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z6832,(R u1 Z44 1)⟩,⟨Z1005,Z4507,Z1005,Z1005⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5404 u56 56),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2531 49),Z5956,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3708,Z7100,(R Z294 u72 72)⟩,⟨(R Z1198 u88 88),Z5060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1953,Z5502,Z1953,Z1953⟩,⟨Z2752,Z6118,Z2752,Z2752⟩⟩,⟨⟨Z550,Z3880,Z7605,Z550⟩,⟨Z1403,(R Z5177 u106 106),Z1403,Z1403⟩,⟨(R u99 Z2217 99),(R Z5601 u106 106),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2942,Z6377,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4314,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5309 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z5724,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6632,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z6869,(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),Z4546,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R Z5427 u56 56),Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z5998,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,Z7240,(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5086,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,(R Z5525 u106 106),Z1976,Z1976⟩,⟨Z2776,Z6172,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z573 12),Z4151,Z7742,(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),Z5208,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2251 12),(R Z5633 u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2985 124),Z6426,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z922,Z4363,Z922,Z922⟩,⟨(R u29 Z1557 29),Z5329,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R Z5754 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3235 u64 64),Z6678,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3578,Z6952,(R u12 Z161 12)⟩,⟨(R u24 Z1107 24),(R Z4607 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z5448,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z6034,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3808,Z7324,(R u1 Z414 1)⟩,⟨Z1336,Z5106,Z1336,Z1336⟩,⟨(R u103 Z2057 103),(R Z5547 u56 56),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2817,Z6218,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4207,Z7803,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R Z5243 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),Z5662,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3033 124),Z6516,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z959,Z4418,Z959,Z959⟩,⟨(R u93 Z1595 93),Z5350,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5797 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6741,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3341,Z6798,(R u65 Z29 65)⟩,⟨Z993,Z4471,Z993,Z993⟩,⟨Z1735,Z5377,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z5853 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3652,Z7060,Z256⟩,⟨(R u24 Z1155 24),(R Z4694 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,(R Z5477 u56 56),Z1936,Z1936⟩,⟨(R u49 Z2693 49),Z6082,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3855,Z7523,(R (R Z507 u76 76) u106 106)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨Z2156,(R Z5583 u56 56),Z2156,Z2156⟩,⟨(R u128 Z2880 128),Z6280,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4270,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),(R Z5281 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z5707,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3094 124),Z6602,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6842,(R u65 Z64 65)⟩,⟨Z1009,Z4515,Z1009,Z1009⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5411,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2551 113),Z5964,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3718,Z7155,Z298⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5069 u56 56),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1962,Z5509,Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z6132,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z556,Z3885,Z7614,Z556⟩,⟨Z1409,(R Z5188 u56 56),Z1409,Z1409⟩,⟨Z2225,Z5606,Z2225,Z2225⟩,⟨Z2956,Z6384,Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5315,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R Z5736 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3176,Z6640,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,Z6876,(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),Z4554,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1844,Z5432,Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6004,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3764,Z7250,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5530,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2780,Z6190,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z580 12),Z4167,Z7748,(R u12 Z580 12)⟩,⟨Z1441,Z5212,Z1441,Z1441⟩,⟨(R u12 Z2260 12),(R Z5643 u56 56),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,Z6434,Z2999,Z2999⟩⟩,⟨⟨Z926,Z4373,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5334,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5760,Z2435,Z2435⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6704,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3593,Z6985,(R (R Z189 u72 72) u76 76)⟩,⟨Z1120,Z4619,Z1120,Z1120⟩,⟨Z1862,Z5453,Z1862,Z1862⟩,⟨(R u124 Z2659 124),Z6046,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,Z7354,(R u65 Z441 65)⟩,⟨Z1345,Z5114,Z1345,Z1345⟩,⟨(R u103 Z2062 103),Z5553,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2822,Z6238,Z2822,Z2822⟩⟩,⟨⟨Z671,(R Z4226 u106 106),Z7818,Z671⟩,⟨(R u29 Z1476 29),Z5249,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z5671,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6528,Z3043,Z3043⟩⟩,⟨⟨Z968,Z4427,Z968,Z968⟩,⟨(R u24 Z1617 24),Z5354,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2490 49),Z5805,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6753,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z6761,(R u1 Z11 1)⟩,⟨Z980,Z4446,Z980,Z980⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5363,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2500 49),Z5816,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z194,Z3614,Z7010,Z194⟩,⟨Z1140,(R (R Z4658 u56 56) u106 106),Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z5459,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2665 124),Z6060,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z459,Z3823,Z7380,Z459⟩,⟨Z1353,Z5125,Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z5567 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6253,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z710 80),(R Z4237 u56 56),Z7844,(R u80 Z710 80)⟩,⟨(R u93 Z1487 93),(R Z5261 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z5679,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6542,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,Z6807,(R u1 Z37 1)⟩,⟨Z998,Z4491,Z998,Z998⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5386 u56 56),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2524 49),(R Z5865 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3668,Z7087,Z281⟩,⟨Z1187,Z4707,Z1187,Z1187⟩,⟨Z1945,(R Z5492 u106 106),Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3873,Z7543,Z512⟩,⟨Z1381,(R Z5158 u106 106),Z1381,Z1381⟩,⟨Z2161,(R Z5591 u106 106),Z2161,Z2161⟩,⟨(R u49 Z2907 49),Z6358,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z807 80),Z4291,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1503 29),(R Z5296 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z5715,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3102 124),Z6612,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6858,(R u65 Z69 65)⟩,⟨Z1024,Z4531,Z1024,Z1024⟩,⟨Z1829,Z5419,Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z5978,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3735,Z7185,(R u8 Z308 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5075,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1968,Z5515,Z1968,Z1968⟩,⟨Z2769,Z6148,Z2769,Z2769⟩⟩,⟨⟨(R Z561 u76 76),Z4131,Z7695,(R Z561 u76 76)⟩,⟨Z1414,Z5195,Z1414,Z1414⟩,⟨(R u99 Z2235 99),Z5615,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2967 u60 60),Z6408,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z883,(R Z4343 u106 106),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5321,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z5742,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3195 128),Z6658,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3547,Z6909,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1077 93),Z4587,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1849 99),Z5438,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2614 113),Z6014,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3773,Z7270,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1322,(R Z5098 u56 56),Z1322,Z1322⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5536,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4186,Z7757,(R (R u12 Z588 12) u16 16)⟩,⟨Z1450,Z5224,Z1450,Z1450⟩,⟨(R u45 Z2297 45),Z5652,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6496,Z3018,Z3018⟩⟩,⟨⟨Z931,Z4386,Z931,Z931⟩,⟨(R u93 Z1582 93),Z5340,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5779 u56 56),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6723,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6769,(R u65 Z20 65)⟩,⟨Z985,(R Z4455 u56 56),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5842 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7029,(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R Z4670 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z5464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2671 124),Z6070,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u12 Z475 12),Z3843,Z7493,(R u12 Z475 12)⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R Z5573 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6264,Z2867,Z2867⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨(R u93 Z1491 93),Z5268,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z5692 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),Z6550,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,Z6813,(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),(R Z4498 u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5399 u56 56) u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2528 49),Z5922,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3679,Z7092,Z291⟩,⟨(R Z1195 u88 88),(R Z4719 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z5497,Z1949,Z1949⟩,⟨Z2743,Z6108,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z519 12),Z3877,Z7552,(R u12 Z519 12)⟩,⟨Z1395,Z5164,Z1395,Z1395⟩,⟨(R Z2210 u35 35),Z5597,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u113 Z2933 113),Z6370,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4306,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5303 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z5720,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6622,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z6864,Z88⟩,⟨Z1031,(R Z4538 u56 56),Z1031,Z1031⟩,⟨Z1833,(R Z5424 u106 106),Z1833,Z1833⟩,⟨Z2575,Z5989,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),Z3756,Z7216,(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z5079,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5520,Z1973,Z1973⟩,⟨Z2773,Z6156,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z567 12),Z4143,Z7710,(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),(R Z5201 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2246 12),(R Z5621 u56 56),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z2976 124),Z6420,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z908,(R Z4354 u56 56),Z908,Z908⟩,⟨(R u29 Z1554 29),Z5326,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R Z5748 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3232 u64 64),Z6668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z6946,Z141⟩,⟨Z1095,Z4602,Z1095,Z1095⟩,⟨(R u99 Z1853 99),Z5443,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2628,Z6022,Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3797,Z7307,(R (R u8 Z375 8) u16 16)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨(R u8 Z2043 8),Z5541,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2805,Z6212,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4202,Z7799,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1460 u76 76),Z5235,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2301 45),Z5658,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3029 124),Z6508,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z936,(R Z4406 u56 56),Z936,Z936⟩,⟨(R u93 Z1592 93),(R Z5345 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5785 u56 56),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3300 128),Z6732,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z6777,(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z4467,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1725,Z5373,Z1725,Z1725⟩,⟨(R u113 Z2512 113),(R (R Z5848 u56 56) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3633,Z7054,Z244⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨Z2677,Z6076,Z2677,Z2677⟩⟩,⟨⟨Z491,Z3850,Z7499,Z491⟩,⟨Z1363,(R Z5141 u106 106),Z1363,Z1363⟩,⟨Z2151,Z5579,Z2151,Z2151⟩,⟨(R u128 Z2874 128),Z6274,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4258,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z5275,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z5701,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6560,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6833,(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4510,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1799 99),Z5406,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2532 49),Z5958,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3710,Z7120,(R Z295 u72 72)⟩,⟨(R Z1199 u88 88),Z5063,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,(R Z5504 u56 56),Z1956,Z1956⟩,⟨Z2754,Z6120,Z2754,Z2754⟩⟩,⟨⟨Z551,Z3881,Z7606,Z551⟩,⟨Z1406,Z5178,Z1406,Z1406⟩,⟨(R u99 Z2220 99),Z5602,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2946,Z6378,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1526,Z5312,Z1526,Z1526⟩,⟨(R u109 Z2364 109),(R Z5732 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6634,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z6871,(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z4547,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6000,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3761,Z7241,(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5087,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5526,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2777,Z6180,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z574 12),(R Z4162 u106 106),Z7743,(R u12 Z574 12)⟩,⟨(R u12 Z1430 12),Z5209,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2253,(R (R Z5634 u56 56) u106 106),Z2253,Z2253⟩,⟨(R u124 Z2987 124),Z6428,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z923,Z4367,Z923,Z923⟩,⟨(R u29 Z1564 29),Z5330,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5756,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3237,Z6680,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z177,Z3585,Z6953,Z177⟩,⟨(R u24 Z1108 24),Z4614,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨(R Z2652 u60 60),Z6036,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z429,Z3810,Z7345,Z429⟩,⟨Z1341,(R Z5108 u106 106),Z1341,Z1341⟩,⟨(R u103 Z2058 103),Z5549,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2819 103),Z6224,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4210,Z7805,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5246,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z5667,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3034 124),Z6518,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z960,Z4419,Z960,Z960⟩,⟨Z1604,Z5351,Z1604,Z1604⟩,⟨(R u80 Z2479 80),(R (R Z5798 u56 56) u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3304 128),Z6748,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3361,Z6799,(R u65 Z31 65)⟩,⟨(R u24 Z994 24),Z4478,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1736,(R Z5378 u56 56),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z5855,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3653,Z7061,(R u8 Z261 8)⟩,⟨(R u24 Z1158 24),(R Z4695 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z5479,Z1937,Z1937⟩,⟨Z2705,Z6084,Z2705,Z2705⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3857,Z7525,(R (R Z508 u76 76) u106 106)⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨Z2157,Z5586,Z2157,Z2157⟩,⟨(R u128 Z2883 128),Z6284,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 Z760 80),Z4274,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z5708,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6604,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z6843,(R u65 Z65 65)⟩,⟨Z1017,Z4518,Z1017,Z1017⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5413 u56 56),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2552 113),Z5966,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,Z7165,(R Z299 u72 72)⟩,⟨(R u24 Z1206 24),Z5071,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1963,Z5510,Z1963,Z1963⟩,⟨Z2762,Z6138,Z2762,Z2762⟩⟩,⟨⟨Z557,Z3886,Z7618,Z557⟩,⟨Z1410,(R Z5189 u56 56),Z1410,Z1410⟩,⟨(R u99 Z2229 99),Z5607,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2963,Z6386,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5316,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z5737 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6644,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z6887,(R u65 Z117 65)⟩,⟨Z1042,(R Z4563 u106 106),Z1042,Z1042⟩,⟨(R u99 Z1845 99),Z5433,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2603 113),Z6006,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3765,Z7255,(R u8 Z357 8)⟩,⟨(R u93 Z1299 93),Z5093,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2011 103),Z5531,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2781,Z6192,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z581 12),Z4171,Z7749,(R u12 Z581 12)⟩,⟨(R u124 Z1443 124),Z5213,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),Z5645,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3011,Z6436,Z3011,Z3011⟩⟩,⟨⟨Z927,Z4374,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5335,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u64 64),(R Z5769 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3292 128),Z6713,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3595,Z6993,(R Z190 u72 72)⟩,⟨Z1127,(R Z4650 u106 106),Z1127,Z1127⟩,⟨Z1864,Z5454,Z1864,Z1864⟩,⟨Z2661,Z6048,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z446 65),Z3817,Z7355,(R u65 Z446 65)⟩,⟨Z1347,Z5115,Z1347,Z1347⟩,⟨(R u103 Z2064 103),Z5554,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),Z6240,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4227 u106 106),Z7820,(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5254 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R Z5673 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6537,Z3044,Z3044⟩⟩,⟨⟨Z969,Z4433,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5356 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z5806,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6756,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38394 ok38394)
