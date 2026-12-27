import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345131196) (lf 9076680879959936892964) (lf 57349)) (node (lf 1035927981531652258) (lf 688195) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130533261190987832) (lf 16980386013) (lf 16980386013))) (node (node (lf 13356032135) (lf 3162391) (lf 828759093828583472) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 878307492130979886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1026932878448541828) (lf 8264961094718503436332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 8560027915313891016712) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 3424585) (lf 1108013059601662032) (lf 9731956871)) (node (lf 1080969475564880044) (lf 138546787287107) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162573) (lf 9298077853035035983936) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 792710505600253964) (lf 1957999) (lf 1957999))) (node (node (lf 98966516703364) (lf 3375485) (lf 98966516703364) (lf 98966516703364)) (node (lf 135802505339063) (lf 9298077826646756917264) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 1130500273023090702) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566549) (lf 8707691946493453205524) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597575) (lf 1148555360443678910) (lf 8707836070477622345764) (lf 1597575)) (node (lf 7046832165) (lf 783715955829489692) (lf 7046832165) (lf 7046832165)) (node (lf 12953575599) (lf 139651667968076) (lf 12953575599) (lf 12953575599)) (node (lf 15101296856) (lf 140754334285892) (lf 15101296856) (lf 15101296856))) (node (node (lf 1006739467) (lf 3326247) (lf 1062946276331094064) (lf 1006739467)) (node (lf 105015240155303) (lf 963870381587324982) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 9371765740242601426990) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 8560081958509419560968) (lf 7584161893) (lf 7584161893))) (node (node (lf 1140973577) (lf 3473749) (lf 1153052362329145452) (lf 1140973577)) (node (lf 31339638579221) (lf 1144052854756982908) (lf 31339638579221) (lf 31339638579221)) (node (lf 990904631520952460) (lf 8855401035659521736776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 1153049057351761932) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 13087408144) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 1130493676490096662) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 7969732112650693017622) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 1157563658807279808) (lf 1153056755543883812) (lf 4630683653)) (node (lf 11745452171) (lf 1008895937198424092) (lf 11745452171) (lf 11745452171)) (node (lf 141300197744817) (lf 8264916049926136627228) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 1130531064315183192) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 8560262128882793775160) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1135012670153392192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 140746615816200) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429028706310520840) (lf 3490145) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103916265447573) (lf 139647641436176) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 1130481580922486792) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992432) (lf 8707601871202370748430) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4362313745) (lf 89619862028304) (lf 4362313745) (lf 4362313745)) (node (lf 499755) (lf 105564793733166) (lf 499755) (lf 499755)) (node (lf 15034163414) (lf 1130537657895387172) (lf 15034163414) (lf 15034163414)) (node (lf 7986913369) (lf 8707610890496253411364) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4764803079) (lf 3227913) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 130303739125925) (lf 918828892922937388) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663171) (lf 918820091528314908) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130538762775740532) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3440961) (lf 1107993268392165444) (lf 112711552835717)) (node (lf 62126769446957) (lf 112155823800387) (lf 62126769446957) (lf 62126769446957)) (node (lf 972888033719779464) (lf 8265042165009354391606) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091621) (lf 7969732107153134878732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3375473) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 8855220860888101011472) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 1130484879725854732) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837104) (lf 6125057704176870785044) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 131953475846196) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130511270421233712) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 7231952429390097743908) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 8560181053094384680996) (lf 155659)) (node (lf 3288653861) (lf 15033720928) (lf 3288653861) (lf 3288653861)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 140754334187576) (lf 16980353181) (lf 16980353181))) (node (node (lf 1140924421) (lf 3375389) (lf 8781478938181588418608) (lf 1140924421)) (node (lf 61026184060967) (lf 1080959575597277230) (lf 61026184060967) (lf 61026184060967)) (node (lf 12027736542807803314182) (lf 7896107278036934131756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1153011673687425032) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3391821) (lf 140753326932048) (lf 11745222795)) (node (lf 1080969475564863632) (lf 1135024762163740739) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100344827885064449117683724) (lf 8855401031261475225664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291503) (lf 8781442889593360089100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044238822162438) (lf 3473789) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418983) (lf 9298239956233342550032) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1130531059349127182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 1062930883168305172) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 141304358904033) (lf 1153040262869221412) (lf 1335443)) (node (lf 3825606665) (lf 819740898585133084) (lf 3825606665) (lf 3825606665)) (node (lf 1564855) (lf 16912449620) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3391789) (lf 8560262124484747264048) (lf 13624254603)) (node (lf 131404458762415) (lf 918839888039215168) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120453641) (lf 8855301942174068244526) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 7969822176946659196936) (lf 860233) (lf 860233))) (node (node (lf 5435957263) (lf 3424599) (lf 1153056760509939822) (lf 5435957263)) (node (lf 64325255864357) (lf 94567664025616) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097415308) (lf 9298239987019668127816) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 1153055654421626892) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506572181645) (lf 878296495001272336) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543157) (lf 100067101294636) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270018969750) (lf 1130494776941264932) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113039213249465437307715638) (lf 9076536757075279380502) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 24741897609229) (lf 1134996726765027356) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197695665) (lf 9371729701549977747484) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1130538760896692312) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3359031) (lf 1153049060304551992) (lf 95117487743115)) (node (lf 26941189365777) (lf 1144021520621748288) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877768) (lf 900818887158333492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792478765) (lf 9076861008551869251592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316510998665) (lf 3228003) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 9371648630159615164432) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 1130504670667014152) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1153011674090078222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 158333969596432) (lf 1080953530431176720) (lf 158333969596432) (lf 158333969596432)) (node (lf 516123) (lf 117659421818926) (lf 516123) (lf 516123)) (node (lf 778333) (lf 1130504672680280102) (lf 778333) (lf 778333)) (node (lf 7986683961) (lf 1153012775078117412) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3195149) (lf 1044926379995037734) (lf 2617434119)) (node (lf 130304007577765) (lf 1008900880973979692) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115943860034904130) (lf 9298167905236374257692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 630578719991365640) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 9076861041537218084932) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 1080976071694614604) (lf 62126769446929) (lf 62126769446929)) (node (lf 1044953874296242312) (lf 8855446061760190873654) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091565) (lf 9002749775282748817420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9371765723749927010320) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 1130511268005314572) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 7969732111551181389844) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682631049378) (lf 12080144436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130531061630828592) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 8560118002699601379364) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 972867685371740196) (lf 1106053)) (node (lf 3825606695) (lf 16107044931) (lf 3825606695) (lf 3825606695)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 138001863278660) (lf 8523604055) (lf 8523604055))) (node (node (lf 110510650499205) (lf 3522845) (lf 882802289357127728) (lf 110510650499205)) (node (lf 91276186993368266130636814) (lf 1144021519413788718) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15503794375) (lf 8855355984270085161004) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 747672310303211528) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171591) (lf 3539277) (lf 9076861052532334362712) (lf 1171591)) (node (lf 12282405043) (lf 1080987068958376032) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 918844280784126024) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 8560172032700990390284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 1130494775867523092) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 9003074038853966594068) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 141304224686273) (lf 9076843009546522525732) (lf 872488965)) (node (lf 10920940896786177097736) (lf 900805692213452828) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 2089151) (lf 138552827412566) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 140754334302278) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3359023) (lf 9076861030542101807152) (lf 1155085)) (node (lf 131403384971407) (lf 105558753960000) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933703852101) (lf 8855355985369596788782) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033582820) (lf 7969876220142187741192) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44531361882121) (lf 3277145) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 105562780467216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 9298167931624653324364) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 6125057700878335901710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120958896808076) (lf 819744752043212816) (lf 120958896808076) (lf 120958896808076)) (node (lf 105565532897460) (lf 11543412780) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 1130512369127571492) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 9076861016248450646038) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1153018272770555942) (lf 13221601413)) (node (lf 59926403915789) (lf 1144000075715338268) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620231119024) (lf 8855256896282189807644) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3522871) (lf 1153056756886061112) (lf 86321394720901)) (node (lf 7583703087) (lf 109964249694280) (lf 7583703087) (lf 7583703087)) (node (lf 128107668906183) (lf 1008905279020630068) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 6493920523659648335884) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96766755192972) (lf 3244397) (lf 96766755192972) (lf 96766755192972)) (node (lf 9002857885867424759972) (lf 7379472327789397770256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755400) (lf 1130522262853320712) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074417) (lf 6789194530728616263694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 303139) (lf 1135014318145765392) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 139649654702126) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1130522264866586662) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 792723699739787300) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 9076770953051996094502) (lf 10134560903)) (node (lf 103915460010125) (lf 1135001675037114412) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681115943859833552900) (lf 8855220876281263800364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 6124994647185017716744) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3293509) (lf 1044943972181082182) (lf 1171471)) (node (lf 132503030849709) (lf 1135019269370642508) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980235) (lf 7896107289032050409536) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 6789149493632830849036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645083369476) (lf 3375481) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 8855301925681393827856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1130531059214909452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 7969741118750436147220) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1130537658700693552) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1153022670682914852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 1153061709118619886) (lf 1098968476817162276) (lf 1597573)) (node (lf 7046897703) (lf 17046986878) (lf 7046897703) (lf 7046897703)) (node (lf 4228309039) (lf 117661435084876) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 1130534361507938372) (lf 6510288977) (lf 6510288977))) (node (node (lf 109960357789828) (lf 3309861) (lf 8560181059691454447664) (lf 109960357789828)) (node (lf 91277957943850287122137102) (lf 963869282075697204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1153012773199069192) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 3342673) (lf 1153056759033544792) (lf 9346855575561)) (node (lf 16308953267) (lf 1135039058432458864) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 1008916274136907848) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1098955282677628940) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429905047) (lf 3506559) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 10469670940) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1130531059751780372) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908639412) (lf 6493992586751244533782) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1409392645) (lf 1157564759124345024) (lf 1153051257985663012) (lf 1409392645)) (node (lf 7181033515) (lf 918841536836894748) (lf 7181033515) (lf 7181033515)) (node (lf 4362543153) (lf 139653010145376) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 138004682096720) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3506479) (lf 1153056756349190192) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 1008911876090257472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933166948361) (lf 9371909855430677545006) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566408) (lf 8560181037701221892104) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3288473609) (lf 3318163) (lf 3288473609) (lf 3288473609)) (node (lf 134702591025331) (lf 117657408552976) (lf 134702591025331) (lf 134702591025331)) (node (lf 15973531790) (lf 1135030259721961556) (lf 15973531790) (lf 15973531790)) (node (lf 62129856716849) (lf 7305649321597894688782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1228942) (lf 900799095143686160) (lf 1228942) (lf 1228942)) (node (lf 12886417590) (lf 138550008840236) (lf 12886417590) (lf 12886417590)) (node (lf 5973385289) (lf 1130522264732368932) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 7305658340891777351716) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8560118003799113007142) (lf 1105927)) (node (lf 97318390292645) (lf 810742501865848876) (lf 97318390292645) (lf 97318390292645)) (node (lf 614467) (lf 8265006121918684200988) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130538762238869612) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479126669) (lf 3522875) (lf 9076689904751377694788) (lf 112710479126669)) (node (lf 4362477613) (lf 1135017065582231619) (lf 4362477613) (lf 4362477613)) (node (lf 119310502109321) (lf 9298239976024551850036) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 6789140486433576091660) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 3260783) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9297933711458680799248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078722576) (lf 1130537656016338952) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347121) (lf 828740402130911246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1400995) (lf 10940022812) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 112162266251316) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 1130537658029604902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693417238545760312) (lf 8781442902787499622436) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 1153051258119880742) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 1144021519279570988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1026932878649893058) (lf 8264952087519248678956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 6789140484234552836104) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215997189231337478) (lf 3260743) (lf 1044953867785797712) (lf 1215997189231337478)) (node (lf 132504104607917) (lf 117658683621460) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 8560036924712169029644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85771907383428) (lf 3506553) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 8855337954478412857360) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 1130538755796418572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 7969786154746709934100) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 13691543628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107741) (lf 109964048269376) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130512370469748792) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 8560172045895129923620) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 90117) (lf 9445872513900345000124) (lf 1153029267752779812) (lf 90117)) (node (lf 1035923583015338118) (lf 14362632278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058221) (lf 131954281152576) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1130534360702631992) (lf 15101304989) (lf 15101304989))) (node (node (lf 7305658333200028598407) (lf 3211543) (lf 7969822198936891752496) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 900815587818102830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 8781388844198808289288) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3457353) (lf 140753058463824) (lf 11745239183)) (node (lf 1080961229026328720) (lf 139648916504660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 59928551661581) (lf 963875879145603136) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856929839) (lf 7969786150348663422988) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9371864802941729341456) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 9002839851673342902292) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 141304359002353) (lf 8781623046772594769956) (lf 1204363)) (node (lf 3825508361) (lf 783712101566103580) (lf 3825508361) (lf 3825508361)) (node (lf 1581247) (lf 14362001492) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 138001997496390) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 2885804043) (lf 3457321) (lf 1098975073886928944) (lf 2885804043)) (node (lf 97318524477583) (lf 1135007169977540662) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 9002803816279254106120) (lf 7584161865) (lf 7584161865))) (node (node (lf 26939175854089) (lf 3539285) (lf 9076897092324469669996) (lf 26939175854089)) (node (lf 64325255864371) (lf 1144052852273938499) (lf 64325255864371) (lf 64325255864371)) (node (lf 1062962225558880396) (lf 9371909869724328706120) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718443) (lf 9003074034455920082956) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946329101) (lf 702640711203520528) (lf 1946329101) (lf 1946329101)) (node (lf 4362543159) (lf 139648446742556) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1130500273559961622) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 8560027923010472411158) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 6789194543922755797030) (lf 4630814725)) (node (lf 15772016811) (lf 1080953531236483100) (lf 15772016811) (lf 15772016811)) (node (lf 106115557171377) (lf 9297933718055750565916) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 1130533263338471512) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 9002983986652628320312) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1135012667535679552) (lf 1450033) (lf 1450033)) (node (lf 57730333745161) (lf 864790090139303988) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859493557) (lf 6715317483540607893520) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 8781388847497343172622) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6509797393) (lf 79170474893328) (lf 6509797393) (lf 6509797393)) (node (lf 499739) (lf 109962840309806) (lf 499739) (lf 499739)) (node (lf 14564376776) (lf 1130538757407031332) (lf 14564376776) (lf 14564376776)) (node (lf 7986913337) (lf 8781397866791225835556) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543626759) (lf 3260681) (lf 891803991053746214) (lf 1543626759)) (node (lf 130303739125901) (lf 918841537910636588) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 963856087936303132) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 140754334679156) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3473729) (lf 140750642348100) (lf 112711552966797)) (node (lf 62125695672337) (lf 963882476215304259) (lf 62125695672337) (lf 62125695672337)) (node (lf 1044945627757707400) (lf 9371846809433940754486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 8560027917512914272268) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 810727103401459728) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 6493992585651732906004) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 99517413499013) (lf 11678277678) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004373065187498) (lf 138550545711156) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 7305739405685070168100) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 286731) (lf 14093884496544902529118) (lf 9002902910864219226148) (lf 286731)) (node (lf 3825524773) (lf 15033172035) (lf 3825524773) (lf 3825524773)) (node (lf 16980091053) (lf 13422461000) (lf 16980091053) (lf 16980091053)) (node (lf 1135030266232406172) (lf 891820483057057819) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 4899086345) (lf 3391773) (lf 9076626843361478115376) (lf 4899086345)) (node (lf 61026184060943) (lf 1135002774548742190) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 6494001586253917896712) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171595) (lf 3440973) (lf 1108016358136594512) (lf 1171595)) (node (lf 3691421747) (lf 1144031964036055126) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 8855446067257749012544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584177088541573222) (lf 1153018271025725452) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1252047979033059334) (lf 3506557) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 135801968418967) (lf 94568469331996) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 1130533258372415502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664576181) (lf 1107966880113098772) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597587) (lf 141304358904001) (lf 8707908128071660404772) (lf 1597587)) (node (lf 7046897713) (lf 864780749122306076) (lf 7046897713) (lf 7046897713)) (node (lf 17114325175) (lf 17046683732) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130534361642156102) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3457325) (lf 8781623053369664536624) (lf 11476787339)) (node (lf 131403519221903) (lf 918839882200670272) (lf 131403519221903) (lf 131403519221903)) (node (lf 57730333745223) (lf 900815588623450158) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 8560117987306438590472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398543) (lf 3490135) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 95667175669776) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 1080976068271833164) (lf 16040681671) (lf 16040681671)) (node (lf 17114718383) (lf 1153056753933271052) (lf 17114718383) (lf 17114718383))) (node (node (lf 103364630315148) (lf 783715955024183312) (lf 103364630315148) (lf 103364630315148)) (node (lf 466997) (lf 105564659515436) (lf 466997) (lf 466997)) (node (lf 1108003719927611542) (lf 1130500274499485732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421719) (lf 1153011674626949142) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 8707655927592038826022) (lf 13221568645)) (node (lf 26941055082509) (lf 1134992876326379548) (lf 26941055082509) (lf 26941055082509)) (node (lf 869299194305118384) (lf 7084360458003596869660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 140754334449752) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3424567) (lf 9003074058645175894072) (lf 112709673787531)) (node (lf 62125695688749) (lf 918844280247222307) (lf 62125695688749) (lf 62125695688749)) (node (lf 119310502125765) (lf 8265060178308352278580) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 6051171644292049518604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 792713258540826760) (lf 3309923) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702859460757) (lf 6420241635954756255760) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750363153) (lf 1130511267736879112) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 747675608838094862) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 158336117080080) (lf 1080971122617221136) (lf 158336117080080) (lf 158336117080080)) (node (lf 417835) (lf 123156980039726) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130511269750145062) (lf 761939) (lf 761939)) (node (lf 7852597337) (lf 6789194542823244169252) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764917767) (lf 3244301) (lf 140748629082150) (lf 4764917767)) (node (lf 103915728511117) (lf 1008913530458210348) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926090784102505085681668) (lf 9298239962830412316700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 7969624018563054534664) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582794) (lf 3195205) (lf 1153055658179723332) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 1080976073842098252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 9076536751577721241612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 7379562399781945344016) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 1130512367516958732) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 8560027921910960783380) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026915284114751620) (lf 12215148598) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575901) (lf 112162400469046) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1062946276330831899) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347516) (lf 8707691955289546227748) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 1044925280483409956) (lf 1138821)) (node (lf 3288653833) (lf 16107724912) (lf 3288653833) (lf 3288653833)) (node (lf 4362592311) (lf 138551887888456) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130522266879852612) (lf 1843297) (lf 1843297))) (node (node (lf 79174032212100) (lf 3244321) (lf 7969876242132420296752) (lf 79174032212100)) (node (lf 91277957943850287122169894) (lf 900818886352986164) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512007) (lf 9371864818334892130348) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 7969741112153366380552) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 3178833) (lf 1153051261475323992) (lf 11745222791)) (node (lf 12148170899) (lf 1135030262339436640) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 9076680866765797359628) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 1130500273425743892) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754100) (lf 9076861015148939018260) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 1409359877) (lf 141304224555201) (lf 1153049058962374692) (lf 1409359877)) (node (lf 10920940896786848186376) (lf 900827138327379996) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 138003205521488) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3408175) (lf 1153051258790969392) (lf 24740957888523)) (node (lf 131404458746023) (lf 963875879145463872) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874309) (lf 9371864819434403758126) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 109960827043856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15973564614) (lf 9298239989218691383372) (lf 15973564614) (lf 15973564614)) (node (lf 62129856946257) (lf 6493992582353198022670) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651824268) (lf 864780748316999696) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105565532897460) (lf 117659287601196) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 90165322481691) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 6494001601647080685604) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7231952430489609371686) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 1144021518205829148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1153027620096901296) (lf 7379562406379015110684) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3359035) (lf 891820483728162884) (lf 95117487743109)) (node (lf 35737416622097) (lf 963880282359513160) (lf 35737416622097) (lf 35737416622097)) (node (lf 119310502125705) (lf 1144013269855010868) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630630988) (lf 9002677717688710758412) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 96766755192968) (lf 3309933) (lf 96766755192968) (lf 96766755192968)) (node (lf 9002857885867424759956) (lf 7527046280379342618640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632368042000) (lf 1130531058946473992) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419363505) (lf 792711605111881742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 319523) (lf 1144003925214478352) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 100067638165556) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1130531060959739942) (lf 778315) (lf 778315)) (node (lf 1693418338862825528) (lf 7969786163542802956324) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 1153040263003439142) (lf 11208302727)) (node (lf 130304812884133) (lf 1135001672419401772) (lf 130304812884133) (lf 130304812884133)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7305586267904576503816) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 140750776565830) (lf 9961448974183116652550)) (node (lf 132504104607919) (lf 1144026466477916236) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925323) (lf 8265042170506912530496) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 7231871351402665394188) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 9298023783451228373008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 1130533258238197772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 8560036929110215540756) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691372583) (lf 13087801408) (lf 3691372583) (lf 3691372583)) (node (lf 8389107765) (lf 131953610063926) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130538758212337712) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106302) (lf 1107975676206120996) (lf 1138823)) (node (lf 7046750217) (lf 17046683715) (lf 7046750217) (lf 7046750217)) (node (lf 8523341879) (lf 123158993305676) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130537660042870852) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109960827576454) (lf 3211559) (lf 1153030368069730352) (lf 109960827576454)) (node (lf 91277957943849737030778894) (lf 1008905283517022260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1646665) (lf 7527091332868290822190) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 6789194527430081380360) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973581) (lf 3375445) (lf 9076861061328427384936) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 1135039055815114819) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 1080973869248577608) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 1107962482066587660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 3539327) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1130537656821645332) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 6789140491931134230550) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 1157564759124213952) (lf 1153052357497307172) (lf 2483134469)) (node (lf 11745468587) (lf 85767544659996) (lf 11745468587) (lf 11745468587)) (node (lf 11806208975238779568176) (lf 138554572243056) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 138005084799056) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3522863) (lf 1044936275599687736) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 1008913531800387648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 972852292208951304) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 3375457) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573477) (lf 123154966773776) (lf 134702322573477) (lf 134702322573477)) (node (lf 130855441318030) (lf 9372026971011221946454) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 738668409583337486) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1556630) (lf 900827137522073616) (lf 1556630) (lf 1556630)) (node (lf 12886417588) (lf 139649520484396) (lf 12886417588) (lf 12886417588)) (node (lf 6510288969) (lf 1130531060825522212) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 747687703466000420) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 8707691956389057855526) (lf 1006706695)) (node (lf 97318390292621) (lf 819749701120606252) (lf 97318390292621) (lf 97318390292621)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 140754334613612) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3350935) (lf 972885277557784644) (lf 112711552868493)) (node (lf 3288702993) (lf 1135017070347386952) (lf 3288702993) (lf 3288702993)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 7231862344203410636812) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 7084333429808762830864) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 1130538755527983112) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419314353) (lf 8781623034677966864398) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1466531) (lf 10469531676) (lf 1466531) (lf 1466531)) (node (lf 2056383) (lf 12080283700) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 9002803831672416895012) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 1153052357631524902) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 810743601377476654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 918844288368394372) (lf 8855247897879028072492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 7305649318299359805448) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3293511) (lf 1062968266563715152) (lf 9731956875)) (node (lf 132503030833297) (lf 117653516222531) (lf 132503030833297) (lf 132503030833297)) (node (lf 59928551710789) (lf 918839882737614912) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 8707610877302113878028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966516703378) (lf 3539321) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802102669491) (lf 7896125277042280857616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 8560081965106489327636) (lf 8389566579) (lf 8389566579))) (node (node (lf 100617059360903) (lf 13690830915) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 138001057972280) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653501) (lf 8707745998485074772004) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155653) (lf 9445872513899808129212) (lf 891802891542118436) (lf 155653)) (node (lf 1035927981061849222) (lf 14362001475) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058205) (lf 138551351017536) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1130537659237564472) (lf 16980353229) (lf 16980353229))) (node (node (lf 1122313) (lf 3227927) (lf 8560118009296671146032) (lf 1122313)) (node (lf 1433647) (lf 918829992434565166) (lf 1433647) (lf 1433647)) (node (lf 12027736550504451858498) (lf 8855301941074556616748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 9002749773083725561864) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187983) (lf 3490121) (lf 1099008059235991632) (lf 1187983)) (node (lf 8855301943827497320592) (lf 1008923970718318659) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100344827939109294114947140) (lf 1135012667535818816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 8560081960708442816524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252030384766599174) (lf 3416479) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135802102669479) (lf 8265105194513416765456) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 137998239399950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 8560172037099036901396) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335435) (lf 141304359002337) (lf 9002983975657512042532) (lf 1335435)) (node (lf 7046897701) (lf 878297595318222876) (lf 7046897701) (lf 7046897701)) (node (lf 17114341567) (lf 15033172052) (lf 17114341567) (lf 17114341567)) (node (lf 17181712604) (lf 972886377069330459) (lf 17181712604) (lf 17181712604))) (node (node (lf 9597722763) (lf 3506473) (lf 1107982273275887664) (lf 9597722763)) (node (lf 131403519221927) (lf 1144014371850010678) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852103) (lf 7896071250339426730030) (lf 48933703852103) (lf 48933703852103)) (node (lf 925801) (lf 1153018270757289992) (lf 925801) (lf 925801))) (node (node (lf 44531361898505) (lf 3359063) (lf 1153055660864077932) (lf 44531361898505)) (node (lf 64324987412517) (lf 1144052856904466556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097464460) (lf 9298167929425630068808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 9076861010750892507148) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127663780156267462668) (lf 878287698908119056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 466999) (lf 95669054717996) (lf 466999) (lf 466999)) (node (lf 1108004270019068102) (lf 1130531059885998102) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986667575) (lf 8781388851895389683734) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 792724799251415078) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1080949679992627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197728441) (lf 7084333436405832597532) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1130534362850115672) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 3424565) (lf 9076770962947600744504) (lf 81000834017453136398098436)) (node (lf 3288719405) (lf 1135014321366990912) (lf 3288719405) (lf 3288719405)) (node (lf 99135754527527676485877828) (lf 8265006135112823734324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 1153040260990173192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015053) (lf 3162467) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973625493) (lf 7379400270195359711248) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1130494775062216712) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 9002749776382260445198) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6510092317) (lf 107212048072720) (lf 6510092317) (lf 6510092317)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 140754334023716) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986815065) (lf 9002758795676143108132) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 8560181054193896308774) (lf 2617368583)) (node (lf 103915728511141) (lf 963864884029186092) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 140754334695542) (lf 15638241477) (lf 15638241477))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 1008918473160097859) (lf 4362477585) (lf 4362477585)) (node (lf 8560262138234951729288) (lf 9298077847537477845046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 8707601870102859120652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 7527091316375616405520) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 1130494775330652172) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011597586608) (lf 7305649324896429572116) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 125906229502117) (lf 11677491246) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 138000521101360) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 828752496758816804) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 286739) (lf 14093884496544902529086) (lf 9076689887159191650340) (lf 286739)) (node (lf 2617548809) (lf 15033983072) (lf 2617548809) (lf 2617548809)) (node (lf 16980091037) (lf 117661166649416) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 1130512371275055172) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205138888510980100) (lf 3473693) (lf 1153022671488221232) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 1135002771931029550) (lf 61026049810471) (lf 61026049810471)) (node (lf 12027736550504384708614) (lf 918828887621337132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3457357) (lf 140753863868496) (lf 11745222795)) (node (lf 3691405331) (lf 1144031961552699459) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939107644646129676) (lf 9298167925027583557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 828739302619283468) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10256777044238822162438) (lf 3539325) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 95667980976156) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 1130534357884059662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 8560262109091584475156) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7158066364012550996100) (lf 141304358772929) (lf 8781695104366632828964) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 864776894858919964) (lf 7046832137) (lf 7046832137)) (node (lf 1564847) (lf 123159664394326) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1130537660177088582) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3506477) (lf 1153040263674527792) (lf 13624270987)) (node (lf 96218744414351) (lf 918841539252813888) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933166964745) (lf 918829987132964910) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 7305793433487435923464) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140957193) (lf 3539287) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 98965710602256) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 1135019264605585484) (lf 13624729743) (lf 13624729743)) (node (lf 9372026984762366017710) (lf 6051198666989325418510) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120956816359564) (lf 878297594512916496) (lf 120956816359564) (lf 120956816359564)) (node (lf 532537) (lf 109962706092076) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 1130504672546062372) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 7305658333195195957270) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 9002803832771928522790) (lf 10000375941)) (node (lf 59926672416805) (lf 1135014318951071772) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151800) (lf 7084369465202851627036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130533264412213352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3473719) (lf 9076861034940148318264) (lf 95118293049483)) (node (lf 4362477615) (lf 918844288233209928) (lf 4362477615) (lf 4362477615)) (node (lf 128106595147973) (lf 8855355988668131672116) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 7969633027961332547596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724123619464) (lf 3342691) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 6641602564839673528336) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843385361) (lf 1130512367248523272) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 7969741115451901263886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 158336117374992) (lf 1134996725959720976) (lf 158336117374992) (lf 158336117374992)) (node (lf 94905178124558540946620442) (lf 131953073193006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1130512369261789222) (lf 761931) (lf 761931)) (node (lf 7852597305) (lf 7231916400593078714404) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3260685) (lf 8560262118987189125158) (lf 4765048839)) (node (lf 130304812916909) (lf 1080958479508570156) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 6789041405042750504968) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 1153056757691367492) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1135019267223158860) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679563) (lf 7527172407557188288576) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 1153011673955860492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93694038668630720082395158) (lf 7527136352371890192400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 137998105182220) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 8707601874500905631764) (lf 16443662547) (lf 16443662547))) (node (node (lf 1026919682161262724) (lf 12214362166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8389140541) (lf 12214501430) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130533260654116912) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 9002839860469435924516) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 1062939679261327396) (lf 1204357)) (node (lf 7046832167) (lf 16912769148) (lf 7046832167) (lf 7046832167)) (node (lf 4362592303) (lf 139651399532616) (lf 4362592303) (lf 4362592303)) (node (lf 6510338137) (lf 1130531062973005892) (lf 6510338137) (lf 6510338137))) (node (node (lf 900799099506311300) (lf 3277089) (lf 1153029268558086192) (lf 900799099506311300)) (node (lf 91277957880799342247591950) (lf 918833290969448500) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15503909063) (lf 8855446056262632734764) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433743) (lf 3211601) (lf 1153052360986968152) (lf 1433743)) (node (lf 16308936883) (lf 1135030264486920288) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 9298077857433082495048) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 1044912086343876620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159239) (lf 3441023) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 137998642053140) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 1153052356423565332) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483101701) (lf 141303419248833) (lf 9003074047650059616292) (lf 2483101701)) (node (lf 1400875) (lf 918823944650850332) (lf 1400875) (lf 1400875)) (node (lf 4362592313) (lf 131956428636256) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 138004279394384) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3440943) (lf 1153052358302613552) (lf 42333143932939)) (node (lf 131403384938639) (lf 1008911876090232867) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535120437257) (lf 1080959575597416494) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 891787498379329544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 3391835) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 112159850332176) (lf 101716973740197) (lf 101716973740197)) (node (lf 13557612686) (lf 1080981565829988436) (lf 13557612686) (lf 13557612686)) (node (lf 62129856946225) (lf 6789140487533087719438) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12819030159) (lf 878307490117713936) (lf 12819030159) (lf 12819030159)) (node (lf 105565532897460) (lf 123156845821996) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287332425) (lf 90168208523300) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 6789149506826970382372) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 828753596270444582) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 783720904101576748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 565315) (lf 7527136358968959959068) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 140754334580840) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 3391803) (lf 7969885260326791331908) (lf 112709673787525)) (node (lf 62126769446959) (lf 1080973869248479299) (lf 62126769446959) (lf 62126769446959)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 6125057699778824273932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96766755176584) (lf 3211631) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002839869819446395028) (lf 8264916043329066860560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226405969936) (lf 1130533257969762312) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 7969786151448175050766) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351843) (lf 1143993478645571600) (lf 1351843) (lf 1351843)) (node (lf 2056381) (lf 105565196386356) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 1130533259983028262) (lf 778267) (lf 778267)) (node (lf 1693418338862694456) (lf 8560081973902582349860) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 1153049059096592422) (lf 13355786375)) (node (lf 130303739076749) (lf 1135014320024813612) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455))) (node (node (lf 1215980696489771014) (lf 3211591) (lf 8560262136579375169606) (lf 1215980696489771014)) (node (lf 132503030849681) (lf 1144026463994478659) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663115) (lf 8855337980866691924032) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 747674509326467084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626117) (lf 3424633) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 7527172381168909221904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1130534357749841932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 7305703368091958116372) (lf 16309182643) (lf 16309182643))) (node (node (lf 30239724199943) (lf 13422362691) (lf 30239724199943) (lf 30239724199943)) (node (lf 4094009373) (lf 138550679928886) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 140754334122032) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719069) (lf 882795692287361060) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204359) (lf 1153061709118619838) (lf 140748494864420) (lf 1204359)) (node (lf 3825606693) (lf 774708756574732316) (lf 3825606693) (lf 3825606693)) (node (lf 8523341871) (lf 131955086458956) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474265) (lf 1130538759554515012) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 109960827576452) (lf 3227943) (lf 972874282441506864) (lf 109960827576452)) (node (lf 97318524510375) (lf 1135006073083625524) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 792708306576998408) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3391829) (lf 1153051262549065832) (lf 26939175854093)) (node (lf 1482805) (lf 1135039060579942512) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 1135017065582329928) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 140746884251660) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870385950048390) (lf 10939924496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 123155772080156) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1130538756333289492) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 7231862349700968775702) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630618117) (lf 9482770506746634698944) (lf 9076897052742051069988) (lf 4630618117)) (node (lf 11611234443) (lf 107212853379100) (lf 11611234443) (lf 11611234443)) (node (lf 106115691389105) (lf 139654083887216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 138005219033168) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3244337) (lf 1071957873766563896) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 1080969474624847936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57730333810761) (lf 9371954891426951331886) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1044909887320621064) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 3408225) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 131951059927056) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 9298240000213807661152) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 7969732108252646506510) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1556622) (lf 918823943845543952) (lf 1556622) (lf 1556622)) (node (lf 516157) (lf 98967723868206) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 1130533259848810532) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050110474928310) (lf 7969741127546529169444) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 9002839861568947552294) (lf 1543577607)) (node (lf 130304007577771) (lf 864785697394393132) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 9371810766343270563868) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130537662861443182) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3375425) (lf 1044942872669454404) (lf 95118293049477)) (node (lf 7583703085) (lf 1144024269602144328) (lf 7583703085) (lf 7583703085)) (node (lf 128107668906121) (lf 8265006136212335362102) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 7305649320498383061004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 7527055287578597376016) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 140754333794312) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1153040261392826382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1351717) (lf 13087506460) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 117659824472116) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 140754334040102) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 9076590807967389319204) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3195157) (lf 1153055656166457382) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 819750800632234030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 738665111048454152) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3342663) (lf 140751984590928) (lf 9731956875)) (node (lf 132504104607889) (lf 123151745450051) (lf 132504104607889) (lf 132504104607889)) (node (lf 59928820162629) (lf 8265060184905422045248) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1153012773467504652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966046916740) (lf 3187075) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091751) (lf 8265060158517142978576) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1130493675953225742) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415221) (lf 9076590799171296296980) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 127005875364007) (lf 13691805772) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 12885590080) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1130522266074546232) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 8781532974780047196196) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 286727) (lf 9335178535360133824700) (lf 7969885242734605287460) (lf 286727)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091061) (lf 139650862661696) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461))) (node (node (lf 1140924423) (lf 3277079) (lf 8707691961886615994416) (lf 1140924423)) (node (lf 26941189316623) (lf 1080959579020197934) (lf 26941189316623) (lf 26941189316623)) (node (lf 12027664485213765386246) (lf 7527172396562072010796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 9076536749378697986056) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 3375437) (lf 1108015258624950352) (lf 11745239183)) (node (lf 1080969475564880016) (lf 1080981565829988419) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 100344237589254090412032012) (lf 8265105220901695832128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 8707655913298387664908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1252047976952643590) (lf 3441021) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 135802102669463) (lf 9371954874934276915216) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 1130522263255973902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 1044916484390387732) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1597579) (lf 141304359002305) (lf 9076770951952484466724) (lf 1597579)) (node (lf 7046733833) (lf 810737553593761820) (lf 7046733833) (lf 7046733833)) (node (lf 12819292335) (lf 16107044948) (lf 12819292335) (lf 12819292335)) (node (lf 17181712600) (lf 1130531063107223622) (lf 17181712600) (lf 17181712600))) (node (node (lf 11476770955) (lf 3375405) (lf 140749300170800) (lf 11476770955)) (node (lf 105015240155279) (lf 900825483422752832) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874311) (lf 8265006131814288850990) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 828737103596027912) (lf 7584161865) (lf 7584161865))) (node (node (lf 3288473615) (lf 3408215) (lf 1153056760375722092) (lf 3288473615)) (node (lf 31339638464533) (lf 85771570872336) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 9371954905720602493000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1153051256375050252) (lf 17114718439) (lf 17114718439))) (node (node (lf 103914386137229) (lf 774708755769425936) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543157) (lf 98967589650476) (lf 4362543157) (lf 4362543157)) (node (lf 972895731106496662) (lf 140754333909014) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826975031351) (lf 9002749780780306956310) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 7969786164642314584102) (lf 10000343173)) (node (lf 1417261) (lf 1080971123422527516) (lf 1417261) (lf 1417261)) (node (lf 141300197728433) (lf 7895990175650529263644) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 1130537661385048152) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3473717) (lf 1153040264211398712) (lf 86321394720907)) (node (lf 35737416622125) (lf 1144019869408149568) (lf 35737416622125) (lf 35737416622125)) (node (lf 99135754491495030974873608) (lf 9298023803242437673012) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 3195235) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025317) (lf 7526974222785304559632) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 1130500272620437512) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 9076536752677232869390) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6510092305) (lf 1008895936393117712) (lf 6510092305) (lf 6510092305)) (node (lf 516139) (lf 11677630510) (lf 516139) (lf 516139)) (node (lf 15034163400) (lf 1130500274633703462) (lf 15034163400) (lf 15034163400)) (node (lf 7986815033) (lf 9076545771971115532324) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 972868784883367974) (lf 4764852231)) (node (lf 97318390243469) (lf 1008900885470511148) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 6493884492663606050824) (lf 15638241445) (lf 15638241445))) (node (node (lf 7526974222789667537028) (lf 3547567) (lf 8707908145663846449220) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 1008918479804039244) (lf 7583703057) (lf 7583703057)) (node (lf 1044953874296258696) (lf 8855401025763917086774) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091597) (lf 8781388846397831544844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 945853788350218387) (lf 3457393) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633258023) (lf 8264961079325340647440) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089988771729391762) (lf 1130500272888872972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 738671708118220820) (lf 1990771) (lf 1990771))) (node (node (lf 810742502000967812) (lf 12080930868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 137453719142602) (lf 1130522265537675312) (lf 137453719142602) (lf 137453719142602)) (node (lf 2072701) (lf 7969822192339821985828) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 1153030367264423972) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 16107462768) (lf 7046750245) (lf 7046750245)) (node (lf 9298023808193998979228) (lf 123158724870216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523620447) (lf 107757508788251) (lf 8523620447) (lf 8523620447))) (node (node (lf 110510650499207) (lf 3490077) (lf 7305793455477668479024) (lf 110510650499207)) (node (lf 61026049777679) (lf 1144009973803499566) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430052551) (lf 8265060173910305767468) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 7305658325498614562824) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3490125) (lf 1153049062452035672) (lf 11745222791)) (node (lf 7717969971) (lf 1080987063388209219) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114897932) (lf 9371954901322555981888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584177088541573166) (lf 1153022669072302092) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 140754333843470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138554908754148) (lf 9002983966861419020308) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1089541) (lf 141304224686305) (lf 9003056033251550101540) (lf 1089541)) (node (lf 7046897673) (lf 878307490923020316) (lf 7046897673) (lf 7046897673)) (node (lf 17114325167) (lf 131955757547606) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1130538759688732742) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 909820592747806859) (lf 3522861) (lf 1153049059767681072) (lf 909820592747806859)) (node (lf 131403384971431) (lf 105564055699520) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259986953) (lf 8265060175009817395246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 882780299124572168) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175837705) (lf 3211609) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 100065222246416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040681615) (lf 8855446073854818779212) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 6051207674188580175886) (lf 1974385) (lf 1974385))) (node (node (lf 120958896808084) (lf 810737552788455440) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115288719541) (lf 112161729380396) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 1130511269615927332) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 1153018271696814102) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 9076590809066900946982) (lf 11074117765)) (node (lf 59926672416781) (lf 1144003926019784732) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231151792) (lf 8264961085922410414108) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 1130534363923857512) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3506487) (lf 9076870042139403075640) (lf 112710479093899)) (node (lf 3288719377) (lf 109962102210632) (lf 3288719377) (lf 3288719377)) (node (lf 110514274869385) (lf 9298077846437966217268) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 6051198665889813790732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 792713258540826760) (lf 3195245) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 7084324422609508073488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192721) (lf 137997836746760) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 9076545759876487626766) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089473536032784) (lf 1134986279256612880) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 1564861) (lf 138550143057966) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 137999850012710) (lf 761883) (lf 761883)) (node (lf 7852466233) (lf 7305703376888051138596) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9597689991) (lf 3326221) (lf 8781623047872106397734) (lf 9597689991)) (node (lf 130304007577741) (lf 1080971124496269356) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7969633025762309292040) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582788) (lf 3260741) (lf 972886377069412422) (lf 7527046286980976582788)) (node (lf 97318524526737) (lf 1135019264605519939) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772262603) (lf 900825484228100160) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 6494001588452941152268) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981046450943836164) (lf 3309943) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 8265006115321614434320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 1130522263121756172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 9076536755975767752724) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130534360165761072) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 9076626836764408348708) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1071946878650286116) (lf 1335429)) (node (lf 3825524745) (lf 16912449603) (lf 3825524745) (lf 3825524745)) (node (lf 8523358271) (lf 13690896460) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 1130533261996294212) (lf 6510338129) (lf 6510338129))) (node (node (lf 900799099506311300) (lf 3178789) (lf 7969885249331675054128) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 98966985932852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430036103) (lf 9298167914032467279916) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3244369) (lf 1153055659521900632) (lf 1187857)) (node (lf 12282388627) (lf 1144037459110920259) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 963880277192114248) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 1062926485121794060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 112160655638556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1130522263658627092) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 6125057705276382412822) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630585349) (lf 1157564759124345056) (lf 9076861023945032040484) (lf 4630585349)) (node (lf 3154485291) (lf 918820090991370268) (lf 3154485291) (lf 3154485291)) (node (lf 4362575929) (lf 138553498501216) (lf 4362575929) (lf 4362575929)) (node (lf 1876163) (lf 138004547862608) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3457327) (lf 1153055656837546032) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 1008911880586788928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57730333745221) (lf 8855401021365870575662) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582792) (lf 7969885227341442498568) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 44533509398541) (lf 3440987) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 9664364560) (lf 101716973740181) (lf 101716973740181)) (node (lf 15973564558) (lf 1080987063388209236) (lf 15973564558) (lf 15973564558)) (node (lf 62129856913489) (lf 7231862345302922264590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12751913102) (lf 900799095143424016) (lf 12751913102) (lf 12751913102)) (node (lf 12416630964) (lf 131952938975276) (lf 12416630964) (lf 12416630964)) (node (lf 6510288981) (lf 137999715794980) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365750) (lf 7231871364596804927524) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7969822193439333613606) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 783720897659125804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 581699) (lf 7896071240443822080028) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3473723) (lf 8560181070686570725444) (lf 95118293082253)) (node (lf 62125695688721) (lf 1080973874818842696) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107668906181) (lf 9371954894725486215220) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 6493992581253686394892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 8855211853688846254096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755344) (lf 1130534357481406472) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057856689) (lf 1153018271159943182) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1368227) (lf 1144021517400522768) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1130534359494672422) (lf 680011) (lf 680011)) (node (lf 1693418338057388088) (lf 8707655926492527198244) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 10134610055) (lf 3260687) (lf 9076861025044543668262) (lf 10134610055)) (node (lf 130304812884109) (lf 1144008874291871788) (lf 130304812884109) (lf 130304812884109)) (node (lf 125907571875973) (lf 810742496564248620) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 6493992579054663139336) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9076861042636729712710) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 1144026468625399884) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772246155) (lf 9298059838636526469184) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 7969741114352389636108) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 3449251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 900799095949033488) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 1130537656284774412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 792714903646765076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628540203047) (lf 13423370312) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107757) (lf 139650191573046) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1130511270958104632) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719037) (lf 7969876235535350530084) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335431) (lf 1153061709118554302) (lf 8560262117887677497380) (lf 1335431)) (node (lf 3288637449) (lf 878296495806578716) (lf 3288637449) (lf 3288637449)) (node (lf 12953575607) (lf 138552156323916) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652184) (lf 140750642249755) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1138699) (lf 3309863) (lf 1044931877553176624) (lf 1138699)) (node (lf 97318524510351) (lf 864791194952532022) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7969786148149640167432) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3424597) (lf 9076870070726705397868) (lf 44531361898509)) (node (lf 31339638579237) (lf 1144046255204073539) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062970472097464516) (lf 8265105225299742343240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735727) (lf 8707908114877520871436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 237595) (lf 9664225296) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 131951865233436) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 140754333892628) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 738672807629848598) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483200005) (lf 1157564758318907584) (lf 1153055656032239652) (lf 2483200005)) (node (lf 15772000427) (lf 963856087936163868) (lf 15772000427) (lf 15772000427)) (node (lf 141300197744825) (lf 139654889193596) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 17181925456) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3309873) (lf 1107986671322398776) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 1080969471201927232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933703852041) (lf 819754093865517108) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1098953083654373384) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 138548129792016) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 1130480481410842632) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12751913102) (lf 918841536031588368) (lf 12751913102) (lf 12751913102)) (node (lf 499763) (lf 100067235512366) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 1130534359360454692) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913385) (lf 8560036937906308562980) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 882796791798988838) (lf 2617319431)) (node (lf 95119232770189) (lf 878307491996762156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630403) (lf 8855337961075482624028) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3408193) (lf 1062957271447371844) (lf 112710479093893)) (node (lf 35737416605713) (lf 112155823800355) (lf 35737416605713) (lf 35737416605713)) (node (lf 1044953874296258756) (lf 7896107283534492270646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 738667310071709708) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 3342703) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8264925050528321617936) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1130481581190922252) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 9076861011850404134926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3557138469) (lf 11544059948) (lf 3557138469) (lf 3557138469)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130504673351368752) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 1153018272636338212) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 7231952435987167510576) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 864786796906020910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1026930679425286276) (lf 7527091331768779194412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 7969732104954111623176) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 3408201) (lf 1062977062656868432) (lf 9731956871)) (node (lf 864788446912544912) (lf 131948912214083) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388872717) (lf 8855355995265201438784) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 7231916387398939181068) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810733704834072708) (lf 3219847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 8855355968876922372112) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1153018271562596372) (lf 8389566565) (lf 8389566565))) (node (node (lf 819750800901554310) (lf 1335380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559197) (lf 117660629778496) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130531062167699512) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131228) (lf 9002893903664964468772) (lf 9445872513900345131228) (lf 9445872513900345131228)))))))
set_option maxRecDepth 524288 in
private def p36916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3df634b807304053dd604c809d00de05427b7c97f10bd22f64b688bc9ec33e344894f0591e625f442e498f931e264448d4eff9be23be63df8df29da338ec635c7bf1c7931460378534930715c44bac987123f25dc48f49738fb644f24b2d0a30f7e4292435c45d09b2145e025847e8a2319343f187710bcd00fe334874b0fe61bd401f85170a22212a28ac4d70d5d09b634586b0807f19a43a587f30dee21ac3f08817007e09b412e83e304e71dbc3c740c592fa210a01fc6690e961fcc37a851510d6205c40a80c50dee44b412386c704e6076411a83d304760984276803e83c307448c781e09177105421d48998f4a225e4c388538faa214642989748cf30fb43f5429b8bde1fa201fc5ad09f21de438085210bd217fc42087990f1e112c1d7831d069218f41cc82010d6217042e3857b0936123c29a80f11f0e00fc33c86a518d631443f481f30832263445d829a8cf31f644b9897510a2214c4c189650fd231ac1688740807f00fc7b781a31e0a3be41048ee2807f00fc33c8f63042a3d8233cc1a31daa085476b403f844200fa32bc45508d900fe32b81d10cf2078401f803b1da119e644b8899108a213c47988f11dfe3df47ba8679090b115c2424eff834600fc7808f731dfd3e364be88f29f0f04147c2cb2b1ef72f2c7bcc1c3171909ce28a886b102e1f84334874b0fe61bd437b8f790cd209cc1f1876f06761e427bcc27907fa47144204f718382300a3f5c7db0fd53c6e03880948a3b04b409d81391e011456334874b0fe61bd428a851d10951fa63ed87e89e271a2c3574ef7a2a22fe2435c0c50e9619a43f986f50fe61d2c41b861d238a19a428a884b8f1e1db63f191fc818b1d2c33487f30dea031441b85ff23fd031640b87e10e9619a43f986f70dea031413785150a3a098c13b86210bce0f8c420876d08960ce43c840c5902e20543f086690e961fcc37a86f7225a091c27c92030c7a192c3b791c30bfe21043cc83fd22ba0f8c12e826108960d241d786b104023c4c78d80c51f1a3de410a8f70818b031483690a90412407a062c0c50346212a062c0c510973bdc10a8f02818b04d401c80c510d6212c4768f73212608847fb4f7388aa1954259846c9e37419c84e821521f13c4e7898f1b0c3216dc78a8f8703462e6278dcf1b1f163dbe7b98f6b04123dea78dcf851e22068c5ce4f138f8a3c6c30c8f6f1f162e740d18f129edf3df41108f6e9f1715ac6124f1b9e363e2c87081a30ad62e62901c7f30cd21e3a900c25d07c547fe3108836a3fb1db42f3480582ba05e2077c431103d03ae075801301dd17361fb86d10fdd143e3f08425105a207434984010c02201435f81808a1314242e6850ea3f717e4365913ca3f31f8441691f7884a207a8facb9d038230028f9c605100947c627987e50e46207c1ec86c483031f7c40188050ed619a4326417b82f600540c0445383aa0124338834703d9114622983cf08a1027604e8011013547be038809aa3db015423d48499092211a8f5d137127545f6176917ca3bf168c8ef51e9885e20828f3c66508f147960eb83830409206e215881aa3c7165c24c51e183ae1a4410151df871e47228eec6630d61476e34c876b070e1eea8ecc31907c5475e1888392a3ab01540be51d382ba0672410c7e11041474633585170901473e2cf85e6a39b19cc02b847ca39724e447851c98ed61eea150c56b18150a76150829d07c524c64ad8930a38f1a5434e82b8a38b17fc8e1c4ed0a4147062fe85f1192d46fe3f082070d2e1a6c41051bd8d3608128ddc1d7040d46e6301888ea36f045415e51b5822a06f28d9c7e10e56207a8d8c1d70d3a081a8d7c8ed235b25b443551ab8802113a8d4c87f02e1469e477895b10fd25464b68950a34b1dac3c751a38bfe14828d0c7df1009467e4bf88eaa33b1a74102519b92a225b4476492593222492454c9851151466689c893ca32f24944c889809257250c495519590a624a28c9c60723230ffc0d8518f91e224e444c492f91d625fc497512d8c0e44b28c6c62f226344c4474518b8c12462a40dc7e11035462e20681b0a3131e0c1f987eca30f1afc37b496792ce1d0a8c2c23b05711ae631887b68d6f1adc31886b8a3071a4c3db485b931e1a9442d89610e8946064c186cd10a2258c3a34967931e26444b0485590aa259a8b0c3f522c145fe89b8980a2fb0ff4225517187e245c28bdc0df036145e60ec81db07c545de0b1802ca2b708ec13f4b79a2b62de416f8c8aa2eb1f7c20586f3100d45ce3528744a2971f6c8a551718fb617f43c187eca29b104c8a6488b930a222a8b7d157087545b60b281baa2d7237c461c985118545a623084630bcd459e2d8855f0ae945962af8588a27744ec3a351638d9a095a8b0c5fd0d9a1fba8afc31122bb08ec20183e2a2b70b841748b50a2b31f6c1d4878308761fac8abd13911bd45561d48bd6a2a7216c4928588a2a32ccc0e08b94a29f06c40d6840502f945361858370a29717f43f651498cde11fa472c99b0876216642c88e49177216445d4945908a25143175147a28620428a2c2972287265c45bc969116d450614b896111632644458513f82ba00b289ec7430fde44ee4b19139930a260a89bc991131d44d61fd844aa267100c13d513192fa2512897c98f13222372896c0e3111f10240d8485790ae223a895c4f30a65) (ReplayFast.packedGroup 6 0x117c80a81d7040a080c96f835b084e3f948f283771f3e16049814f6fa60a3fd401b9011257e3eec02f82171fca3dbc96152bf8d1e075c95f8204a60b1a3c26692c6a60701746db8455006e023442f885d12fe25f44758881250211b423781892032140c2b581571dbe3d9c0268349005a05fc05381a707c54afe8088385071e3e7c02e92bf0cca198c7fa9019260300dc9408f6f9ede023295fcfe504523f4495f901c936f4ac4347845f202a134424c86b50d6e497c2cc85970c72199480c8f9f20363fd43b4805d08aa26dc1018fbb25ff084c97ed2f51fa126de39782850e42405c35e867f0e1a25544af897f11b6251c43c862f001626dc93ec0f724f94b9e47d870d12722572958d005202a4b8c7f292e71f764ac431e86310d161a3480b86bd20361a240e9806108ae4bb480892a511ea23cc4bf897d128e2174317808d0ed200cc80c8f6725f30d243ca52ed80c24adc97552b1a02a4bb480892e71f76084c7e8806125f24b9c7dd868925f6074c0308457256202340198f6725ae122c47a88fb12fe24e44a3895d255e1edc38580370d6219947fa470b90121cbc3a890170d7a1c2a958c45710be21944bf88db128e23f495792b109154bee1ad806125ca3e7c1c392f9a0364a94479897d10ba023401b8ff50cca4bde35892f58eb64072972c06108ae15fc972848aa5e74a5c1dc52f191d625fc977c8f5231d4bb695b92e71f760184975d2ad01194abe31a87670d6218bc3a892aea5d3406c3a890170d7a1e7431752e780c2115c0eb869123ca08147cf835b070a406c934858325cb23cc47c897d12b62174443808d000a0622971d00500c2115c10b82291f763f440eb86910406418c1518285202e3cec340848911e623dc4be896d10ba21d407b800301194b8633092d0a5bf1f2480d52dd8d7e1be296dc4cd0d5d4b661c28204a5af15ec2bf91d31f3d4ad622e92b4a5ab1d5435852d3a5061bd2968d2c90d614b3e2cd91d2a59b1dac965c7f30f1d4b263aa901ca58f199435a470f8e5e202438e90170d7a0a2438752c388aa00dc23792810ad64b0c80c83491ecd3dbe7b788eaa58b00dc94052c3806e4a0480c86630f794b062bd87b4a56b015495a52bf8d221d6c35852bd8d22479295dc1d704094ae634881d7071e081295bc02f006e3fd422e8665256b135c23f52b38e9e4072958c57b0f754abe35e9016a55b219446d88fd231d4aae802901108ae15fc24352a588ae1a142be848aa0c70a948f0418d822e063424d9063013a39f2831c121095e3cec03d9004831b063408b8059254a39f403a807100e640147cf8fbb20c6115c10c8fe5013a1364808857f0916061c47c815912b63d9c443818b06b649bc1db52a9886206ea953c35b077106360c68e7d254b048479d807904363eea951c26b04b60f8a950d1c920314a7e8cf88f4a53b0a3c80b529b91b623f294cc011003a4a4e1a4817c831b3fd403a9005094201cc7dd80711f3e115402c8219042a3f947e8929320360dac3df92690b06406480e88f90892256c1dd8887069206340ac8f66a52701c40379293252f112480e52958f721eec34991f8a5270ee41c081b6a52315fc947c159030d211642288e8a51b190c396528b8b2a179a944c38720354a1e13581a7247519f60e9867d0c5d4a1637b92838c861e3a940c4550cba15a4237527f8f9e406228bc45f099e145a93ec1071e7549ee3b5866f0c9949e62b5846ea4ef115403584a10b0649d6934926b031149ce2e3848f0b8149c6337886aa29311748a4526f8fa21f2c7f28349203149b601a80311dbd061e22b848b030e49ae92a88f8a4d31a142c1848aa4cf01c404c52658d3201d424c5263808a050c913526180c6061a92fc6630d69497603180a1001d496e4b68874a4b3166424c52578c9618f41518079040549564ad888686b3137404e435586b20f441aa5253891e16928cec081233946ce21791b298e7494466383f718e549461f683e707d231f2927c5df08562072926c0450126006c074514f874e453a925c1d5009e079a924c39d074e2f9a8a7c3ad17a91e6627685348f271e6431a87928dff008c067914e8df71bfc31986faa48f18044178624a48b1f6c2fc80bb0b9a1b44921c25724832624455c969115534163c187851a0922be47388ae83df19cc0f7523f82ce00b291ec6bf0e5948ee05280e4a4731dac3c85237879e06f291ac10b005948ce0c7816306ae0ed2918c427072145de8bb83e2a45f18c4319872ca28f0a5c3ee9146a45b16dc5cc522b900a06ea831c67b0cfa418a907c76b241d48a60ae817ca44f029407452258fc21f7c41d47bd8ed61e523dcc7b90c7a1ef2911cc3503862e7a8b6d16d0bcd081e0eb869b040d48862ff8620a43f188490ec5dd0a65486e22e85ff090148663018620a42f266c46cc3cd11ce236290ac37124272654465c977119548463d2879f17ed483e34988150f6d483622e866f0901482e13d8283047a039a8dac42d236948263db87b5071e169a903c4210e5947d68fa81c703862e4a902c0a501cd25964b2909ea407076411e802ca3ff205441f4845908a23cc40b51fd803e19328c7c689102f115c244447988ba11e2154c2a9102e1cb28aec45700da122a89ec31107c5438602a8178a147075c34b864c909f205c21f8838891b227c42788fb09193e1e0b285950acd)) (q (ReplayFast.packedGroup 6 0x407480c901b264b1d6c991c66326431a34358531b89ba40440eb869126360812973c6b725ce4c7e7dd821125f94b9e0eb8691040a1ad41c7866320364b7e3e19018a57f0ffc0d5434ba5ce3b7c7f2900508ae01ac1a58fbb0d124ac426e84db20223fd42bf803d091623d44bf88eb08da4a042819019042240543318fd10eae1ac434692dea5631adc97a88bf9f763f942c0c2111fa10d2e802806b25ce3b7c7f281d70d22081410188bf200a115c9638ff506b601ac26e90110afe16047b380471dbe00f42138183036e115c1ad806b0afe16047b38db7055a0ad480b86812562122c95f88f511f225fc4ad88eb110e4a040c4901902ae0d2c0be50638d6219341218715057922fe9638ff5007a1a440eb8203050a115c35b86b50e5e198480a850308da23c4474893912fa22fc47990631fa2093c21c82eaa5cf3f9402292e71f7608447e8930f8292024a977c8eb12fe01b497752e79fca075c3488205261e137480892e71f3e4c6e1c792dea5cf401498784dd20221a440eb8203050a3f942bf806b08ae1f3c80c901d0cc61ac439787550e9e405480b86810d7a4b9c245530f8d22075c1018205084e01147f280970d6a050c3319019261e3e7c1c793138f86406a987c183036d4b869599016a58f1a44960c4db258d1606020856b02b211bc0c488e912fa2202043d013010e1602315c3870339021e315808725231a3c9828ff50cb64b8480a51778bc216924dbc341077518ae8028061010e045c0428db702723f443158fbb042e3f94090812d1e763b7c052930f136e406c960931b1f3e18fc320901d0eb6112435b8307061245dc27049b7a0224014030864f0c5236dc34689b70d6240543ad87510cb240643b592f91ece4a447cf838701de1eda987c2171fca40140308db7261e406c9608f9f26364c4c979531d86720a7c1f15313a626109c1bc829f25460f8c22183bb061210143558ef6a637193c97b530f8c9e4c3a98bc34907754c3e34689b70d6a405426b865b1fe94c361dd83b908524a5e1a0833707c546362768536810f021c987470b8d7a1b52043c089022e18ac7dd81d3042e084c7f28fd10e161a3c9828ff5010e406c343930d02423cec8c69297262d4636808901b0556405c97b84550cc6198480c90150ed24a0435e918ca5d31d4480b52c3a34e11ba043c70b260a3fd43158fbb04263f4410b8fe5010e478c80892c311e224e444f92e925f54c661bd838125454ba694b81d325d20a1415590170d064a9c0fc52e9822e4c5a385c62b1f76084c7e882171fca021c08b81211e761c2c974517784d6096c153805122ed4c5e97a8306a5d34bcc802901b25823e7c344845703a636dc1ad837906fe4a8c9898285053e07e41f1889b1142110c4bf88db0612251c47e875709164ba480a531386fe0de495180a505fe0c0c221875122f20f8c8958244a583115c1b5858324d223e44ad888703151c2e052900504263f4410b8fe5010a36dc34689b7202a4c5c808870b070e25743ad87512582110c21e82f305f245e4077912b0f6e09143b983e292bb1ac435b866509c11c2e346868908ae074c7cf93130afe122c47a88fb12fe24e44a388eb12ba4abc96187b71fea1c2c33286b0a62f1a341098fd1042e3f9498b83870b361eec8e483b9033a0edc3b9844302ba0d5a98bc2131fa2085c7f292c1087a06ea98ac0ef0af61ee2989c38103754b0610b8fe507720d6c1dd83110d12115c1098fd103a636dc34689b70702405495182ff06120a140fc889b114225fc46d894711fa257c957848b0e164b02988c31d06820d0c7b390190ade05640b852b1a562406a987c12d1dbd4c36268930ba5ea1ada92cc68f08be134492c530985464782983c37907c518ae31591e105464bee0908f3a8a33146428985e6a5b7199496d52ed8b360672971c56f2031478e22f868d09a2478a831d0631edf405c4b7c681102d18ae09c8fd08b03404c2c0864f25c63eec1098fd10c561a3c98286b11fea1d5c32d90148c574bb480d92e31f76084c7e882171fca017c31490050c564b843ab863d1ede084c7e882171fca18ac3ab86b70c9e135c7fa865d20324b2c80e47a9853e097405582448c57406c02f864f0c5618a46db90150cb2196c80c8ff525ee18f497d9011254a15f447d893912de4c0c97a87a8a6070d6c97947a98f52202480e8449107e4c0641c92ff8c02188297dc45d09ae1adc3ca91e70f1e1d6c20391f2a5db4b8c7dd82131fa2085c7f2864f0c5236dc34689b70d621ad480a875b0ea2196432d90191fea1dac26b84cd2022401497d87b723ee0ee2971c64f03ae1a4410286b10d6a0d6c976901b25c63f948f28f9f25fe3fd432d92c9a592405297fc4d7099a40449009004a5c74b7c80884d125c54bb634881d7040a26dc1c290151fca196c97193051fe94b4603092a4a57f0e241c683e2a5631f247f245818b02404a936c05d2601480634292e48b03160433092010d1e4b42900c581136e406c80280610d0a4b843488fbb042e084c7f28fd10eae4bb47b7d011254a23ec479893912fa227c42e92f303a60d6c0fc8285252e0c04137926d01191ff637a86f90ffa48024dbc6610d1a1ac43ab8fd10452084c7f28fbb070a4aea2c0d2b10d1e26dc8088f6f203616047dd92ff0d62198c3e090188b034ac44db8f6f20364c147fa90110d1e) (q (ReplayFast.packedGroup 6 0x40428ffcfd11e760a1c26e91fea4031094415844ea3ff47fc5e1417182b215ac0208170a26321ac7fa4083a026020c043495d88060d5a041c08300ee3cec9008fbb1cfa03cc02c913104263f44090895d11e625f442e90111cfa401404680371fea199480e84490eb60ee4136929d253525768089005254a25bc80d90170d1a1d444ae5131a00a4adc956829f82420232041d2011f3e40147dd868903a603cc22b8059010640442bf848b11f624e444f829f1fa244c408b92b2a263401434490111cfa4b941b592ab20350a7e1098e7c810748047cf90051f761a240e98e7d01e6115c02c92eb022e04e47e88083203649a41b588fb1272227c95740839cfa4bac09c8fd1025a3b7c08b920101063e7c8028fbb0d1203cc22b8059002200746db829f0af6164c24588fb1272227c9478f6702f205f40d483370bce44c41dc843d254613b4913513183a60d6c98c83af03f20a1417f429f8d1a39f495b900524023eec34481d301e6115c00f8011003636dc8989287053e0e041bd931907c6044c17f8303048a11243ab864323e21ed214fc01f00360edc1dc87bb066e10f432192a307c60a7c12251319b6e3d9c89893192476489c30381af088610141dd52eb9cfa4adc90090051f76016497552e38ed61ed2959d2ab20360dac957c1f9203a0a14224875b060d4aae34692f512b944c634691c90f76406431a86b50d62135c3ab8ff5202a15bc32e92af226211ba93ac6650cc64b8c7fa52019cfa01f47cf92ab202201e479d80f30d22401402c801f024215fc6db9275118e000c7b39201076e0ee410083370682108414283e3055e405c958d32b12dd48061ad83852402406a955c0f3256e01e479d807d1f3e1a448028059003e048493ac4571b6e023443288db11fa49a44b7901b202e0e141db83b904020fec21082af07c60cdc18a8f670f7615ec46351ff885a06da463c03324ea0232079c0f300e63eec7f288c700e6137495848c7a6524042079cfe51cfa231c8028e7d01e6404403c8f3b1fca47fc0919326a3ff401473e80f3202201f47cf857f00b24aac00281870d0247fc80b52aba00a39f4079807d1f3e0164046886511b623f495551ff8d224acc4ae40f39fca03cc03e88c7842e3eea079cfe5042e3eec7f28f9f256e115c02c8011003a01e479d8121011a219443080f311b625b447e889324d225bc0bc901b202e06840e481cb086610e43098fd1203a1d448ff40f38d22115c02c885f10ca25fc46d88eb11fa49a480d88c709ae3fd493a857b01e54ba63148816a4eb219446d88fd090f115c24348c78d22497c46343638b060d8c93a526d850a03e28d3c423036d03ce7b380f3203219742b7846e81e7198c3b587950f1e1eec1888407069d026e33286631fea49b480c4087a026021c73e80f3022e026c199c4d5013908c68d3823082b7497c989409b81e6045c0438e7d2026401422b933306b2026c049901109b600540178047008a3fd47b38edf0ad6056c95e83331f7601b4344933709163f4447a897f11d64ba4235846f203213e4281864f202a1d5c358863b0dea1fcc80e415b810e39f480980f32666045c04d84db1fea0d640ad5333822e3f9404d809309ba4ccc8085337808a04cc76f5333808a3b7c099932681e7021c73e9013266603ca99ac1d723394cce26a93051fea0264023804526654cb63e79010a62740647f291e326254ba6017804b25023fd296bc047012545f621c82dd17fe45f45d9528987fa09e2463cf671fca40641aa832b17ad0d2e344932d25d103ce80980871cfa4cd426e84db20223fd40798093008e3d9c2b58b36866715ec2be92890339056e80880871cfa401422b8f9f00d615fc0ad81d30d12122c47a897f11d6211c43e8093005e011c0228f671dbe05642b5800f02de02d423540f3a026021c73e900506964cd426d8ff509ba404499b8edf007a0ccc95e8fbb0d12231c7e88147265a405c34587510d62198c80c80f32501231e95e8fbb0d1201b476f803d08ae0b0c0a888c7076e0ee41fd933b06924b5c80c848b253e4a0299dcedf1ece06ac0d18b9103e6040c5c648c780da0e1c94d901b05124a9480b88f512fe23ac9409019203a228e331874f04d90cce80980871cfa40141a5933509b63fd499b8edf007a024426e901108ae3e7c035857f02b61a2424588f511f225fc4ad88eb10fa221c940901904623d9c1a483b706b606240ab817c846300f40ac856b034605ba0add00520223e7c2bf806b2026021c1cc84571f76075c348820506b60e1480d85a924d223e411887c112b6228c80c888712d20624463815b02b20ccc7b3834917b94cde802834b266a1374808814902863f4479d8067266e3eec344828700123e7c94d933987724bc621181bca5371a240e9835b070e07e480d88a125364a92079cf3b00ce4bc2004c06708ae15fc245818711ee00244b6887501e54cde0eb869123ca08141be81b6a66b4c6c04c804b008e3fd4999cf6726620a8480853319ece3b7c0d18b95035a180c2e3532f88ba11fa98dc04501314b9e2bd85c286973f941a5864f25ce137426d90111fea196c98d9014a65b01b40a481471dbe3cec050828f102e4cae07b931fa4b623da98dc7c9203a406c3aa9320a5cf3f9435b86b50d224c7a1a5cfe506963e7c97384dd20224c6c7dd932984224c9e7e887cf0f92) (ReplayFast.packedGroup 6 0x21c80d926911f2256c443858303ae1a7c5038c0d09c601543fb820303fe18c41ad84810312055c01681790dff181c37f47f7800e39f410d8fbb01061fdc7e848c7800e39f4802821b1f7600cc93e80791e76231c963901a918f001c73e84af0b06063446352c7800e39f4257821b1f76075c1178fe501063f441c2869b0402404c14fc8f312fa217414f527d9cfa05640039005095e115c10d8fbb03ae08bc7f280831fa2021c80d92690b0623e44ad888703120d6c93e8204810f075c04352b98b32170a48ec985123949e622a865524f1241622b8904a54323c480851ffa51a1ed23fbc2a323fd0d0e1a187f70f254a462b7927f88aa11ba3d4c6c10f5149f60ff8697054614e293ac3830771496622483b8a3ff0a9429c51e3902a1ed2809c2a51edd06360c6800692bf001c3e692a092b319a49664957800e255633d8816925324a400348f191e2001a264c1d7099124a63e2901a821b043401649058afe122a478c7d11fc922963e690188b03017c2c081d71f7522160eb83852339218e0eb838f23391c3e2c285d9125225dc49b458180be01747dd8f9f09930e0c8ce448d8f8e406a1d9c7bf203508ce03b81bc82b71dac33792f8810f1a6c96c40839cfa08b4003400b82b20622003d013010e1a3c041849b24be40641199011000e3e7c006800a800f404c041849b0d6e4bf4041849b010e404c11990110d1e497c80c800b0586020c24d815b091a39f4043807520264b6c7b382332022056400380690d1e1ad433090150c6a4c147fa845f093215ec35b84c903120d6c3db871d0e1e1d844aa882b12fe0ecc43e831d02e1132604390130d1e020c24d845f091a39f403a84990b3a056c96d8f6702b2001c0348183260a3fd402086b50cc2405422a86390c6a1adc0e98883110e25fc4ad88eb108e256493a800f0e1e140c04f87b71dbe0dec022923e8467020c24d815b091a39f4043807520264b6c7b393051fea11541cc868f090616b42648099120a01144a18edf114a23c4119448d800e404c041849b23fd0d2e03f9258801b117c03f85a30931001e0038fba80171f0480d4007801a39f40ad9013010e1a3c041849b24be406404081d7040a0e1480d876904060a1496386b70d6a4a447fa872f0e42198422a9017202a19fc35e870d12aa257c4bf88db128e21e4317800700161f048088359022e49f2006c0870102404c347815b23ca3e7c02e80830936497c80c81d7040a0e1480d876906b6080c142845f093215ec98286b70d6a4a447fa872f0e42198422a9017202a19fc35e870d12aa255c4bf896d128e2214006415b82b640447f2858124fd056e809808702b601d4246415b82b60d2a2c0c0870106126c809868f24bd056e04380830936404c34780811fca1ad43319019265a404c041849b010e1a3c0ad448d9fca1a3c041849b23c6218a006c62f001a062223fc7510d65021e0438059200a115c809847f1cfa01c4039806f1f3e3eec79d81d30d121604345868d202e406c147858306d612322c0c0830936404c23f8e7d0b021adc80292c11fea127c808835925c23f4495c82fd254d4b8623f8e7d2026020c80292c11fea127c8088359022e126c35a8661202a1adc043806f1e7601cc7dd805925d64b8297ac96d10ea03e2975c2870d124bac4af88db10f203e22c0c08708fe39f40398fbb00e23e7c7f2835f0b024ae6802808708fe39f40398fbb0d12074c0378f3b00b2020c24d90130d6e1cbc3a88757202e405414786bd257207e2975c6bd0e6a1c3223fc087010640142518ff52026126c3328021002211fa4a7c97f129d123624681f8913713b42f34087a00a020c24d808711364044256849f1cfa4b967fa929d8096026244dd29d11354b2607b887192fa21c294ed0130106126c9854c4992da255a44dc4570106126c8098fd1253a0d6435b92db01321cbc7b3804b008a3fd476f88f10cea1a44345868d1f76405c80d81d3051201b40a881a3189207e444d897f129e4b2496fc24f0cb6140c3854c4986b60edc1dc83fb0846040c0d588210f423122478c0830936404c35b872f0d6a193c3309015049e140c93a88f11272254c36a86bd25c14a767e890131cfa4a7434882131f754a7694e8e7c810f020c24d90132616021a96dc04701314ae638688a111b6257a95ac66525694ade22e805108fd4a76809808309463fd4332929ca4eb19947fa864f24ea010423852b381f600b2957c59b0b8522fe4148624810f021c45f52ad850e03e2955c203250f041c04e4087a026020c24d930b1fca404c943808720261a440eb8203040a109c0db5287a50e406c955866325bd4aae809869101064a7624d86b4a537264446983cca50f4ae48094863a036497c96f409b910e256c43140879fa2404c34881d71fca020c24d80870d6a080c92f8661055a406480a9287008e011404d5287810631de24d809881373b7c13e8f6706aa093c93a832b18ed021e7f282291cf9020e8098087010601ec79d80751cfa01fc7cf80811f761a3c943901104263f4497b812101354a1e26891ff84264c2c7e8434b9cfa3eec10b8fe481e71a3c96d4083810e0164809900508ae03cc041807100e63e7c7dd868923fe0d2c808857f091623e44ad88872606062a1a5c4dd06b21adc08b834aa3ff01cc7dd806f1e763f44143868900e23e7c09391ff0012)))) (q (q (ReplayFast.packedGroup 6 0x75c7be8697055e0acc3b340058106001c34f809b000a40443e887c50f963f9480d9019203a02d40ad8fbb09be11bc1c38381042a027433e8fd0800b026c8028083000e36dc002849b09423fd422e927123da40642e185c70bfe1efc80d8593113502d60398086800b026c0418047000e401433d80051f76074c1d98fe5016a0a7c80d901d071a3f4422483b906b60e0433e809300de3cec4ab88fb1272227c0fc8285051e0c1c3a990168cfb020c236c147036d0e3610a80068713236c4504339902a1ee214fc0070f7e407480c821506923f44102c449077502d60418047000e01c40ae929320321efc80d8387259d0016041809b008e4014003807306723e7c0028fe5010e4b6c80d84d90f7e3fd480c8349076e05f41ad815724ed001619c8f9f010601cc0eb80b5000e401422b87cd0f8e406480d901d24e21a6c7fa87bd11ea25fc4758959202a08ac7e8829f040a00141c683890cfa11b23dec0070f8e406c3e690190ed6407433d8457091615ec2448f6e8673001c19c8fe5071f1f1c80d869b0b360e3c4af479d814203d23b3c2050ca70ddc1f1458191ee25b443a80f4816b020c003864f0caa44c204dc007200a3d9c04d88a51f7602d43e2901b203a11bc00384ab0cf6115c1ad83871f3e15fc005926b091511be003821524b23f421bfc1a3018102d600386a9016905b62768524816b026c80888a51f763d9c003900508ae0dfc7cf80b520321efc80d901d02da0dee10a8fd082db40640418f6708920ee41dd837b06ae05b47fa84d9013a0524998416d800e194c020856f25864c4205ac159000e19ec6db82151fa202d41ad836b0772406c224816d030e0d6c98a416d8d2647242bd928e816b020c9388ff502b2001c93b901b08de0dec1c081d3016904860908816816b001c04192711fea056493b901b0082195433d8457016a205c47a897f11d611b43de867d0cd2405205ac00702b2010432a867b08ae020c6db831d102e23d44bf88eb108e21f4236800f02da13e405a85808cfb020c6db84f90a0616062c08ede89131a4c8f1446f800e19ec6db83b908924a3c2bd91c90f721a4c077437f810640447b38457000e01c44638ff50caa01041bf90190f7e15bc80d846f070e166c47783b7033a256c18e815723510dfe7b380832022231c7fa8041000e19ec22b8489091623d44bf8083118e3fd4003865508ae23ac23684f91b6e08547e892f306fe0de42c08edf203a140c33e876720291226808857b09120d6c3d283b920361dac94a85c0891315ec0419011118e3fd402080070cf6115c479838706fe0de480d879d203a08547e8867d12fe23d4244467d800e19540418db7128e23ac33e846d0d7613e42c08edf0a06405433487590ff923ce0418071000e0ee40ce82150d4a00547e88bf305fa024a3b3c6690fe61d9c3c748c78096136493348a5810601cc8028007114a126c25092e4914b020c04d8073010e406c7b38007200a19ec19c8f9f02b2160c0c34339800e020c039808720361efc80c81d71b6e0e0c0ff8205076e0ee434b83fb067210841f182ad0a71026e04d92a08fef1f44808409b9fca001c8028083013612847fa92711149026e7f28007013608647dd409b8106026c7cf800700e23f941b1848c8b030524951924c86c7075c1c791bc81373f947b39005010605641b1901b07663eec039829f01350ece10c8006853f401434d829e86c7115c1b1429f83ae0814101835b2026048647c895b110e061204dcfe5000e08ac7e840898bc216aa041c0071cfa08bc7f2808300c2160480240839cfa001c1178fe504363eec0448081010e406c96680831fa2001c73e821b1f760224040869d045e3f946db8a07088626dc0418fd1000e39f410d8fbb03ae0224040869d04060a8c79d82a5050a08bc7f2919d06ee0d6c2648f9f08be3d9c0ac809b093612ec04584991fea15ec2c881890a6e059c44384f512b600b443b805101ee028476f409b9cfa001c1178fe504363eec04484c91f3e020c7e881d701021a7410182a31e7646741ad8159006604840c2809b0119063614280f68113001c802867b08ae39f425783b30af6122c47b896d10ea086c7dd81d7045e3f940418fd1031a3e7c1c1807d03fe0a141518f3b01f2022414f418d800e401433d84571cfa12bc1d9857b091623e44ad888711e625f442e821b1f761fdc03c818d1e76023400292608fef001c802867b08ae39f425783b30af6122c47c895b110e23dc4b6887504363eec0eb80831fa21fdc0018005011206241ad81ff050a0a8c07b8f3a8fef39f400390050cf6115c25783b30af6122c47c895b110e23cc4be885d04363eec0418fd1011a4bec2bd81d7054607fc1ad818a853f4014003867b08ae39f425783b30af60a7c24543b3800e39f480284af04363eec0eb822f1fca020c7e883b3070601f40ff901311ee25b443a80831fa2001c73e821b1f7601f40eb822f1fca0e0c0ff82a31e760a1409080f88767001c7cf88c71ece39f41178fe50fee4a6480c801d04363eec0418fd11b6e4b1c8ea833706820a741d981d7070a1a6c10052c79cfa001c7cf821b1f761fdc03c8f3b200a12bc34f8ff509c600dc60692c70b06406a3fbc7f71f3d4b363e29010a4fb13b42994a0783ae0814101837705391fde73e8007045e3f944638f67200a115c257821b1f76) (ReplayFast.packedGroup 6 0xffc0d751d19f4215f47d451cd9f2e3e8c10a8f98a37f0c4c0b346af8e9e1aba8dec073012d46c634692e292df25bc7f48fb5042a3f2a8d4c607035946762b78d10a31f21c407a5189807a19ec79d929f0915211601e8f3b0cf621128bdc07312bd45d627f9163807a3cec2a99161912623b2809d0130371457e3ce8ee0a29f19ac0b64f9f8c32401a7b3c04b00ea3e7a76fcedf1ecd45363ad86b6a2971a2c29c51318cca4cba80ec429037d406e3e38f34a03313fc32b501780ce3b547db8ff5014203d4439925b233e23dc80ad2e90cad404e0389267202300544a44db39b663f8a102c20501e940168048fb9042a3f3a7faced509fe3eda7f2cfe109fe3b62606c5b318193f467be88069f771a5424c4f9f893218c49974f878cf61cfc40b8f7d9ec215627b7c73f0e7240b27b3cfef0f8a3fa279dc4ff1ee53b7e3e487d1206139f639f873d205536de2f085349b6b109c1c94db39f9e08ac80449b7818e00b24c8c83508a126160ae894892ff180c0d6497d825204d476549778e9e1ada4b7c96f1faa08447df496f843208ac7d9496d846218824b4c53912bf0a944adc6970405255e3e38fdc929b10c40de494b973e07146014949833a10a40de49478cc21aba4a1c69d09312506094813f1e6524e63478498926f0a7c310493582ba48ca499c69b2411061e035818692531f6c8fd49178d2647fa487c3f7248900fe35f803e921b075c8df49098fca179a481c3f722c52406022930e818b01bc062447f8d1611fa39ac73525bd23ee22e927a91e7115c93448f18866453a154c753055117363ed85cc8a1f143c8fc45158cca1452475c60722f51fc63ed87f0834b067c0d2446988aa11a2235c45508d511c622a847091cf0e6c8a641f983a607e2245c457091520363ee880c90271f74409480f8fba203a405c7dd1015236e3ed916091af1f6c8c447ed8fb61fb23f7c7db0fdd20463ee8810871b12dc1c648d191ce2342448c8e7112123564a1894091a7250c487487991b621e2437c8db10dd219646d8864909b24e442648c992d22432462c969120521ee4b4887a918325dc48048a592ee231243ec98510f9210e4c2884291432614484487f932221fa44fc991119122564ad8894912725b448b488792da224a434c97f10d1003e4be800e8c5f25343174883929618ba440c9490c5d176649b85d890ff24cc2ec487d926a17621e6c8d70799210e46a83cc801f210c007484d909a003a43ac7f30cd24a12424c6430ded211e033896e903f12b496841ef83aa07ba40ec1d71ef920662318f86900f01b48c748038fbe47ca400c7e123ed1ffe22e91d08ffb11748f347f780fa47923bbc7e30eed09160ec82448f7b1f8440c47a98fc220723b3c7e1103d080e0eb82028403075c10041ed83aa07b20f4c1d503d107ae0ea81ea83ff075c0ff447b88ba11ea240c45d09011b163f286c48cfb1f7c40145938fbe20022b3c7df0ffd126622f84988637076c18d447d88c6159a0f3c1d503cd11be3ef880687670fe48a5438f88ba11f21b1c07d06c5003634c800c86f701f495e42af83b21ea20b7c079261103be3f080ee814702048d8408388ba4732003c60522e900160038083014601c40b79005000a019c0368f3b1f76075c15781471fa208ac7f2838306f50abe157816f200a00140368fbb0106028c03883632036019c79d80070126011c0228f671dbe0e3c15a82a323d23f44115901d1fca0e0c1dc8445035604cc0d18b490f422d0a1c7c1d7033207fa1bdc10303fd0abe0b79005000a019c79d810502de4014002806d1f76020c0518071012600540ce8383055d0da608291ee86cb051c8f742af855e3f92102c87111d105be051820502de4ae480842058106134c808816f8146001c3e887c50f963f9480d90190b46476a051c0a31fca020c7cf8007040a01ac0b79004850701cc0eb82a3040509f613e83d3050508c62ee8536840b001404180a31fca001c0b7c16f071e40420b7c8f1014705bc04182052022028c03981d71f3e01ac03190051e761a7426992aa82df020c1029011014601cc0eb8f9f000a117c34e919d09a6080c1ad92db0132027424c8285250e3d9c02281170af63cec0ac8edf03120284443816f01ed081604180a3016a24a20b8c88702df256c43b40a39f76001c1bd8f9f1f760ecc0518f6708de081480840c5828e024a051c069000a020c06284cf1fea115424d846f20220e6400381d31b6a36cc0ac856b071a010447488ef12fa256c421888110fe003c0b8816f04623cec051818507e20d941b483cd11a6264446087cb065d08c60348005010611bc808800700ea0dec04181470126020c02580450b263fd41188ede8b27020c003802f00963fd425b9278818b11bc808808300d2001403a800703a60dec04180070132027402581471fea3cec25b80c488df020c034800509a6001c2378f3b06f612360a3809c88df020c03480050702406c1b5800703a60dec041800509a601d404e92db013205247b3802f00963b7c0ac8ff508aa061492e884911050ece0038fe50fee3e7c7dd8fe5000e01a40028083071f0e0424640c588aa020c003802f008e01147b38edf02b249e492e80c511d10e3602092788703134c22f859724c90abe00387d1071e4042102c0070fa249bc7f2820520390a7e2ee853482b7109c8af409b80e6)) (q (ReplayFast.packedGroup 6 0x27c809849b0c321564489887100e61a7410182850d3e1f443e28edd10c6132405a8fa890c73b7c4318f9a9dbb018c07c4ed59daa402426e90069dab134c26a901e9d9f027c039868712d23f3a5c2c7d10f8a3f2c05a8fdc8d0f027c039869d236a080a314c7d11f95027e002809f128218a47989013013e2e1479e8f3309ba1a1a765c423089d2e160029013093618a4798809f1e662e1479c8ecb0c323f42765c73f0e7a1ce479f8f4112fa3d0a5c2cf3309aa1a1e10a8f3e8c531a1c0338005013e404c24d8129170a3ecc7658fbf09ba136c7de8fb70c323b3c2ac89151226467c7c68817108e121c3148fc30b6225f423484fd1f813b3e002873d0e723f044be8fc29d97019c24d867b0e7e205c47b88930ab2184c30c85c11f792e16002809f02521a1c03390130936201c47b925b170a137426d92ad100e23dc92d81291fa63f3430c8f6909fa3f5c03380f9051e25f47ec4b85a026126c3438005100e23dc92d812900ce4ab4809849b0d0e001404f81291faa2e147e9880711ee224c3528ee30ab12e1604f8fd52026126c3438005100e23dc4498129090616b430c84df1ed2156427c872f0e761cdc7eb8fd91fbe19ac35f86f50fe61f2c7ed48798cb6028401e824f018646bc32b4873850e04ac03280a1007a13fc07b887310e221a448980c305ba1552343c09f2026126c00281290d0e3ecc7dc8fab0c32134c26a8fbf0e7e156448988711d9e1f143e592651f8e3f147e4806323fe03e41458fc28d0f06e4809868709ba135426d8071130a21e244ed1b5179521e67f99007000a3e7c7b289371f151a1e04f90130d0e401426988788d0f06e45c2809f200a0194002809f0252404c24d86191d963f541439339000a0d6c1c390310d0e1f040fc902f2066227444985591cfa00fc7b74ecb842a1f143e58fdd23b63f6a5c2c09f12dd25f634586610e921ac243ccfd3042a407a04fc09f1e62404c24d800510f23cf426e84d309b23cfc79c8f3724c225f440386a51f3925f60a484f909fa49341378f4092031f1c3e68f471e8a47fc7a44879813e3cc4809800501ea3ce40dc8619093601c44808ecb12fa21e479f84db1e6e13fc7b4487990f23cd43e28f47248a3d2243cc7d10f9e1f2479f8f451e8e4c947a440f5a026135479f87d10f8a1f2c79a8f471e8a1a648e483870371027e002901301ea135404f8fb909b63edc24d812910f2052476a803d202d21e6002901301ea137404f8fbd0c3204a426a8fb920222e142bf8f96813f019480980f509b6137424d800510f2201c47a88f7233e21a492d8edd1fee04a404f814922bd3b76809849b000a21e407a84db1ffe052430c8117100e23f41c488f71126496c34480651ed2156427c872f1dba3e9427f84fd1dca198413686b11dce18ec14786f903f20bdc9534fa580ca3b6c050850101ee3fec147866104da3ff276ecfa51fca13fc27e8edc9fff40440dc4b85926e2e127d2cfe1025218643e787c90ab23ffc800872f26453b7677287c90cc24c847754879a02603d426d84d509ba126c0028ff31dba21e27cec8f711261544771c6130b813b867d28fa89d9f3efc92c8fbc908b40243e88fe28f3b13f47b940f581ea06e2102d1610aa903d67ce901309360014038890112fa3b84033879d01ea3efc4228ed481eb404c033800500e224044be849b100e23d447b919f24b63b8c32a820501ea03e4001828f1ee649fc77384fd1dca2614767856f1dda00fc774479d8f3a3ef426c8fb68f3b019c24180711202126c40388f724b648cc26c879d1db53b867708fab9f72134c7de4ee19fea019477084d31f564022770c065203e08147704ff59fea134c9354ff5a00e133c7fb4f9d8372404c2d692851f3a119426f8075093600148c78ff51f7d463e032890112fa1194808918f0fa21f1410292771dd64914776528583724a147df87d10f8a3ed47e392451f914a160028071120225f403390130936201c47b925b11263b8c30c86a50ab149663e88fb49f3b404c0dc818324b2133c7fc87d10f8a1f2c7ce8fe0a4b340243e887c51fc640348079245870e49627b4c8071ec2154a43ac75104d9027e09488750022457c07a8003013d21d648080931dc2011c1bf8f68813f40a43ad887509fa4914810809f04de03dc142830290eb1d6c32b865b0cba4084812826f10e90dfe0208129014213fc1bf501180e2404276ecedd120121e67cf88789dbb01c40dc48799dba13fc0328edd0142047c43c5261a4c23b2a93dc4490ea60c1a93cc44906113eae1028edc9dc701c4480879d1dc53e9e449855a9f4b3e947d591ff1f4d458e33584809feb240476a811f0c323edc76a8ff522c549be1bc819c90f303d443c8552a31f463c77142058142081479d5011a022024a437c553018221bc48c518f89fe00f4050811f24de463c2b588671ed6030402381a1100949be08f80a109fe463c9375277822e052430c8ed91fca458a937c8e908d51dc63b88488a4d713647f952698b662ce2932cf971f7a1f143e58fc723b63f127cecf9d2002476c7ff5261a5de3cea92ec5ff0a3d491627c84fd01d209bc8105233a00e3ef477080650142047c2c0c581100d48267b085549e7700f479d51ff8ed612228fdc65d24fd47de033880723e702842c051ed80e602628f3c68d0d69479639e80f90aae21e643c8918a3c7) (q (ReplayFast.packedGroup 6 0x40da6d8c7370b0202740a48db122363e4c79281a3172a083c0d590370812101402481e68e6f441c24d8737223636c68a691268e6f126c25384b321ee43a403a929c8b03011c2c091110e6e43dc6bec075170b134c04c47378b02444443b8f5f00ce1cdc08b8149220e3c945c28d7d20ee45ec8f98847223d35f62c091110e6e441c5c288771ebe0524792811723ed2e16253849d22364ad48744737808e2e1483b873701392e1603980928e6f160488884d921d2137488d910710ee3d7c033867b0936205c47a919f1e763c940238219219a083c81b8267068a079a2c0c047170a3ec4038809310ee3d7c0238b851f6235f487b806700e2045c0a491071e4a186425280a10b0241dc8bd911f108e23dc92d889301ee1564142873723c2446a2c0c0a1094a019c2c04d7d80e2024c08b8149220e3c9430c80991893441c24d84cf09aa43a48ba911a970b21dc4abc183037121de037814710ee43a4025809290ef051c037809310ee41dc246849b005e012402390371f26197c107911b09ba135488890f7120b15ac977927e90ef21dc866806f054607fc1c1837d037521de43b9037120301bc0a388f38092024a43bc2250416446c0b7907690c712c488348458096136c04b47c380de024a3d1c06f0e1b050c35dc04501251a1e0a180928a53444410782190a4740dc866845308731f2c8914341a35e030a15ac5230bba14a2159c6eb0ebd069e15a81898d2e46ea07ac15d2565027e15a895a8137063c016403fa02600fc04d8f3909a603d479e409b8136027c00284830a7245ec4a0415780d6241204dc03f013e404c24d86871e7210e4797806b0d763cf42bf82b3016a3d1c47988f924aa14e46be80730d2e45ec04d92bb06b6002c79680470682024c0a881a70312055c0bb42b3807e1a1c79c84391e5e1aec79e857f013e14e479a80730d2e45ec1018f33056608ac79f870d22fa30ba386c74f1e911aee809809f007e1a1c6be84dd1e7e1aec79a80b51e8e1efc7a28f311e911b0604d85388d7700fc80986870a7213744808f3e887300fc3438f39013e01cc809800506c63d1c21c8f3d09ba3cfc35d869725760e0c80d46bb8d0e14e221cc3631e8e126c21c8f3f06f61f2479a443986c63d1c2be86190d0a01cc21c869722f64aec799838304563cd221ccf430e6e3df42424343850a2072131c3e304c61b0477341cd807a13fc0c541c991560f320c5c555122a244c8cf8f8d2029061639f87371fb105c6188834e81f31a6c101403f813e00fc05a884500ce0014809849b01f213741bd817111ee205c24387a323a215fc813417180e61a44101828502524bd207cc0050252027c01f80b5108a019c0399013093603e476788630d2e207495d828507063d040b88817090e19ec3d1903082e304a403388f724b63b747d18ee31f0d03e60028129108a019c04f901309363b3c0b8901f1fa619ec40b88f724b603e4142828b103a408a0b8cecf000a04a404f803f016a21140339013093618645c28dbb206205c43e0809b205e0d0c81941719daa3f5201fc005108a027c0399013093604a401f84dd0d22136c10192bb050a0d6c79b81850f360d8c431870112fa05c47fb8fd31f42408476e84fd0e7a21c4489855482e304a4033861902e23f2c7f08feb09fa47920b8c0670f9e3b842bf8edd02e2062a0c2d0130936027c422803f09ba136c79b8691000a04a4033870d12fa06147fb90271fa6408434284fd0e7a482440b418592fa18640c28fef1f963f847f592a509fa1cf47d388f6830b1f3c3e4903d2082198c3a786b0807f0014094884500ce027c0399013039a3b3c35d8fe91faa10e401f90310d360d8c10192bb1f460a141ad80f910ee495444a81850392055c0ac81a11ed6011c0bc403fa02613647fc800502522114033849b0d0a1f0c40b902f206623dc449870d007e39f481584fd0aa91c3643188448d773b3c809809f00e621140e684d9000a04a40338483093619ec40b88f711261c3435d873f045615547f78fe11fe213f43df8feb1fda00fc29c470d80ce19ec40b88f724b604a434d926d04051aee4ab8fca839b0014094849b18921aec76f86190d360d8c10182850e1a3fa47ea843903993126161895f18923f9c80f8db30f8e211c81388f70d360d8c92d8db098933b7c34d836304060a14386902d1f461a04004470d8cf61f440048f9a8d77019c002848303ae126c26f8fe7203e3f4c3e387cd0cf61cfc81390252052205c34d88fb23fe23dc35d902318921c325c2cf8717093d060338fdd1f323b7498f88f28e1b0a2c3864f37890625a20e6cfa31dba073444a88769dab40b47b78f7d108d3b3e4228483013e25a603989689b673f4c4af90229b63080c7d082851db9218e2418538908b027c8098ecf108a3fd476a88631b6236cc05a900d0f7e402c8078f318a720d0c04d4db38d3e0b0c6d94ee7814e0912431c0050e7e04ac161809f00e6404c24d84d30d3a08ac7f384c9016a3e8499a8203204e0df414287bf1dba409481488711226155427c84fd204200fc33487f3057a090c11d86fc908b027c4228ecf000a186434390090d2201cc95d8203084e0b0c0eb8ee710c61f3c3e4900b201e403433191b10ed61ac4415906310522aea773c43910c73f8c1bd81b8908b027c34f8863108a1f1405a900c90c70014767873f0256) (ReplayFast.packedGroup 6 0xa141518f5f01420464958412180123b24030815903a23d7c15181ff06b6048202cc65500123b2425d8227206e08b4858822f219a086c83b8e590a521a747af8a0700b60464132833f011a07a442f8671233e4a448914031a23e00247648e5900b23c9401881cb206e063488d821b045e08b42579077219a42c42c090f6839700247648227223606360c690f700123b2498290e9096a441a0c6c0091d9212a4883403180123b240188e59053a43dc0e58f5f00b60464046885f10ba21a4438818d2236086c117822d044e41dc86690b1206e1606040869d140e0e3e132833f03cd06360048ec90232028402d838f206e083483b8081031a47821c7c0091d9200c433381eb048e030c27c838f21d213fc883438f899a0e3a0e5c0091d9200c4294911b039642c4883816f026241dc106805f042e40dc04690cd0cce217c0f6919f068e448c34786b5260a13448749281222114a603d80091d92086c116907721620a8c1bfc69d04050a760048ec900c6441a138c1ed03d60cfc125c25907c5072e0048ec91cb2084c10f9077206e01e40e541d18062046401c40638d0201840188131001f003c40b403980b600e202cc0091d92016481b820d20ee087c85882272236088c866837b02de06e202cc0091d920744866805920ee086c109806283a300247648229045e018e858911b04ce1cda02cd11f1cb2018c8588059220d018e0e8826703d6492c3188633066a281c14e801b040209141be83e280b300247648e59027a08b488d8667039607b402c808100f20d1487b8f5f1f2612a40198039908e003e782808c8013396401c90b1001214a4866800f008a018c26984dd2236088410a903720ee01cc04981430d82074619f827080c7003c02280392162026403a807300de41dc1048215206e446c333914b0d69003e88380390012003c02584d91ee9003e01c90b11e4a04dc1bf8fb121d2115401e84ff0bb216047af80a100c6003c03a807321ee41dc24e8872801f0dfc7d88f25007242c496d80991f2601240ac903703a2092c00788670185160601c806f013201242c090368bb3002401c90b10936134c26e90f7223601ac39f818a86ff3c9400480392162231c874837f09361374883911b026e13fc79d873f04090dfe01c90b124ce01241bf90368a5300e48588529043a40da294c529007242c472c87c3042241da294d11b007208ac858446b80de050c04a4439923e1762199c67103d9002672c9111066640dc024800900ea11ac88d852920ee4cd421c869d0406056c32e443988d6446c19990370092444421c81ec8a5311ac294911a8aff012404c446b80120ccc81b866709aa1a3c35a406581b60ad2004c46b21ee444400484a5220d00261999037009215fc0048f5f00de0262004d0f71cb20ccc81b87c320ee1a24024857f00ca045c888803921620a1c00492671f611f0e024807303951cde33381ea8cbb07ac21cc671087115fe87b857f00ca023c1999037009200e48588e5909be072c333907703da197410890cc8cbb15fc874849b066640dc8888453068a448c7c9865d008224122bfc4db08d7446c199903722221f2c89187d108a64332199c039216211ac2bf84db066515fe88880650f86441c23581430072077413e90b11e4a092c422857f0e6d21160258039099e14c489890b1220e447c39c911b0ebe12f464547c3807242c44ab873786fe3ec22bfc183222243dc2d4857f094a3222357c6650a2d11ae883846b00ca00e42c081430371160687481dd21623c9413e82b5049613fc5d7446b80720dfc858406588d60192291c56b24fd11ae01c90b106fe40dc0248db286ff0884104821d223641dc1bd90cc8667088488d427184e2079a032c06512ae3ec2032c0651e4a01143e141cf8d161aba032d11100ca3d7c0e7806f016200e4858809700960124874903704fa092c431813316a1073e0328f5f00de02c401c90b1039e0ccc87b84cf09aa43a488d9107056a1cfc27f8b7f0ebe085404f9076866744447d881cf090615fc2d4837f0666446a1bfc0b109b643a488382b509fe2dea199c039216208ac1108522839f00e409990b083971a443338187a576080c0f6815b03d5030633981ec817f0b1c594406581e206e201cc737007221dc032896920ed00e6032907700e616047c988771ebe1a7499a8203050a00e479280450292025c26784d309aa43a4888911b220e0e3447488710fa243341c18fb102523b7201cc877220e019483b80730072186488884d3128616640dc40398b023e4c0d188771ebe441c08f8039014221bc27c84ff21d2012c267847a80cb16047c988771ebe1cdc6d89111030e045c0a491071e4a068c30c803900ca43dc62480bf10da22540e540bf8b023e4c0c381491e4a00e443b8f5f0142068c883811706fe030487484f9009611ea032c0a100ca201c47a88f71fa221a492d88870e5e02fc07b81cf048e0a142198300830f36c488887370b023e4c767911b030e01c442290e9008215ac19984d5220e43dc40388f5233e49fc235864f0cbe13fc81b8f2500923b5613381ea866747bc0c3cecf22363ec40c3833321ed061e2c08f931b6244440ac87370d1215fc0c34ecf9b6214a26d9c071012536c639b85811f2636c426c84d309ba43a487b91072236010440388f5233e3dcc79d84f91e4a05249268267041e))))) (q (q (q (ReplayFast.packedGroup 6 0x479649391391915476e06c918aa3a318044128624a35f10340d74cdb8f42336a16ec78307ee1b343f589871312229445582dca31f02c40b4897ea2fb03640d65175906a189a83bc60120ed457e458829084031a6c100514b8bde235a68ec7831a39243e11b82c9121d45263c48330a27f125c3cc51279162229a891c4012341447e03c81fea237180431251118f02157c7f0cfe1130d441e2128827089943de27a80aea1d31b2c866c54312cd42c633681ea8b2319a42c886f8a0ef20cc8d050638c7a4a32820c5f90fdd0e3e11b838ea07b1f743d0830b242e203a81bc5b7181540be1658f36a05b18044198624a057225c1d95027905a1892807c0b1201d409694d88a704a9408e03e81fea0433f7c859901b8cda07a280cc1f30521405e3018624a02b17fc45f5013932a261c48285c90fdd0cbe28585d30c350b7616e81df04aa0f2c197501187fe403e0b481aaa01b1c14406500b931222ac7ff50078bd616dc30d500581b2464a800c5b70ae93ffe11b82cb04ad3ff636885f90fe13fde20691a09feb17e42e64ff389da147a7f7c43b078a0cc2083c721020e14da7f3c5b10f021f527f2c1830b13157c2d885889fc719a496e4fe1923e15d207ec4f501f93f460fd9230909b21344414fc38f26445a36dc6e50db619327b5c6111ed53f063cf8fb7882e203a7d8c9710fad3eb608382b69f5721b42c44ee192ce1d0c2e98ee112c525e62f985450b6e183c3ea861b11aa25e27d4c30b073e3d227d3c70512513e9630789049f430be4900498f8abe16c43cf8575131e203a7b7c40b1edd034e0698fa09f471c144084fa1819200b207ec0fd015d3e7e335932e9f3b45bc3f64f9b86163e5e3c48f489f2710ec8ab87ee90d321a42824f8b8d4a1f5a7a4c3f31e913dbe3008f6e9f0f1a5c1004f6988123da27bad1371021248e1069048912322444914f6f905e3cba7b5c79f101d3da6301885e9ecb260446b4f5f83e641d27a4c331114a261c3f64f478d4a0b9c3a34f45a2761fa27a1d18b0c1209bc8d04b5187fa0bb45a84f4181ae462a79fc7850fa93cf60f9836e9e73035c0d54cdf8f42337a68ec7851a393cde382896690bb18d442e4f358a8e24a2798c8b711993b7e3018ede9e5f1ba48d04f2d93163c9646a861a9e0b24143c0899322720a6a771c5f511ad259e4b388109dc322842854edf906a189276ed24104a921de21688769d9f1db43ca4ec9932644e446b4e7386ae39c61ee827a9cb302c40d24db18bea1e043f64c8b8f020eca644c7d5189321444ca4b518842113a503c60323c525a63d3880e920b106c3d0880e912b0c2c94d488782d6069243bc103037921ce08182bc90df1a44100486d92562662434c8d31315219e33881e890c7261c42887d890bf035c0d8485d8c861bd2423c41f075e44d2422c05303cd1f0e33381e88edf180c8c846c18c0606c2359c6b30d8201b40358e708d831acc74780691ce51ace02e805f00c23eb232ec667009207aa2ecc077227d0f360af831a834f01e40d3402f852e22dc1e6400f8ade47ea004c02f001e0024764809f20ee08342ec9036813f01e404f45d9801e0024764821b0426446c858866710e916463218794871f4a6c4538256868319cc02b81ea84b3013c0f5402f80123b24017907704b2086c88d4259805e41dc0048ec904b2083481b4259801e199c12c88752161096601790770012084c764402f80123b24007802f216209641a0911b043e0e3a2c0c76f06350e3e81b866704d90dde3398057030d0d060048ec9005e08b485842718ce6015c2404259805e42c4007825922361d3c8934259801208b47644121848a0f8a017c00f0d2e3d7c0048ec91cb20a941018201003600440178751223608bc11390cd206e0df41bb838f07c6096401ac6c3048900be00782a50d2e080c04090f7040200247648e5904e218cc396842b0f52160488d802f0cce199481b90e9044600d48668377089249ec1808117048e4a8c8838f2509fe02841a081208b03003c15286970406004410080091d9239641178227219a40dc1bb8449071e092c1804271801e0a9434b8203002208040048ec91cb2160488d822f044e433481b837d06ee09c22c0c26d001d00be0048ec90936128c01786b28a53190c31987948667014c1a6833286b719cc02b932e853b16442f3426584be0f8a0f6c0552291074629685e6831b0d140f641598cbe195a090c65f203101661888394807305740dd40318cca135c35a402f8cca43a2007d11f00123b24018802f00b2446c0c6800f1e4a0144027804d21d240dc7c9820d043e197c83b90b10d2205bc7af805b220e0494046803910be43dc8cf927f0a4615bc888912309a2497a007c059223600bc0048ec9001e42c41098229043e04bc83b90cd206e0dec02b8fb121d2017404688611126441c0048ec9025e1ce427f8554801f016488d802f00220024764812120ee083481b805721d2074409090770cce056487b868300123b2402f800e83a300240968ec882b3002476481590262441a0acc0091d92017c0ac808c8397134435a41598d1e2184449910709fe155439786b082430024764816f23c23d7c142805b0142046404692c910b90166017801100123b2410d8677045e08b41139077219a42c481b805700a6013c8748f931e4a12ec02c90f700c204847d8838303fe) (ReplayFast.packedGroup 6 0x11c0d553fd930244dc4b4489991320eca9fdc59d036d4fe69fb8d490456354a9fbcd471bbe08bc6f453f58d1a20829f9c48f0a653b1e3c783569d333b1c74c53f18e0244dc40653318806092c133834526614fbe7048e55044a37129f6c68d0f6d4fae23e85e6a7d310747b553bd8e0a1b2c2a389290e860f044b081bd11624ef29f3c40303c605d41a753e5a78216729f1c07103394f8634990630f6d4f7e4658372a7bb011413c53db802a06729ecc1fd05714f5e211844aa7ab01cc95d41199e063a7c08c8f54831301cc0c453d3811635729e8c6111f4546de21691b6a79f060c0dd53cd88561ecc9db53cba2724c3c612408980fa02229e4c01103fd4f1e071860702d94f1610080a303fe01f42d44ec79d12083c76353c3a7820672486c43112194f06189815d069d4efe1ee8356a77b03c414b53bb87da1fb29dcc7b310414ede38e8820a76b175440751b78e4246da9d9c3eb07d231029d8c3d706264ebe2ce81bca01b1e8480653ad851a20329d5c6eb04f9090e237928d04864dda9d4c48f09c11fd63fa916925191c0e8b48180847308e43818296a74f4c1415a53a58e3a1d9a9d1c6e710054e862478538a73f1c8408a918ca73b076c9ba42c18e560b029cdc7e5047e0f8a995d32b052548d6366823704a91676088923486df463427681110b390a361e5828d06dd0436087810ca733166c2e0526b82ea49aa9cbc1e324094e5689593510a714e4e3c78350a7230a043ac8278a71f01f4101515fa2be23729c6c78f06a5466e8cd86d4a71705cc0ba802ca7131e3c1aa538787462fc29c2c6710f1d2436486938380f206f29c0c2d305d232ea9bfc3dd07a60d42958c46125614df60dd916d03394dee18a8776a6f30d441a9805303d529ae5338a6b0c99323e3668c8e858310bc9a4823b022a4cdc1b182c0a6ef13cc3625375862600b29a3c7b1268d13c60b9802c89df13bc2788244a6d706bc9b581b0a6e70b4c16f8c6ea6e3013c91d536f80f2021a9b6c07925754dae02680e8a6d306c40d7804d244d4d9e8e98356a6cb0c541f153638c6a18c43dd5361862a0d5a99ed33d06ad4d7e1f19179047e1932966c46125994d36201934ca6bb024c271424b88060cd4125535b80a212029acc02303394d5e0378374a6ab01cc0ff535387960a4a9a8c0ab04894d3e17482df19294d3613d934b866a0f8a9a4c43110414d1e3d6864ca6771b4499d5345870e06ea9a1c0f103794d0621483e29dab013c76a513b8d96151c89d90418d96410299fc34103d60124274533d87ba0a0299dc0bb04ad4c9638987190c99462620281ae8e2b1c5438d864ca05f107481741cd893a0732150c4b9054140062f590009e0b183c78246ff894e4622009c0130dfd49b6337926c9f4710747d1514f89da453a981c423264945963069164a5930b4c96452a1838e4a8243cc11d10f10b761d582dc9e87102c7a140638952018a291c0410a4549be0b1926e981b16ec6064969883625a2962c5ff02d90566021815883d319c40f451078802441a8acc4b92589003e020800e9ffb0fdc7fe485f8812217a2c0c3ed22b10cf619e8580a46719bc9815077880241da4a1c60924651bb6040894283df015c0f746dd8fbe103423786ed0dba179c2b0864ca67306c495580e892d318444b4526d88f2181c9365337885a04540df459d8a66179c34c859d0931453e8a78520a66720ac40053318bbe06ca996cd6f0bcd40760cc901ca65744dc408880d0baa0d9c94d5329820a0532993c2d511754c9617b844ea63f13b430286f30a494c6641891aaa62b04140de51658b5e45924b3c4170e0a0b544b3531388621ea2988c71d01dd39c62018e7106a14c3e1f68db0840f01e4103530b80aa3e7a984c60703610f16379880286eb10c40df437386ea0f141b9458182be1602981c05509014bf603891d2a5a719a496952eba33e4baa97dc0db0de917162d586250b8947f601091fca5ef1bd407086f6a5eb2cb40b58b26a5e719ac028851b09014bae32a8656a5cb013c97252d58cc24b52858c057216149e63ac9278a5d319ac23c49478eae1a444a352e58cda09d40f552e3828e14da970c7570cc21be2858c26921614b7e0788534a5bb458432b52d9841e0012968c5fd07f21fba1bfc08106fd4b3e1028f3aa59b117c29952c789ba1ad2789c6610e923c4a5b8d2c725922d3c1658b70a5930b1c16a8b56a58f2d2c5b082e116b54b0e34886b0a57b1afc85152b98c761bf243cc50310f14ace4a991cb0cad0e562cb8394a563117c29d43778d3a02041bb41e9868e07a236cc6d90dc61932956c1d903ae0ada955d18b009a46ba953c47509d14a860e28b26a53f06440cb802ca533183c3ee819f0be221f294ac5c70b514a4622e84610a3d4a3e37086d70c994a363c5878d0c994a1e214819903754a1631e86310f294a062148195036d49de276851f24db19bc0f6932f24d7037c0d94089811214ea932c423086220fa930ca2b038626ca293c4ed0a4d496e86e8ebd094643c292cc101092e14e2922c29d0a6948ce206867c9fef18247fb523191be10ea8d7c609235d485e139834e857f0fa4163921685770afc1ec82ba8b9b17b479685cca42f08dc12b52098dce147a900c76d08f947fe41491ef8e3e47ba8fdc79b072547de4078c491e7f0ea479f51f38f3e16228f7c42f0ecd)) (q (ReplayFast.packedGroup 6 0x1b2c2fc854717960ac43828caea77b30d41e591f5269e44b460d8429236a2f2ca6594b727794d3e8da83cb269e045c1828bb528be2f2a8abc3ed07363b8c665d15711750f2e1e58c36995f3b8479a874302360f048a043cb986a539c46c8b5107fa108c22782c3195e0ac41b6c42307322fc45e5870503e60db41e58293116e265ca16436d837606f40c180f106da3cc414a4caf88464a1c1d7947d225a32bc64c8ccb083a4ef2657c3f329a652cc65754d3883a4ef460d547d97be2f2c20e8b9d29a645fca3e54e791b20ff4a135143a2860a52a41c80d0f8e1d0246ccc35022e53a4211811711b22f7c1fd94e7089d23665da9483022e0c74a7388d8911352bc46b41c9833e22240e481a4a9d334f4a73d1b5060552ce352913a9e873d0c69e5021884606ea634c20f1d7922364468b9c91b3077c81094b30d9a31a2124c3ef04920ca418f88d890cf219c80d85929a631b3469854e5851e4142198c3e7066153263668580a98b09bc1824c9f99320e6c64f53b587da3cd29d6d1370fba4ed49d6518787da1fba765c051244d17561f99137298a175448245118d32144269ec3ff1d9534c63c187ea9a5f3d0c1824843a35e4aac0be43259152210c1928254992f461c35f94c8991f323c6988c970d9e34f2647cd2f0d96323a697cd2f1929538e8bc860711d613b4a70d16d275d0f1620583c4a9bf102c1f154dd82ca179aa6dc66f0f29536638e9348a9af19b437a54d58f4a16c43ea48958832225269cc7851a7133463c08cd0a9a745c461b47758eea158c18d54bba9a652ec66254d387520e7c66e54d186320e4a3bbc5650eed4ab621681152559533e011801501cd204e3088812a98b0c2ca6254cd87e64102a65d38105ae342aa64c6310e59531e1fe844ea98b1f743d093ac99d7104c20b8ceaa987264c7b554c18ed61eda9dcc42b277152fe347864ca8b3181437384ed28b152f64119310a9770e8c66054b9a26e3e8a190c0f12039072619383210392094a444c3ef111152de20a841d1a1d22360b58c248563512c64f841b197900d6158803491132224446929b11560f2c18f8252a42b106c3d3921512d1236646c898d0fd552d618b83e2a9673c2c9258fde8533089c842429585320f1c14a54b1a2e252be8bf8f6aa29305ac8a454ad8ea203ba7cbc5fd02d63e5a060c057018152ae3318790a953005400e8092a94f013c026834ea94b101ca20844ca947209c8d954a188420bcc98c53dba9324f6c074549f8f423222a4ec3e904ad522e402948aa9370d4c0298350a933006c00880e8a1a31ee48685497804e006407251bd808a46f2a33c78f28cd525661285b9181d34be3688d2e8e570454276872b0a6d505e08a9416a69f4d3c64182e31a15524e321863b0f755246366944ca7db4fb44914fd1832a3f424bdc8d112f5523e0ec81d70571523692087eaa9170d3ca3481ea90271e9c40947258e4a1ca432654898c761bdaa43c195013550de08a9337286e01f415b53658fc64d92a42c04d009e0d52a41c2db05ce3252a1bd43705794aee34b92baa903177427a936aa8ff1814373816ca88351044a14035815600d2a3ecf6b18591c0e3048ff70e061afc077547b8ef625129abd357012949ae303840524d50dbe9a487e106dd51e6276871d0a6d1ae63b586b90f1d51de4368584a8eb158c2f353afa2d24eba278c4050c0e23ac00984f0a8e718cc3c7547186a651a442544f189e24622573d1690c0e2b9aa37d17f27d10966a348259069d51b62f3859f1b6d51ae4c08db0a8d30d3c3388352a8cf10140ba835528cb013c0d5545f8e0a517c91790b4a8c701fc0ce54618bae15c2a23c4ed0a6e1c4ca23545f8d9a1c148599187216951361fb82570fe349043f8534186224d029b9d373289a329aa2ec169235d51162769444a8b70d44336937889df13bc1f1532b8c0a4caaa26c2d30592320a995c6e708dd2136a2687ee83ef1074458932a83eb07dc0fa884ca75b106489b889f275a4a6aa21c425288551660b6851f28af014491d5455906211328a2c705083a45147d1545389fa0562a28c41d289f1c1414b47478d461d1aa26c5c910214cee1fb8ffd24824cea89ac4232269512e20c841d19d551261129048815b179405684f3024131a664b80b718d139d67468e75044a3a52a23c5370e32193436c94458cde147aa21c82b27494fd634593f4a8830d248d7543f90a62382770c54705ae10743828ee0a8431c8ca10543d880646bc1a49438a8770b941738d0aa85718248d7834908dd248ea158fd512463a82a15d42b0436089c7d954398c12462c137846ea86f1ca495d82b686770f7419d827aa86b0d340d947038fbe4c4c07786930e0550ce1d68c00a8630b941678ca684eb09d40d9542f8fbe4d32a16c41920193a967529051041a3f7aa01c403066a500aa15ce77041e3a2a9eec40303c64f72a14c019005605e2a13c423089950961d28bf0a8471a5c39654218e4e4a32a0fc4030f1a1bbc2c9541da7361cb2a0dc01b03fd506606680aea82f1c8415d5415845208b41099058a82716740dc5411892214e29bbc6db26ee1932a07c363269150362ef9188a6db1fdc9b681b6a817128475a45a98a6216a2a04c28910194d5e0389356a80f151c2855405859e07cc745540384c20f8a119c23303755006201817501ba06aa9ffc0930d76) (q (ReplayFast.packedGroup 6 0x4df2139d4c70c2649cc41883fb0a36123c248852d08be09cc3aa935b09d24a9c335805500ae182c425835684e7531c423848f002a518c309883107f6146c296875f0d5a52e413954c78a364efa9f5c7770c994d6e00b8015062a3ef436c860aa1831b843738480a0e30054953805500ae182c7de834e84e7005413990ab0c163ef4a38805321813ef61ef831527d5146e30992730a353a4e202939d06a60d440ea938a8a374d6c2028e930ebe13a43ff866b0902146c0d84e93a6b61014247852d119e184c3aa9213298e20c4a6993d7108e4cd403d843f29a206ec8e991890bbe4d3473fc25f18932d949d34b83827e04e475d4b7b9f4a31243ec4b6596ca3a4c1048e7e96cb087c1098fbc96bb2e0c5b28b7b16ba1e9c0f99070a9a714b498294cb080a117c91381ab02e653449da859ca9a310fc05554cb8c0e147a055c40500f6117c0d581b1066e177c1f1917901564e2aa63c40510764804304817323114d6e309927324d605d420294c70ebe13a49ad81aaa42f485c1aa54c782ea0054202848f00f614b446786130eaa480441888470356067413994b9887e06ea900c83b296e1824900846ea96f20ec91286090bcd4ae6a5380ec81ab03540164c538c624ae25a2cb4516d6070c6294b45838e07145a25485a69210c400681baa6bf100c9af547d972a16d45cc5469820a4632860c84b06a1415e1ab876d1d8d3aa68608ea90436415a567c5bb0b6e2b3aa33c099008a0542467cf19119d517e87790f9095e3aea739c4031ce5513e8bb8532a6b719ac9ad543b86260d5aa0ec42b0f5a5342621c3eb07d20fb4621534b80ea012404b52138b66484a19fc33f2695233e467882b277d39d6a0e944f2876083c1138e74a89f507411782191ce950ee73c821b1f695076a0e943b0416088c73a543ba0b20834755541d9fd23efc10b8e80a03f407ca0e820f044e3a4aa0ece7f04363ef280fd01f1d86083483653bf8c264a848fa8b30a67b100c028805526793a2e9df9043209208bc74553bfa77e3a8410c8e9aa77f086c10b90849a0716cc2db8d02a74f411c74f820d1fa542ae9d3875ea12f482c13e827b009a4efa780cf010a0642425a7d0972156427478180631d3d2d2e5a58b4e9a0317bc2f68d00a80b10149bad17926ea0f8a5bbd269091e2d6e2db85bb16ed2d3e5a78c6d05b62d6a837c28b050e41ba139d4a7290a09cc33486630ebd2d2e7f18b4aa7cf0a3c85553cd8c7a18c43c753b583aa076c9da53bd83e64152984c0d926114ed6325863927254e361dc8350a6cf427474f84b521254d66202864326a24d929a9c5ef0bda17ac6964ec783d63b1a9a7c5b717f94cc62f0853a8117022ca02528586a61dac7b252138b6e308a5a5c0bf05b22d2a7f1c2d305be2e927b2d469271924ae30685848037006c9ac48cf8e3a4d243cd8f19104620ac7b288cf038e2cbc59f8b37261e1e042db83a3112d233e41588231eca253408584050fc210c4a7181bb236a1c749a4879b22f23c647f1940117ce0e940c19213077e233c1de8370919f233c495818313e62ff494f916517fd484e60289f317fa36c494f8781130e2ffc42894d49fc7208c4158fe2969f0b3c1628b4e9fc72eac5e08c051662243c5fd4f95880a06749ed817303553d9621881bb030625340858233236a1c749a4879b080a1f848bc8f19279a0c443d68387031e0f8c7b28f95048a4f9c4f9859c9f2b1914319946701353d960e38b3f16722cdc987919722c91d1e29f874691cb105c4728f6a96232c447ff4f4388524c5278cc105129934e605e944c99ab250c7f18ff699a30d0480d8b15a4960ad2588d4b9114d2b9e7d1917f20812aee21193148e0719c43c8431b863634e466a431b8f063342158c16307c50976158831b1a7a0974a1d843103764c4c3819433070e4232381c31b056234f412e83c50fc203bc3808abb086208cc61a9425211a0ed4202917909e2306c2a390a6878b10c43f0840d22f21c0a18dc25d022e0f1418d4abb95ce2c5458893b515750e2e1c383b482c70e2c0b143c584ba4c4c077869308620ac43f0811707fe45e4a13894d046606ec78c83c5266250040858a0d070e4a7c9d891c926cd3c6698983ff284e10c40dd8ebf870e0eda158c2b123e939a628e8e6902663a72096cf19025a3afa79eca4103822ada158c25d05620ff4212844d16a2113c1618399262603bc4a681bb0f361c040788183070e2fc45e581f31e630a54657cf3106e5236621294c6911b52a49f1431ba3660c1a158d1f50562097408b8401084a0f14227416382c61dcc18d43c5a3660c0a158c8d923e9097661c888d04ba0ac408b91f5186a250c7fb918b05d219a436380b1236a2f2c65783c51836151c77085c912cd32be61a870501621b1c20b8bb5060a0fa47ff8237216a229c35f872d11621be434a944f01e21e62409c41b0f4e204c9098f3c910f0fc4443488d84ba3002443c5f7110d0db60f983a526a63cf212ec2b11eca3d0c7b28b51056230d46578bcb083a0b5c1b682b10802108c2278c351eca2d445e58705195e1f7c1d78bdf111a09741f18379037522361d7842316a210042c981bb02f622349428379283a3e527b2d1b505621004211844f022e0c0a657c401284d17562ea8f64879723944b442b1986e30d49de82b105ae2272158c3cb23ea4d3c8968c1b236a) (ReplayFast.packedGroup 6 0x14cc8c485e522f24e2a49cc9390d1e4a7c31c86b49097212c7454b4580f22d143ad8613119e20ec966811102164efc201943d287246bc9c5834d03ae39d25a2c0790c26233c41d86e9244a042c08893bf080618248d7846f22d24e2c1a68b4383b209ea334c5ed0bd633ea189d0831d3e088c7e942038cda1bf2056c35b29964dc415a40ab81d614745a280ab0a7a3c0485040ab968e07145b640798cd21d6412180ad00f2101c302945924ee4caa03cc0ad09da19a43ad87590156090c467861310760fec179807904062d6c73a8c4906b6532a101c203062501e692b80788627184c2e38313168648ea189c2b506b6407a101d26b0026181c93b929102223a4a056c669015a20c473440ad8cd21d6c0558243119e184c41d83fb05e611040568c0d16b6312496693b529024d64299807900f639d408581bb2716519494f40ad862648749b486130b8e04442998203015a3aa41888b651d7608bc87c4b6581d6184c2e38b65074a2cba5b2c13b026a39aa189d3b50c26171c296837f16ca184c30585c703760c4c4028053203d0c4ea38831307be473a5b2c37f00f6117c085938b0356489c5a1c04f203d080e101863d00f301e4101911f0c620c443c793788cd302ac4678613168619a4a2c9135107519a65a180ab0c26090c467866910624efa334c83b07f619a25a1c0ab0c26090c467840516ca49ac276860716861d7c37393d710752d962028669169f18248c580a5267119a641d844b07ae2d3c3af945b0cd24a0c37e4b4f96921ad49bc863d0f1d2d26331866706a125e684e909326ce3a7c78184ff02622dd2055c0ab089239a218ac213045a41b2055cb4912f210fc30982430b8e02ac18a85330bc2179427685a501d64dbc28e8b5b022a4e545a7833f16c90c560558b4912f20ebc4188243119e125418a8b771893070ca3e4315a66a184c2e38c490ebe1b1c1508b8306290a8674f90a90436411a055c97907f602ac29984ed290102ae5a492cd12f20ebc21f824300f602ac24a9335014a3184567861916ee4e2c8c486071212489c0278005054204e41048e9085433ddc74e82a12121318699a86130b8e31843af92e5203d318699a8c498d6a199c6244b7b9bce35441168e409213242423d4b49848625e41d7843f10620fec5a48115022206ec299926f01592d2603d84990c7a18c40dd926f23a6067400a8ec696871d54898851e95f3101ca1549798c26233c41d93bf080e462c95591af244e1aae1a4932a87bb30a42d78c30867717c42f685eb18c109ce02b933c8487090c13983dd06760be435584e30ebe0acc8b146ab86760f7413982430c261ab4085842303764b3429985e509da11dc24081910b82138223bc4030222108c901937486770f74201827304864874467861310761ba4237878d067625e4271433b8c26233c41d84030dd24874237878b0f1a48943ad86ab067611dc4bc8af9014a3fcc0734af9880609fc1ec916926bd11de201921d08de0cec3c5878d23120d3413d83d908ed0cee201833a88ef4b349af43dd84e6090c23b84e307ba19ac4bcd27d09010f7630988cf0486487413983dd247611dc271897910760fec1a0845d0ebe05b42248481276a19bc9d8835092f3101c860846f02da1e34240447784e60f7491d8243243a1d54356816d090213849df83fb0c2617049f992cd09ea04540888423273a02b21eec40504e6090c90e81b124fa489a153c5b30b6e2be2139c243119e184c153840303c609cc27184e700a201549c883dd069e170423b8449250e0ee223bc6130ebe1b1c374883b108e147418acb41166e2cbc7828b3e84e70a9c0f184030c26233c1218273243a1a7c3ad87550d5609f413d804d00a203841ee823f1ce613841a790710ef216b41cc883b108e0c541aac35516822cbc59f87a120550d565a48b7b16850c560e18ba317322e445cb87a112f10a9e3098243062a138c273847508ee015402b82a707f620c41aa86fd0ebe112490b435589e64fcc2e042a7919e184c41d82a706aa1fcc734875e854f184c467883b080e489490e92010eb20bfc23782a72639480630988cf1076101c3af87f306ae0c441dc43158c26233c12187550d561ab408a801700324874299912b0c9a0c54838883b07f6108c0565071802e00642039057a51a11ba139d21d02ea4622121c24304e61d6c309905708920be41fd883108824ed48388fbd0682117c9f281baa0e320c41fd848f0a5a184c939907086270c4ca385071a0e213a282bc243277d3ef693984e89cd3045417f4243880a09cc3ac848f092214b422f88cf0c2639a44188609240211bc014928d04861b1411f82fe9cd31014139875b119e184c41d844905f24ed403d845f0c2649cc27489091cd213c49134e69880a06ac0b9859c921310140ba805103551476734851d026a04fc733484ba82a212c10a822b1d19212ea0a8e9504223aaa3ffc11516951dde302851e8a37005c0f1942f047e4a3473942738a36123c248852d08be233c30994c707f620c493982730eee1d54274866b0ffe120418982b303d6415c0bc8161005207443f186d88eef211c99a883107f601ec22f875f0d5a4c149eb88470f72484c1fd8613087e1ddc28f82b50bbe029491d8e7f26e91dde902860b10961cdc189905702f205841a480290eee2424326431386263ef2425c27f07c2)))) (q (q (ReplayFast.packedGroup 6 0x1834803893b127a247489c85710fda1fa41e184fb10fd33ee170843a99431b9c411856698c3100441893a298930e6c21d4c0d875223925c1cee30f123f822c6c79f0b1909d6a0185df04e92dee0a491bc96ef0ffca134b7587fa4c0a36ec6090db9263e308898e96db106c81e418b893a062a07ac07701e9026e03b809a968f105c8fb4355868a503419f43378c6e1ad208ec0791e860cdc1dc8079023a0bec1a6411d823a1d4c1aa44638b32099208ec07906aa1d643ad82f508c6041429c814d06fe2d1c08e8e7496cb233c41d4b47a8d24c5429b83d7079e13d495c4a3d882e10542098ca088c70cdc467846292f33ac42598ec28feb0d440f6834e8a5714ac7a68f5b05123d52295d06f27ce411a28dc3f70fd911ee1158229043a3a021aac079069b04140a94337957601e2189ca3d0f02293215dc5e50a6d0a9e1888f6484cb01fc24c412f8d3a193208ec609235e0d345a3411982320474737812f1d9902b627694ca8157089c106906880f30a9c0558613119e01e4056875308061d2c5a187130e324bc4912883b04ca49cc14f40ad815a0a9c3a980ab08061d2c5a187130e3201e4467861325e2489441d835504ca1fd42ed8609053e25e422f81e5264a2db49bd40ad854e1d3c3a98613119e01e4055874b0e321c4c27484e70a5602b420193d708062d0c912883b04ca1fd43028b64815b100c5a192f1107602b428d427384e611ea11fc64d047e4dda13ac403068a09d2153c07925e201e429c8079054e0aec0558613119e20ec3749225066e2dd41788537062617745a393bf1cea100c133943496eb01e40558613244a233c41d8337054e0aec8da831310950cde37484030eb61a3c29b8b430bba13cc13242bb80f20cda153c079231a02ac4678613282214dc29c85dd0bca13cc978840310761ba45a3826520e21e345a184810eb63ef208ec11d024639aa055c0790c2602ac5ba85c7057602ac3ac9135057602ac3ac8755054d0aee03c92f101561d2c30988cf0a6e13d427985e50a721d6441d840716ee0aec264933696ef09149a083b896eb1d2c29b84f3231a4ac43aa941116ea13a43a592730a712dd633586fd0fe6101c8608271002e01549b0928e96db00340dc40ab80f202ac9788b5da36a0bfa5a3c40708dd2d163688f16959f183c7db46b989ea14d223bc3d7079e0d42189c0a3203a1bb2153c079236a2d2c1539213109640749e242a7a152420c1178e9e84cb101c13240ab815644d415387130e421d3c0558079119e0c4c14f837f10950c4e309883b080e48948b4846f0f1a1e2c851884a854f02ac03c85370a721d7c2ee85e509e644d434780ab119e184c41d840720e211bc39b878d0fea1ad40ec848f09a246dc1538b4b06250d5620387130e3213b4302932b0eee5114838932e866f06f4159c429077102ae03c92f1015509963fa846e81574efc03c88cf0c2610140de942b084620ea045c023002a03a203cc0ab080601e43a987130e321c843a7874b119e2b3c41893d704ca14c4297843f075e069c1d784031686184c08881bb0d720cdc2e383550566022a1aac02b06aa067219bc10b09ce138c19b85c108ba11d43f1819108ed1ae60dd81110c262d143058b5d07c24df41a3928b09ce022a132c40327ae4f1c298843f075e0994a0081a7168e184c1a4920d0d72462427185db0b8e1694606901e96cb09c47384acf80f21d4c567874f013e212a5a1c1d516852d765a289790c160f641f081d903c653825adc9a1038e27ca5a3d4010806099413d827d1ce60f840ec817303524eba567c0ab00f21d2c4678ace968b100c13d939704fd2b3e2018613107650ac9df49798806425a28dc40308ba146c995834716864a3228dc45d080609c413d920b07b2015428d40ad815a20ea3ffc60908dd118e309883a815702ac03c8753226a02ac03c87530e9e233c309883b080e489401a9341034e212a19bc4e308ba11cc32640ada96e18242319056815704440858079006a1d4c298852f0e421d3c3a588cf0c2602ac1fd8831087e0ebc0dd9365034e460c19b87ff12f2171c056808b81162d6c80f497989c6117423a847324564e7476347ff8c0e532c9488341062a248c3ff82cf13c51ffe4d382c513550cde309833701d614743ff8271067e138c2e38b5b16f51ffe4918b2b058a2ca219bd36b1f2a176c2ef85a507c6171c19b84e31d9606aa055c079006a1d4c29887210e9e1d2c467861310764894203942b28b24d040d3897904e2138c3ff80aa92f32d2c491493992460cfc6f48d470436371a121c24327ed1ff62f2853285670794159408b83862e445c6808b17290cd625d90da8567100c08581d503c60cd41a3929f0b3a4e6c3dc93ea854326fc29e89ba84874fe4114822d1bfd01e603c8243168a0a8417c82b30dd613b40858111084606ec966853312720384855435588c6192431f87b70b4909962018335068a46240d585df04c90c569c581ae854301e45a282f9108e20c42018243022a042c0888423259a112c0dd911f05422b3c6068b5b253e500462442a18c26171c1aa87550542407c18a8d5128050d5630985c7073206ec96688cf0ebe1a7c3fe8b4712f2039c0f1804d1ce64e9c3bc8b8306a925e628e827d12f207540f281e3253e479c5ae8ebb0426419a5aecb5d0a7a2cca5a3c1bb259a100ca008939243a) (q (ReplayFast.packedGroup 6 0x1f7c3a486f4801f37dc00784fd09fe031472692e51ae1031606293611bee003c27f8d82818b4d846fb800f09fa13fc06291cf090615fc2f282690ea64b747268d731baa099c76a906d0432492c3388d8b1c020d1484e9302818b473c24185e51c2239346b9811f1b05003e9b08df7239e120c2bf800f1c22031472680f7263a37a4078873d1a26138c03788f3028639540e68d7081ef3844726865b0afe485c6e9933d20da36046b840c5801e473c241857f01ee04dc68984e30092031499e4137a6c2003c07b9217239e384424185e50e76375410d8d55120214d207bd1cf001e38449b08df7090615fc98e809f06aa3cec47488ed1f1a224c09a88070aaa1cec6ea400fa6c2473c00780f725ca09a46b8848906aa357a07bc00f0e5e4d846fb857f026e1d4c7098e4d1bd235c40018d89013e374c1098d7f1aa5000e32d8067025615540c589151226000c4a7919f1f1a21c47a680f70c5a0b1436a4e13a6c204dc3a9800f1b07120c2f2853506ab027c1aa8d831b8e08b46bf8d449b07086c10a8d471aff01bc9ad43559ace08546b24137801e4d848e784830bca1d9496e813709120d548368d650436240469f435587c20f6c6bf8d5f043608641338d411b06492c0a4835501d5122624185e525bd04de24185e51ae2047e027826720ce14d2007c72f26c237dc241857f0bca003c09b84890eca4b7408f8e4d1ba6196c6c0d2ef1f79047e2f2848326c24b746fb811f1b1e240490544898e5e047c2bf87e30ea637b46f48d810cb63ef404f88e91b8e3e3410d82191d3a351c6ef857b08a6122477f4137801e37dc397811f26c2473c2bf82c3026e1d9496781cd81620f841ea82c304fe1f8c3f08e4d1b12196c7de824f013e23a46498dd31f1a3a742bd879f0912394a007d3610e96473c134866d26c24ac46ee800f0436384a007cddd1bea08546a9857f042a08446ff8453031a39449028d99001e394a08fc067023e0732737cd891cde3602958c4831c2f179496e4e118fca1f7ca6b4df7a39e120c3f287df1bee38543338e112562385a708cdf71c2a384424187e50bca1f849af872f0e661cf470c8de126cf1a2c39682ab0a694d7e9af936189061ff29afd33d0d8e37dc70a86671c22473c3f283e10fc60f540ea868b0c9a00640f5935f1ad209fc280875115d54d7e6fb8e150cce1f8c3f2868b013e372c8fe8ed51bc2084c6a5935b828623ca99ec483263b179429a4df79bee1bb270ec501023e1552134c7e50fbe19b413486fc9bef4c746f0822b045a08546fb8d4b1b9601bc0438e1ca63b120c4808d4b0436372c04f87fca607019c4aa52dd813e14d270ece1b1c394ae634587fca147428c3fe524d84ce0524926525787aa177c1a2925702f605240d85135a26a024a959c17b02fa035ca544fbd807a3ef2958c6f50e921ff2953c7cb0fa23812941c57d1bb51f363e68dfc801f003c70a5277845a371a939c7e30fc21a6c1c287b6a13b23d48cf909c801f003c4748f8d24e61a6c4038dd2a4e71f8c3f087b50f6e15ec1c28e9d1ba5495e0248345295205f2913c3db0375485e3f287e1054a508a905cd5d0436377284ece631c4242746cf418d80a6063281ec7bf207a391a902ce550f7e398a900d47b11d147de4e886cb137d165e6ee82131be915fe24d857f23ee020c2cb92010952128c70852019a9e12746a545978afe126c8fb80830b2e353470684b51c4547de24d835b239f17942ef852125ca147a8b1d1f5277e2cea2bfc3db0afe44d60378071037d14ee2f2853a8aff126c2bf45978936165c89a916282cf499c96d81669f6f41bc7db8e14a37b41bc0ea8673025e3d6e6e98e13842637a2317c5e50bbe42c474f85248b2f165c837862f1eb638522cbc62f0936130c1ad87e30fc2384c70d85971c39386e3e387bf1bee1c0c70d51838d7a1cc436a51638c5e3d6c6a5515d8f7e356287dcd45042a351a317d0fb096612ec24d91351a9d0e263e68dfa83f3074c3b4836b0c5e0e240fc50fba0de43ec6a9849b226b01d42bf506f83aa199c83750fb896a38d2376c3db03790e5699a83950dd9437e01b879c825f1f943f1845f025d43063f187df270942a68548dd10e06376485587bf1bb542ae3f187e10b2d42a622f87e50bca177c0ea87c51bb6144433887cb1bb14276250800ea12f1c0c6ac45978d32165c3da50939c361f2c70950719c5a1efc71747038fc61f7c1a38702a0df1f943f1845f297d41b6027826720cf051491350578fca17942ef8e1d1c1a117c28850478f9a38ea81ec7e320071f7c3c74fe18f8e00227dec5030cad3d6e24d835a9c0f3d6c70387cd1cc13d6e3e38f5a9f6f19cc28b4f779c7a1f1c6fd4f559eee3d546fe4f958fca1f8c0ea845d0ce6193232cc6590ad213f42344f778fa21f147034f5b8f7e38127aac7c71c9139be10a8d7e971313f432d92dd0ab52e062008e6e96ff2e045c486d116fd2e0636786cd17013d3624e84fd0cb6205c00086569e0717fc3124f0187fa0be42274ecd87820a5a765c6eb0ec1078632f81e09d8f036415a4ea98416414274fc26706813a76344915c8e6b140c01e92b30e693a4e801903f0ad240a2745d0fb220a15a486f4e73983a2edc05e8b9e88e3472c23841e183c211c2738c4010b2539be419867c9cd71004419844e9cd3225c9dd44fb8b6e1e042fc87db0abe) (ReplayFast.packedGroup 6 0x2bac3a78e3081ef000c83791cf1c221d547184041800600f483780411bc6003c8e7872f0e7a38447144041807a000c8378d4d0cba091c7068667001e473c2bf87e50bca1f840ea82691daa38a46b5865b09fa3ef4476895100821cbc39993671c5501063f287e30e1638ac345875115d6193201ec00f000615fc01e8e0d1a9a389c07b8e2909fa1cec0208d6b1e7623b444981350aa9047e2f28c50808301048e7924c8083000c7138de3023e01020f4c06f0d0d047e70b87fc81ef000c8e7826901ee378a020c2151b9900f68e781d5007a010408f8d550cda09a409790fa831708546a2411f823e117c8e787e303aa43040c587cb0f8a395c7308e1101421a6436d418b88be1f942f285df03aa390c723866d0f7e1444724411f80920f6c26992670375010601e845f001e473c3f283e10fc60f6c0ea8e4d1c2a4b9433682691ae204bc3268de909fe374c34a8e4f05720a245e2403d8082047c01e818b1c9d00f61ed803d02ce386201ec075009200f41bf8d7d03d208ae4af820385460aea0f4c1d5007a04bc33881e91cba027c37641e9807a003c27e873b0d8e473c0f4875f040639120f4c0490afe17942ef85e3013e08ac2b785691b2e379c6c38879265a07a41a292b3249508ae1bf87211a5507a66f3822b1bf900f600784fd0092117c8e7857f0fca1f8c0ea803d03d21a54326867104ce37641aa87cb1ba10d566ec807509a64b6c8ce8d9084cf01d410a8df10f962e146f341e99bae08546f7403d801e13f439d80490afe062c6be8e45007a391400791cf0bbe188430c8b7d025204d46c6906d1ae900f608b81491aea00f430c8b8883170f6c0b3c5310379047e020845f0fca1f8c0ea8d531aae1a5432686711ab2030e3df87cb1ab642ac6a84041801e15fc35e87330082354c6a586510cee13f40618d47023e34fc79d88e911da254444986d302ce35040c58d4505460dfa0c5cd4b08aa074c10c89451a921dec84b41678e66387208fc701239e41b415d40c3801e01046a584fd1aa61ccc38086c7239e0f841ed82c3023e1d7c65881e90572090c03d80870e0645746ad4041801e1ccc38086c7239e15fc024807502ce194406182c30ebe062c27e87351a26134c0f48687008235bc33887cb1aed07a6161870107c20f6c15e837f19620a2c737418b858601d4399870107c20f6c0c58687057a0dfc10a8dca83170b0c36383e107aa09fc6b48501049e3242061c167001e1c048e7857f018619c40c5826709a607a484942678bca4b8c9a541e98afe003c8e780c30ce2062c0b387010d8e177c3ef87e109a607a43ae8267254e1124310883a84cf003c27e84550cee194435e91cf0afe1f7c723826708d22b7c9008d2c84cf15bc6cb92570f9907a6061867109a6003c27e857f239e062c31881670e661c043ef8d331a5607a43c08e4683d3473c69585690ad6366c92b8e050432376414182ba83171ccc38086c71bc21d7c6f884fd1a26134c1018de68187059c024800f0e661c04363845f239e15fc3f287e303aa19340f5804104ce37843af84fd0922344a020c00303aa030c02481eb048e117c0ea85df0fca1794288865100ea003c27e918312a6472c79d879d1af201043e2903d1ac2134c96d41678092003c39986bd0d8e15fc70a865b09fa07a46f4816703d63b54123818b1ae1059e363800f0e66385427e81e91bd201d4024845f07c20f7c2f181d50ce20d542698167269600b40a480fc86ab39440078e1509fa196c22a86bd239e15fc72085690cb22b7c4748355128a1a0c33f87cf1ba6394c05a8dfe86ab15a43ef877b1a5907a670a8701239e15fc161875f1a26134c72081e90ce23944101c5691a5507a62bf91cf1a260b0c38083db03aa04bc99f8dd3230a0a2465841cd8cea1a2c34686911c5638bc6e686bd0ed2074c4a241378d3e090a08fc28505120dfc6a240f7845608546fc8dcd016a114c83840c5845a378a061ce1b20ad003e0018e2320de38d400780031c4641bc71a845f0fca17942ef81d50ce214443818f7681431f943ef8202801f38ec3df87cb1c7a42ac71940038906473c6fb8003001e38d40628e3b014235b407b811f1bca08b410a80c31a9d047e24185e5023d03de6fd822f0456353c9268de48143473c6fb8003001e38d424180c51c7603dc0508e370cf6115c2bf8137108a0d141c441378caa3ef48e585031c761f7c6ca856f191a2b7c69686c90ef6220a07bc26901ed02861238df70006003c71a86550afe38dc0508e390d7a1cc409b8d6d0a06062e8cd8fbc826f000c0078e350906473c6fb80c5026e38ea050c0030906473c6fb800f1c6a031471d80a11ada04de13380f79bca08b411582151a9e37ec061cdcf016a31aa050c0031c6e091c6fb800f1c6a1954241857f07c217941ea80b1007a140c7de827f11da4b748d68dcf0436353c4808d850142046c06140c58caa15fc2f2867101ee37941348ed51c6e35b42818fbd11da254409b8247230638e496e8dcf0436086406241378ce207ac0f480491bf608bc6a740f7845a08ac062cd4f08a637ea007c4830ffa000c333826d0e9e38fa001cdf7239e15fc3f287e303aa4d8400786670d1647f432680190e6e031413683e107aa1cbc3a8874f04fe03dc27e8df50006363c04f85970e1a357207bc7511bda4cf404f8dd504261c346aa40c58fca))) (q (ReplayFast.packedGroup 6 0x4ce232ec8310dd2448a32dc019012506ce20681b286a70fec1a94657805600841c392ec8cab181c8be4653a0821b2c4c488c90a1119463c0862c8c7720fc12e462f9fb63f141098e848c5b0fb47ce461f87e645bc77145978fbe18248b4457fa1c6140c78e435386220ebc1a94555883e0e42288ca0d038607144d08b7513e512ee2a789be8913070c4d0447f927a186a234d1eb0c35114e230845d24110d163108453068a117c313874f2439114e1a2863f0c6e1ac21c4c601104a187a1bec60303d10dde30087df22d10d161a2845f08ba137a1aac6cb1d150d1e1a38aeb0da229ba1a3c6cb0d9a298a1a2c1cd13ed0cde1fe8fa0839b00640108c7703990cce24d863f066d07360e6833283c3010c0f0433388be11741998eb11d6e127475d433388be117419984a9096a4352199c45f08ba436c25190ee8577527c48242758a9e08444d242718c6e19243c742698bfe4a420e6c1cd08be1174134426d8976502a134c2691d5a129475742698962127c75a41cd89720732133c5fd10d24b42115c6b109bd08a630e91688423117c23081050a6907a63f09168839b117c22e84bf095a434a0c5c37d0ca504de318863b0df104be03992da81ef0fdc36685ef0fdd031611080c3044a4202061d0bb043a427a050c49d25de514a031c4db0cca11fa02bc04324fd01063008b80801f0ddc001c041001e38cc0018f950182018c6fd83471c761f2c3e0805680c71f243e880579c7a1a3471a404180ae003c0208e3480af000c26b835a808301040078dfb2182411a020c00f00063e54060834700821a6c76880031f2a010434880568083003c0018f950082073471a40418082003c0018e3d01820d1c3df8e3a80af003c71a40418456000c7ca868d001e37946e782151c6900f617c8846801f0104001867308ba1f943f185172146000c33980410a2e1ff400182710c5e19cc020886b001e00f46f382151ba100f6001867304e218bc007803d0142030c199818d254d00f600186730082145c43585e31f2a1a4c2d282710c5e003c01e834108ba1f8c0ea806308a6031499280568143000c33982710c5e003c3f187df0ada1e3c05040c59bbe08646e340c39b2608546c840a19be208546ec40638f96395c6f886eb00af1cfc69a821525063732007c041007a000c7ca80c10ce60d0422e83db0bc6015c00784db09b239347138e4125ca42c46b8806308a6063413a8e511b3209c42b686eb0142030c3498e530b4a15f40d18c628187374c6f483e107b60ae47278739051232d2050c7e50fc6428a031c0410006003c26d803d1c9a42c46f480570ce611743f287e31bfe08448518dd280af000c2328fb6808300f4001805700c60104050906f237a42c472640a180063e547148e2721621a446f182131b990106031800300ae00f40208e2921620312041c383223d010600180f70006030403181d50ce604bc34f804080c7000c0608063068e015c6a68d5920de030c6a9406380ae000c33981d500c602846a6906f010502860318057000602848de8de3045237e2050c13700c7015c01e80030ce611743f285e50bbe07548588e291c0241bc288806280af08ac02b40639fc2393202bc4830fca000c22e87e30ce6428c01e80031f2a015c0c580a11bda37a4972868b1ace018c6f740a180063e5402b818b03d21a2c05041e9807a084c6ea8dd725ca018c6b2418b89064ae46a94057a1f61a7c0018041018100f60018f950ce617940ea803d0456099c02b8d531a8e020c29986970315020e6a38d53025e062a02bc00306821b1c1f083d5045609fc041800300ae17940f485348107000c1a084cf2696036c041426780063e540e6d06f257100f601e808500063e540e6822b237a4ae4273800e845703dc00141cd801e1a7c01e808500063e5424884e6807b000c01e80f78c5e09c201ec0031f2a00f434b800f09ae030402080031f2a00f434b800f09ae3d6a020c08507c20f6c121822d127100f6001800f09961ff2007c35b0007000c07b837f010208ac0ea800301ee04bc327804120de00f4007857f039a38546f4803709fa195c09e873d040907360ea800301ee04bc338933520de00f4042822d1be2090c1c28ef881ef00f4001906f01ee3d6c10d927681ef0104001906f007a003c2bf80f71c2a374c01b865b09fa195c4768893039a085c6ff87df0fc2154c2aa86130e5e3954224883c839b000c837803d001e473c09281311b1241b46b840f7800600f410d822f21523722050c2131ba50106001906f007a473c2f2804104d2393410d8dd506fe02044af82a30a6d0106020800320de00f40ea8de91bda086c336812f1b8d0106001906f08be00f48e787e303aa08b41098e4d1ba63844050869d0db5000e01e91cf0006010471380f71c5209a406240f7800638340208e270caa003c01e808509c611548e7857f0bca1f7c27e90df1a2a2b2c474822f043637e46e6870325ba38b471586bd0cee51ea020c03d0006383401b800f239e15fc0ea866701ee38a432d84fd0cae23b44a88041048e073471582670e5e09b20e6c7330e1501060018e0d001e03dc71484fd007a00dc2bf865b0cae23a433384550fca1f8c0ea87c30e6e00643268691039a37347168217068e37e201ec00f239e000c0ea803d0cce41bc706804101ee38a427e87fd04cf1f943f1868b0c9a) (q (ReplayFast.packedGroup 6 0x25c061402b830e19140c68159084608440158019004e4afc8c885df02fa01e47808b77048a4a5a03cc423037636cc03c418784221f0a0acc7210319031617e84232631025e1088701012e183c0ac818d010e26fc39089ad083a20444c99139018a117c00c845d045626d421181bb030e4c644e88ff5135208a4780422b838a26942cb89d1261e27120acc0870a8a05640e38aac82b3021c0c680c508be006422e815907fe108c0dd8187089e08a63a78db309c5061e0c6845f0042006422e875126b905662a28087038628e2062c2a10a8a152c5664097831a117c22e8097018a1d3c27182110042196a062c18d0e06021c57b80c50a8a08a2062c275031a1c0c0438af70c7e18dc010801908ba38fc85380c50afe44243a4910304420854002818720d50316062818d0e0608ac56480870032009c0ac8b7501d9056657b86450c6e1a6406b8b250dfa29e43689108818b09d40c687030456021c00c8027018a3c7407381a102b103160c6870313ae09d41158ac9010e2bdc05c80c484eb0634381822b1592021c57b8019004e1d4c17e82f913ae29e4074854501763c7204bc18d0e06021c57b8add0a7a025c0c6845f08ba12843a790e321e6128c76040978042006404b422b831a1c0c0e382298422275a0f4cfdf206608547e441599592031669e8a528187008422f801908ba024c25084e313ed021e062818d08c21174043870d0c0e532c290874b0e9a429c881822125ca0012043c18d08a606340628021003208a43a780870936128404bc211012d021e0c682290ea61d3c06289dd03d2117415a81c50386031427c86370032021c00281eb01b62682043c45d010e43741109090810f0634397815911da22f404390ff213e093410f820905d63af41a19068810f030c31b80210c9208841079045010e1e3c4b24229831a03140f4845d056a18dc22f846104521d4488192dd1daa4b648354229818a06344ee81e90eca0ccc06290a7031a070c0e281e92212117487184f90c261cbc31b80190452001428881ea8453093410f815904123b04476906b117a207414282ea83d3063431b80190dd61d2c3a68749214e440c11081eb000903160c6846108ba114c0f4851f299608440c68703018a275c0e18a52818b26842f480c50c1e0634380845f03860c4c390829f144a03c420e88111326265c09f9139116e3b343f640c5818a29320f4c211031a114c36386eb03d208a43a5874d1a7a09d411589d1038e2b12115c5ef04561fba13ac45d08c2063422986c70dd607a411486070a4202c43a5874d1a7a1c0c4c08989226e22ac13a8a7915920afc9cf8a9084eb0634380860f1022105c20e8721150108ae1f683f714bd08a60c687030e02294c5268a1f0c1e17bc1fb87210fde28944c0841d1ee907a60e182111341073641391aa831b063439c81cd23a207a41348431262a284c4d0854713f907a632286370dea17fc0f441cd831a1ce40e6822b045207a421881bb0ff2201a114ca0d08c211743bb822884571ce4506818d0fc208ac36a8228845709d439c822b108206341a38355157615221aac7e10c150d1e5068229141a117403287c284eb28341158841031a191431b86f70dea1d7455d848904e908ae44c873884533c64115418d8e7210c40f4822906aa06340e68019004e21c41be931506ee17fc0739429068e3c5c7c481a313b908a61148739039a07a430e8a0d0ef6195c5178f1911e5195e0e281c70e150d5639c818d06aa07a2114cabb04510d56322863706aa1be2114c1cd0e7208a4480818d1226109488393130cae06ea489d4970f86283400c802b02f2191431b86f70c9207a42ff83471e2e1e3c7c4910503460c4a480cabb031a1ce441387e1045220b42a4860b8c1645a21a3c347163a29d43678af08f8712244ee42298e720df40e685c715761f0a0c6c739039a08a41be87e10c6e240421286d50c8a165c37a818d0f86171a0c6c40901ae0bdc0d5827d031a09c2480c73904520df43bd8899839a21c621881bb100f4e649894229900e284c39c81cd113208a4416842507fa113441684250f52195c810422993ba1f84322863710e208a40f485ff0dea27cc0e091f7221123ce0e181c5136922664ee8489141921e616891728f8718fc31b845f0042006422e87c290e318040f448079e321ce23e6c00304f51f0e358935c8f3b44e43f4477b8b2e21023aec46108ba181c0718520839b073439cc6450c7e46d439645498c8a18dc230845d292e12ee29082b506ab181437b422b8976272c2a28aea839b08ac0e6427187fe112a0e6c345141a07343ae85490e7207345668ad70c8a18dc22e859704e22b6c37a835515a11d760e68345141a1f8436a87399466070c78c89ba845718fc31b845f08ba08aa25dc54309751cc61f690408a9308442a489cb0a962b5a2a4c54f0a9226ea13ac275148d128622f845d0e62496c25084af895e3aba398c45f08ba434c13690f08e1b118422e874929951c0e3818f19038e2682385cf19134903160e189d08187031406147038e3a4ccc4f946ed8dce3fda36ac60722d11b4e1d7844c8d931e0444c46999062250c7fb86e918c2182420686370c92009c8d7933905fa4be4228468781ae054233fc5f70cef1e148b346718c1210347fb93a30ce119d620586e90b2519ce2058f2e88a7181422946718dd2) (ReplayFast.packedGroup 6 0x147c034800307c20b0c1ea827b001a0f6c6dd8e35049a13f439e8c87192212743af81671c4d01a62ef85e50a3e000c1f082c307aa09ec03484b304420012034c0030442001427e8c87049e358c11682151a8636a4039931a8087000c04b400d87b600341bd81ba801b002c00689770d1e17942ef8043260a1adc96a925f0a3e1d6c0348de71bca37b46f08df109fa12c42b48d1080d30f841ed82b90d1e1ad4327800307aa09ec2ef85e5260a147c034853724c605bc06180050412373a061c003018636fc1048dd68187000c0fc82890412030c6de8daf09fa32b20fccdd51b963594258873482df000c6dc82091ba101a61f083db057205bc03481f9050638cc25a8d50850712e42588d4e83f304bc0018da901860a24655406980060d1c6df4043a1560d2c347800307c20f54982914d25aa497c35a827b0c9e010c1418dbf1b5236f46e18da11b5e370414486830d7a01a422a81f88507177c2f2851f07be0f6c1cb87e10412373c6ed8dd51b96093427e8c930f4231fa021c5df0bca147c1ef83db072e000c3ef8dc71bca37b46d58def1be637846d18df103a61a0c35e84fd008611541b5876919ca220c3c0847082df372c1098d4a8143371c6f28ded01423782097c209043e3512018c0031b8e36ac1068d46801b002c35b874f0ff9002e0018dc5001a38c41418e55025e367c0058e210cbe00c4725849f0a4623a47c6816f1bba01b474e92a50af615bc732416f82de003471882831caa00c4725812f1b3e000c6e2800b1c42197c24f852311d23e341968d5d0ad60dec1ac80b51b4e0df468b432d80063714106881f1bba49cc7324031850639540b780031b8a00c46ae820d0c6d00c61418e5502de00340018dc5065a37d41048ddd06b2170a005c2831caa00340018dc50bbe178c33291e7001600c43488ddd041a357446385c4801700640068e31050639540b7866523ce3994342812f1b3e000c6e287e50fc6178c72585a50afa19142b68ad311f2193492a86911bba08340368d5d0096499c6d3836b00151916725800d1c62129471f456f8fc61f8434687b486b3178c1ac456d9d3a122c6ee806b06f6369a1acc37b24e616aa196c00d0bca123429a4283800637141ed8221044e37d46ae848d037900360018dc50bca003472a8221041e089c6fa8ddd1aba45ec34e82830a6d00360978d9f001a39940018dc50bca0f541ed87e107be1a3c92f8e6306ae0cb42b68e210ade334c66487c11c960d2c35b87a1197e0e5c04091e1020e0d649e98b628adb00646cf80031b8a398c19683df07aa0d5c3f287e30cca00c43268e4b0ada2a5a31fd31501290036006922682df38240018dc502de088c6ae416f9c12000c6e2816f043a37d2305c7931cc514960238f1a82df000c9f7816f1c12000c6e2860b16f6251c292416f9c12000c6e2816f0c17082c6ee416f9c7e0f6c1ef917b02de395425384bd096638c47258e21118e0e520b7c5e502de14da097c0031b8a182c7048223041604ba305c0031b8a182c6ae8227041a395431bcddd06f6489a305c5e525b601d4628412f9aba04bc6ee45259cb638fc0018dc507c217941ea85df0a4a35ec140850104a2321a2cbc16122da0f3c0d7457f8c06486494581ba8a930064955929e8a230dd42d1853886df1c741b745038a4a4c2c8e140d58fbe1f8441c40cb8032032c06a44a3803203444db44a1a5e6536c23744899a063002230c0190cda4af222fc79f168d11763c0912488a7247c48542bd84760bbc15e437d8b0639921bbc42d10e50d563c0898e868f37bc10f8d56868b0b5c20e8f3686870ebc8eb43338c1e3e8a189cf5729ca42d2175c42105da461215dc0d704f10ab62348fa484eb209c40042699d3208341139074845349bc1f1421192de084410e822104124162108c229041651220f5c5ef031b235c2d98f2c83171b3c81741879d8208348354159855a062a061c0031b7236bc2b48dc0812f36f41108e4c80570f843e6401980324b32013c4a709823ab2010d17f1fe900660158a0d0042180c8b4862500562834010860307aa06c4108800307c2063400c80270ea61d2c13d826901d100860158a0d004217fc0c682690e961892010c9fd031a00ac5068097106a0a840104079843e08241108e9480430aec13a818d012e191431b80210032117401380ed0dfa0bac189875112be07ac03c80b902b2030c27e818682b3006431b81eb0c8a1bf401380ed08ba056478b4079803218dc0f586450dfa009c076845d00f227444d486d102b10c4e175818d0056283441a83450c6e19243b283590f1e14744e889a9138a02f436887811e450bae0c6802b141a20d41a2863f0c6e0bf40aa92c70ec90aee15d8275031a00ac5068097106a18dc324845d0f1e0c4c89290eb09fa443215dc275031a00ac5068097106a191431b86fd0543108c7804275831a00ac5068097106a446a04bc9f30422025a115cfb51f96084c73c4229a086083c84241879e223bcc1078eda82b305640c3820f1ff613fc7724187a1ce13fc78f4159a0c213fc77d40c3803218dc0f5800508ba030c1288a630a06417c10790dc81873bd41078f14812f26840e089dc810f1e041d182ba805708440158b5a80f32694013801901ce27444df86450c6e26a437e80bd168900ae1088087031a00640138423005603a4780874f0422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7454581df058a0eac7e5490193ce077c0ea83ab120223cc7f6494f83aa075c10889478c8218e4358493992722c643678aec92731b443668ae89203282450c860f033e075c0ed876713c60ecc11b841d13022db489b89eb23f6203a44cc329113224e4480494583ae07547778e67041a3b5a49cc3fb127218e40eb864b03aa1e44317493983ae07543b48ea5049a3a241098fc89203113c44cc1d903b60f8c22283fb03ae192c0ea8211295607540eb87670c5d1ce63c187388c5f18bc44c904d041a3a8a195c1d513fe077c7494329a2f20fec1ff89010652111455d832a83d3075c0ea81e88657269c4d786390c9607543c881df118e40fa194c32908a2191c31c81d703aa084408f8feb20b60824843432983ae075410884510c8e18e4325811f2956005c0148177065207544f38327065640d2194c1d50652279a499c22b12273a6c106904286533e047c883291ed924068bc83ff002e009408b80e50a3a045c00b913491f320d478148f38f062922476c1d903b60ff41f148c7939a1e0c4d748bd884610048bc4899843e082474b488393ce05ac4ec43c7931226344558859293a0f1c21d4873a25e22ea438c9ef0382276240ec1832429206e3238639225a102437a8b42900f075c0ed8db4900329243668a1c82ff005c014860302fd15560eb81db0aa91ff600b80251ede4e8c07447f9943a02ec51a47cd93ce0e6c4f747c38fbe10348bc47bd8c72192c8018639002e076400f81db004a14ec1f1840d24711dee41f91a08ed329643c18a708ecf279c3c18a148ebb10542c0473d941e1b3450a47398f022a5a39ac41f07fe45e2362c6d70ece0f3c1ec91a10bba1b12392c36b10351c8e3d787bc8e3f1c7c410472180ee01fc14f471596fe2d4c5ab86cb16b11c3624787988e17108c119902125e21f7c2009077106639ac22682af04511c0e08281b88dfb10b408181b68dbb10b432746db87ce303236cc2c711751b5641c86248d7b17cc233850c8d33466480346918cc646920c0c1810f511a0e1ff86030d82196c0d7465f8f5e1eac10a465ba042176497840e38c121bcc071816c88c3108ca7142bd84760af417782b722b6118413c4657905a10943d4464f837a00640dd464d8c021ea40c087668c931e0c1d48e688c8b1c9c39182148c7f0e0c9aa4637894e15447b089548bb3029402680188b8b06f41e781b08b4b180420681af0d824aac0de81bb014a00620c0c69323421afc0c040578cbe15ac02b459d8d7e1a5410a457d88ea037c290448180a24bcc240866f08dd006600c85d8862b006418a423f803208fa2b7c019273915b600c93748a770064a02452380324e2a287c019290d13c600c9412893f0064392448d80325082238c019288d11b600c84f088d70064992439580324fea1c8c01927610df600c859c821b0064086436b80324d1a1b4c0190db50d9600c86dc86bf006438a435980324a7a1a5c019251d0d1e00c86d8865b006494640d38032034a07ac01901e9026e00c809a854b006490142438032143a0c0c0190301085600c864c805b00640164043894e3df4981400d906e0972005c00d001607e410a800d0086000c1ea83db0fbe0f7c1218351279a4e0c8dd824fa50e170a121c00d001608543ef879307b608cc07c8e06842b00340218215049e002c34f800d04850a0ea57930e849f21dc04e4215842a0a94151853a843b0064463804b247d08662af85f51705085634e83df07b6118c1ca40438016003400180431b7208946fe4043842a002c00680430fc61f842f189331ea9010e005800d0006010c3e88dac80870854005800d0432010c3e882271a910866005800d043208846ef42198fa2002a10ac00b001a07e6001821503f236b210ac003044a08646d441f9844a083c6e440d5800638146e0820b1bb1025e04b80d518ea1b2c63d40d58da21b346664097999e31f43678cd88017025c005914d0016003404b83db07aa112c2f2922703f203541a5874f0a65080e014817c83f30f6c1ea844b0bbe188491241678cc2047a050c0a11bc5047e3aa86f6812f003404b80031b7637fc10e8de8812f000c6dd800d1bfe025c1118d52818702940de409787b6025c1b281bc812f000c6dd800d1bfe0f541ef8097069e011c8f6820b1ba5025e0018dbb001a37fc1ed8097064e366402380c308da0252061c047003a05f204bc00d012e45ec06140979b4a37fc1ed83df0722374c1af8bd2808745ec04b400d801a047c0fc80030436089c6d4400d801a07e408f80031a8a083c6a1400d80160034021811f02ce179429b83db06d206ea0fcc00d008637a408f8dd3000636ec1ed81bd091a08346a9416782ce37a4001816f9b56083c6e3416788921d4c06a411f823e0f6c0de83db034e0e0c0dd411f8ffa0f6c26481ba81871ff404bc20306fd010e02180970186012c1ed863e8187030c04b40838442020a04bc00d0006047c1108096823f36ec1168d42812f087c6a940838412374a039c74b192d010e0068003008636ec1ed8209043e374c6a9809d037a06ec43b80828087010c04b8072818701d408f40978586000c1f085e507aa0f6c2ef87df044208546d480970a4209e40dd8c5307064db204bc04507b611ac0de4073845a000c1108d4280d3000c10a82211b51010e0068003008636bc1108e148087003402185df0bca) (ReplayFast.packedGroup 6 0xb0c3fe89a90f6e113c0348ab715820a2c0ea81d9057628ac5a182b90d8e2b1c9688981226e3e947a18a9e9353102c4df462f81b64eaa034c7fd00d21edc31382c303aa076415d8f6f02de113c320863903d21ad45578ac10c72075c32581d509ba1e3c3c0862e8f6f113c4f7844f0f6e01a444c8f6f202e05ba3dbc28513ee2af44d489b280d3113c03482cd059e26ca39ac2d1157901a6161806905660a2c4ee42b383b2076c15989f280d301a4145c3cf262901a616181d503b20aec227864103ae192c5a182b9137e1b1c3aa8069082210a40b78a2b158e2b0454f87b725a21e844c09137101a0a2414581051e9d01a60349178889f07640ea82c307fa2d0c13c8a0d0dd21bac55d82c30d8e27f400b802501ce1cd422789cd13a626c469e8835138e3c144e0444f827e108c0eb82c311da113c3a58e390512373a39ac2c30e6a107c227875500d128361fe82c3117a277416782d1139127f60ec81db0fc210941f149f785a60b544e449f38fbe537a15dc40905751ff616180a114ba1ff416689a70f9a29524efc6470c82109490349dd8c8e18e40ec81d504f24bec5a1494f8c1211bc31c864b129d275e2cc853884131ac40f4c1d703d20824828820f215d0826104822120e9253ea158794920324044f742b3929e22f4159499d83ae07541158209043e3a32476c8ed014121ce1d188732019080e101899c93a30e8c47249cb8d8e20fc7fb4883a25a26f2101c8bd13de080c44149c58f424eb2198c39b06160cc24dfc6e9168526ee79e8117038e49824dbc60f068926a617482d714fd2596970875b1fed1ff617282db14b9080e08b80250c0226a420682031ede20bc9d19338840726a43e1842d0ffa10cc4d4840d0f86191c320864b04060ae4214872d075a1edc5078a1913c625943829129219e1fcca1583b4840726a43e18429135210343fe843303b607548d7938d0405210e2df86208407005c10147fd8ffa20cc4f747fd9352103408b88430ffa462a421c9a9108622f43e18117085a34ba4c8c3490769210e4d48943002e00a44218a0725261142421c9a9081a045c4c887fd0f8600a44db88432882059a4dbcabd05ae10b453f4991a31626a23fcc9910ff126d605d82be935b2af453f8705158d26a643888bd8fbe22f23fec82f0ff90aa622083cf03b207541548281029210a4320863903ae075435883b91ce926965108a430e0a293a4bbce8f041e3ae2154c42904de04143238641055225760dc801f0052053429c819d12ab005c00f848f0131103e1d688e486a319040ec81db07fa0bac4d5842305ee2dd41f1808396864b5404142eb87fa075c17582ed08422d0c476897d010505de1cc839282df25740b78639002e00a432581d502f24e220b7c35112ba10cc31c80170052192c3c88177081e25dc0b78767049a366c214917886a325542198351134a4a1c0b749a592ba100c9da4351942a25744aa89d912ee0d442088413037606644f549778c72005c014864b0f2205dc3b3897692bb0e644aa89d9086618e400b80290c9607049438a1513d626742fe841310ee278c1da81790f1e27fc4ae878113be0b1c31649a1882245e24c8c0b7017229824c7c2fb02a125564aa89d903823c644ce4977849a3e0a4aec1db03aa25724a2c0b7128925b6082896c86a317f41f581d903b607542018351069e1de40b487ed0c5a262c16188571cb209e24b7c859117525564ec89550c9619043da81d703b625bc1cc8429072525be50a8a191406105c1f581d903aa23947b582c3132644e496883b30d8e07043b3899d226621dc4ef82c713c525561d6895516422c2c55287a512722c0a4aac41712aa3dac50149658f4227aa4aac9d9132644e40e08955020a273464589c092ab007c014819d0371254e414931092a31e6c92949398bea1e042d88e68920327640e28a0891332674441c1c7141120ae3028ca0851f0a3c14590448f9b075c0ec842d1f591cf6307881086531f7411b870503ed0ae63f0843122f1093644189fe836718240d9416f8f9a27aa0b3c1d703aa3f7c754908c823f17bc28d40a1884618e432583290fbe0f540508791023e113c3b387df0c8e07546e08df1049a395c0b382211ca1047e0ea80a10c72192c19487df0f221da46e08df103ae08246ec40a186520f54225816f075e0ca408f87e114ee075c0ec80a105b60b144e98fad151d047e32587e10c821edc31c86b103ae0754050811f1bba08246e2411f8fbe191c31c81d703b207543a7811f05721cf46df8da91b860a243d08a7c8e7b075c1048ddb1baa1e841268a5a8143190431c86b50fbe191c0eb81d51b5600c46fa92c109aa047c050416f8652020e0eb81d500d205bc6f4406983ae075403480831b750cae49c8a7114da1b2c530432983b2076c194840107c50ca631c864b06522264415890122f20fec22287910c8218e439e86b52582137419589e68e7b1b1c3b2873c9003070c400490183b2076c48083fb07c5240641581d903b60f8c222863903ae192c0ea87910ed242dc83e8209207d20ae3208639089624044a886b107f6296453883ff143a20ac4a8c1d703aa0842415c1d703b2076c228899110561d3c533917114ee0ae44c0860f14aa44dc20e8fa5101e47ec52d490188960ffc1fd83e503ae076432581d504221144a55894f132220ac3a782b91202)) (q (ReplayFast.packedGroup 6 0x45e206ac2030c72075c325817702fe1124223844122f24ed43cb876701a905fe0bb821702fe070c4ec8423061105fe0bf81770406085c17c86470c8218e400b864b004a07245358edf1e06093407287f907f61da43c78f28839305dc21181c906130ffc19241c982ee05fca218a1902fe05dc17c8017004a0394101821705e6075412683fb0392288453d80b70573077c776424d88460c920e4c2f9058618e432581d508860fec0e48a41144e3c0c3c881df11e61fe477441c9846e02dc12681c9153a2a6c781873926762a520e4c237083a1f740e48f0e849b17a42fe8625162507e62f78f2d1dc5076e1d6865082ef113c1018a1513de0fb40bf82c303f2093421489531432280c32081d70c96076c3da817711c9093650183ed003e00a40ce89eb255228648da896913c6266c1d6896e83f34a1c4ff83ad13d617d43c084130c5905fe507817f040628520bfc24d03f205fc10b8203061207044ec8409057220e2184c1f902fe085c10186470c7246d453f8309081244b437a8aa9133a1b2c2fc80b11dc20ae4563430982fe21c410b424d82fe085c10182c3049a26ec0b78a2b07f246d421e8701061110f607789ad06133cd47818aa8849b080c10b817f03f244b431c86470dea09341f682c303ae07544fc86cb227640e41079078849b2aa436586390c962abc3c7845c8417261c4c688a510b23fba0fcc30902ff085c10186470c72005c01281f9088e0fec1ff83fd01ca1bdc8da820b02fe09742a78801221105fe31c864b1e061e4481387f902fe09343b38ed284170ff400b802507fe03941fd86390c8e1bdc21e820b04b910f631c864b1e061e443fc8f291e4e1b343b4420b8c8e190439686390dee200489081c3134907e68da8303236a108c8bc89fd001617942ef86470c821cb410181d70e6a07e4105843d0aaa1b2c399852115e61c1454245218bca177c299851f01e638d221ec6470c72075c0ea86f504de148429980f3099e39d210bc2170ada26cc21e84430e6b1124192c1d7002e45e46ee8325037608346d98d5c8adb085c1cc889904060b0c2b68413082a105c4d889ab13a6253495482ab070e47a22b6c9c9139a0fb4219843b11be44e439a89cd07da41044de912d134e1b344e09186842f22644e482030586085c2b693b50e6a26cc31c864b135e1e4446387bd075238144d047bd935e273452c881b0bf2220c4d3456d9132272410189cd042e26cc16186470c72005c0ec801f004a0f3c1ea856d0dee269c18286cd0e6a14ec4d787bd1362104c2c047bd935e26cc4e688070b0210d43de88c7219515b6101821708121cd210bc8991392080c4ef84470882085c4d7856d05da26ac50f89fd13a5287e323864103ae2024396870522f2082e50f8e030416375a2b6c9c9139a191c31c86f7134e1b340ef8a2522f1085e22084471392080c4e686470c72075c00b81d9003e009410b86f7134e1b342b68555944a38041058dd4842f110422389c90c8e190400b81d9003e009417689ab13fa274c3968705042e380c2b642179356076c0ea834f1392191c32088090e0a1cb452781f30416085c4d88e830e3e1552527c1d7002e076400f80251bae15b24efc8991392075c52783fb089a277c20f8425084226c44e989ab0e0a07cc83d4a4f935e22644e486410c721ac435283ab21912266101889905f2269c5278a53135e077c4d786390c9607543c888c707563fb2529ca4f03ae005c00f81d514a61d6c0498e7494a722641fd9427149f226417c89a705e626ac0eb843d0886112452781df135e0ebc4d881f31bba45e2527c32522f12266161820314a626ac4d98899136627348ff89d3082e293c4e0c5f5138129664e689af118e29561d4862c94a7080c39a89b3082a0a144e682c305fe44b44de85f9149f27341d6862d0f0227024cec1d903aa10241404913885a27ca115c1d703aa08ac4ce89128fe71fcc969420589fa514c3998204949b17dc0b5857494930bc48ad48978bde1e0c44b88d68fff10343ff45678cc619842b34a47802a00440ce4a4381820ad215ec42704760adc0fd87df08160af4a5a80d2857b102c3ef84270476476415e4a398e0246322c6c6110b192676161899c8afb181c2be4a358c1e3f0233fc16b0cfd09b6259826c8cb312c432c47c385f63b2a326c2cb0c9918be17d862e8d8b208c362471f808e36ca2d2c7c30b4910be217871e8687107c1a14a33894e4c0a015c3d5005528be0018da8944b000c6de4a1f800636fa50ec0031a85284e0018dc2941b000c6d5432580063712124c3ef064907d6128824883930fd40e441d383a607d24fbc23326f90db620c836c83ef1f740fb49c780364f6a139d2e904e50c562028314847f11ac11f49bf87de34c240dc2e129911ff61fc91488f6f10b4a1b424b8006092a326c3f724690a3620c828c867f000c19f439183b60e421a8c401084a0606413818104e90bae41193a281eb06ec07a894c85672094326406985861ff403489a9056501a6034835105d51cd60b789b286a30d444f1444f913227ba1a8c2c303b246da073cb4303b2075413c8017004a1bac073811706a10bae03487fd0586206c39a89dd089e0bac54382e71355113e956844e8e6b0b0c40d83fd089e0b0c956444f82de29fa034c7fd03b20754161844f0f6e0aec034873505860acc0b74069859a) (q (ReplayFast.packedGroup 6 0x15e42cb854925fe486452545498b2e15e42a485ca8bb3105c2c745cba5fe273a2cbc5790b2e286c2ced1d1142d165e02b84170b7e16b4502858f88b6115c2cb45798af216b42c745978f3e3dac30894768b1f015c2368a008b17115422c85470d9621a48204579933e152490c89da8aef0e8c2b6c2d3117515260e08056897721f4a61405780ae267c55d89f089472b8c7fe8a6480af128c4f8845508b6115c02b882d0cae1e6c25d90270c4e17a43018a3b0b5a16fc51f90210306162c4928a4b0f02246c2b844bb8976195c3cd882d0c4e16b42df854903064aa22a4c5490a4228022a4c45b08ae246c492858b140914862fe845508b61e042b844bb80ae285a251c52113e2285c08b8549033e0fe4500856d0c4e488431088350bb6177425184bb0c2228442918ae3250e494c9f991b527c115b62d685558bfa115422d8c8b0f02260a2a4c31313b514ce41a8f008a47115422c854708dd148681689f0802f0bbc00b450f88b6115c3cf858e8a03123c8bb93f289e328142d88a0089772bd41fc8455163e27542a380b90ca5128e3ed845b08b217d443f946a893f4fcc40a9252891b17f42fc8a3688e31b2c968446f8d96099a236c45508b61e042fa8983261d0f463c085f50ae10c5e1fd913c84f715dc2e58578809f08ec1e8831704f62924027802888d71ba44118ff688c710640f982cf05210e7e1d1839f17a91186300846e88bb012c26d9130889f090c0dd444787d233ea221c5ef1d923e92220c603117d0066276860702f20eec1ed83d5037600640d743bb8b2e179a1cac3ff08c10df62068b4e83031094200860503010dae109821f1f8d0da65239266857b25844b191372272213200bc0170579060600b818086a3005c1a840f5802e03d21b2c0170bb10d7e00b872486b3005c2ce434b802e19121a3c0170cbd0cb600b86dc864b005c32742b3802e0aca18ac0170cb50c4e00b8682843b005c10e42db802e152216cc0170945032e00b80ca8033005c00c42bb802e0c5211fc017047d0aa600b85228487005c287422b802e13c210ac017093d082600b848c840b005c23841e9802e11b20ecc01708d5075e00b839483ab005c9d74179802e0df2086c017021905be00b836a82cf005c1b44157802e0d92073c01706bd035600b835881a7005c1a540a1802e0d1a04dc0170659024e00b80d28107005c04d4069802e23ea02bc017048500b600b82148053005c016402585a6007e0e08b8c802f00940ea801f03b2005c0eb80d5005201a402b80830142055c04989230062251c1dd844f085220bc29d8641005201a40ea80a103ae035400b801f02ae024c49192d503b2015c1dd913302de039a0abcf430105028603480570649020e0348057077101a606a81d703aa084401486410c721ac4034874f085a523a034c0d503ae075410880290c8218e4358875503b201a40b383ad0756279c0ab89ee80d303540348083048e02820b3c017003e03541158093022e075c0ea82110c8218e435a84db093600a4358874f0eaa3f2c84390812112081483f4157a2660282073c017004a039406a8a5d136628ac16d89448107055c53f82c500d1015e01480d50c8202841fe80830052035421f88ec805300a406a86410c720822014c02901aa039c4d480a113dd00a606a80e71352028400b802902ae059c02b83bb0692250c0bc415785b201a2073c0d502ae02841fe8b43048e0aa40eb801703b2007c0ea806903d23a9404982bb13ba050c07387490625055e0ab832581aa01a416c82db058a0c944d9415782ae03540b3415780ae03540ec8df52619015e06a8f7f03ae03540ea8ea502ce07a48288fdf0c8218e400f80290d6a4b0424d84dd09aa4254856909b00ae01b434488e91f1a055c24592a51f5e15ec31590b8887b10748a3432b908242ca192c7cd14fd0c264679310855303540ec81d525120282134c75b295909462029308842f08dca28420381b2181c0c3c1050b8905de058924281ab061c06a86470c72075c10182690292094410b88bd05ee111c22086f702ee05b4195855522f1085e1018187042d0946101818704a109a60c3820303ae07544a38e7504a3112410bc0d5236a4c5415483008407061c06a86410c72075c0ea820302920942101c0d504060bbc0c386470c8209a40a38f191e861cb44ae4203830e035432086390612051c0a486b1042e0c9432386390df2080a192c6390f320c9428b82b4864b191c31c86f70c0a145c8e142178c8e18e400b81d5007e251c819821709da1c3499784ba842f075400286470c721be481c82170e762ba2184c18704d3190431c81d703aa094635881c88407080c10791031e42094488e420383ae09a20c3c30901aa19040eb81d50e06061c10187530ea2189431381c9053e134c23142038e06007c014853912da16644a4418781aa0c244a6820305fa20ec06a870306120bf400f8029120225240c3814912aa0a7c2e241878612075c0ea81c90ea214e42cc8187000a0c94814418783ae061c1929073041a3b12192c6191411080e92380d505fa4c541e7890101aa0bec32381d703aa462c984814912ca080c4a78e748613041406a4269a0f241ac77e825184a21404530424d87ee3fd43688edc842f001477685012071080e0eb81d50eb21d5c0e4c2691d323f2410d903282ff1b344b941778bbe) (ReplayFast.packedGroup 6 0x24f443f88a10a0a1b1c3ff92331c1d161e4fd85450946267a2b9d1af13b515560208a0a8873116c22c85f50872115422d85f50ae5120697987fe84cf0f0c4ed82670902285a2a6c0b1202115269788423231646bc1b281ba890312044ed44a38c1204140dc85c5255611b606380d487a318241a842678082099c5828b0d0bde11b4559842504662bec1e887810c72247c54c898703d20a6c2518ae30d960cdc583446d88da2bea133ca1b04ce15242378a008a9328042f783d10f02247c4c3851b129a4aa40c889e90a632784291d40102f114863d488210e3a2102133c041162e1484133442f885e2102290c0410a42510c5874521808214842fa8afc8a43010457e804107a21e0448f89870a361fa453486cb225a2b9228ac2fb0d0d143e7fa82c7199513c62b1819102e646fa263c1830455099e1338afc898b06e407fc0ff01f600a2237c5f50c710f0e4ed804114160f0c2f58a0087870104505860d08b6115c237879b1256131450b845908b6249c3ed887d078644e46d88a00898b015c240c113143511be02b8a1b2552060c21880411416183422d84570b0e465449f861b1e324edc4cf854f1421114e07f9280879301d47dd4267808211b455c416183e60dca089d2a9231646bc1b2894c80af015c1e4858e80af1f7422d845708b218443cf870e8083044c55d899f04ce27ec5008057022605842d6845508b601042f98453124215cc0b48a0709021484237448187a2292a229c0570226115422c88c90a0e02c405c876f13b501062f9811302c216b422a845b08b241dc02086c70ef2114a02bc05713ea099c2a089fa84cf28040b085ad04ce1554133846f142e2484462811302c216b402b8c6108aa115c4fa8a110a9a1312237c5f7022605842d6845508b615c43bc8041142d099e13389da87a3115422d83d084cf0c4c089c11313e1058690c811313e2099c910848d02c245d45088a170a4627ea0b0c2672442058402b8a31146e45d4522846f0d8e1b2c83b8a4a88df1a8c2a0845508ae1164282890b114223044b184c702721d1a133c26708de45d4522902d1636015c313883515fe17642aa446f8226015c5168aa7157e15e45618ab10b721552133d2210226015c1338481154e2aac310853f0c0211bc561448d8c0220cc31144819576267a133c11313462aec51641618bd2188c0898161106628b42fd8aaa82c3123452585fb15dd044e28a9221022616b42878a0082271454089922100ae170a089c11313b6015c005872f0c6604140e0899e8227099c4fd80570a62002c27886a30e5e180c2408433225a488478184ed1072179c8ed918b235e4aac0b080cf0052170c3978433248a0a7408983050a920ba45b8454988aa115c84c92b5211d14c627885490a6228022a4ca11202e20bc50b448184ce12042a491d115dd1526240826709e22b84298c5b908d9145613389fa890312042d692208903167402b853124fa015c29887e709e21204351901508aa115c9108f190e4e15242a690d30a2a43c2298c94d0a625212240d0150bfe18848e884808c8f03540dc4645a5164882319c4ed0bfe179c322918d0f3212542cf83750e5a18cc35f92c5256e147a322c4ed0bfe4cdc08a918d0f321ca4132859f0016179a133c2671401190620491b9019a06bc06e832c8af318042bc463988aa116c77187891305099e1338a0100ae16e44fa45d98b722b522bcc82f0c4512062d684808a93270c23689ce84cf099c287ca11248e11b450b450983061c0a240caff08da2c6a229c50508a615c2133c50f04ce015c2408a310a7e474452891b514460b5438286a30e8a258489b942d27a228a49438a3e8903143c2d284311436143c8c580b10b4a10b495586010e5e13e421980570a92142416a84810c42031c38180d50b85120695591af231610343ef845508ae0c14a4c808b06fa4dac115898509ea179c2cf8481211d142622a8a8314ae14fc28445498a1e169421684f900ae3da42bc89e5231603342d2842908624aac8d7860100ae15222bcc53f0a8e26e22a4c9ed08aa115c2a4817305762424115819700fe1ee43d090d88a931c1416a83a3285a265c4cd885510b21d1499386a307ce2a4a287c50f04ce292c2bc85490be62c022bcc50f04ce292c3018907122244dc457857914e61b3c1f485d90b8a46d40828a8d136a273a2ecca7301623ffc8da8a8c8af3180c20491b9019a06bc06e832d064a2a342188429164650b4551454980ae2b6429f845508b2141428386cf016246e4539450f84ce015c22a84590d9617e41f690410af2262446485050a1a14fc0588a311372061e30181868a131b3c17085090e8e234c4b5426780ae143c50b86cb04ce27d2287c45508ae180431085ad09e214fc28784c58d461312287c5ad0bf6115422d845911fe228448e8507034615cc50044f180ae27d2237c45508b211ba133c45508b214fc13340578a92143c39780570866172c50280570866143c39785490b9613c42ec8a1a8b9716fc42186270c0220e2287c50f0a933c642a4450f8b96286c2a481050a1e18ae2df848f126d143e02b84170a921c0c0c1850f1e862c2457d8aa108da4c3c3d085ad13024fc44b6450f8c223dac436850e8b9718042a488770c42210c9238a890b5a2c1c58f841d0b1d165e30184092372162e1b281ae8af30fb42fc858a8a93)))) (q (q (ReplayFast.packedGroup 6 0x1c944a68849180d1c968968bfb250e2f9c4268c070862044c9a78523180a184c5ea839f0e4a225a426c5451093183c7d2899911aa401c5fe483389e250041158179032e035415283948a4713c4291481b8666150c234476fa36a1dba36ec70505aa1b74993476fa77e4a1c978842301e2447c11981bb030606443b7833710362cbc5958b3d074a07cc1688833262603bc3cd87011e6120ce59e86a5165e0e943f08247104e2cfc0f08449076e41249fa92d50d62412c9a686670d960a9413e80e11669206e943842325e203c40dd81830ede0cdc88f81c3171a2e445cf82cf03e6153c40d906b0892411240dc1c3173e153c9438b91074a41523b7c3fd0ede206c17c844b07322d045978b2b0f4220cc7d2476f83862e345d18b910f421dbc7d2483383e61da240dcb41165e2cac59e81f3100f0b44382914306650b9e8da8493023e20cc59c8743185a20c441381c305ce319c6328c470e0a0ccc2a7885a8f2f0074008817c82bf1c0499841218046057c0904743823e182424987df0846478c95580388cbf484c616403980720752249cb390f2e047c32f87432316124c1be808b293225240dc474396721d0c3cbcbff03822e6a3a1c11f0cbe102c59c91af022601345ff87b91ede162c3cb912d185e30645e48bef1866151c382942d0f420e8c4cb88550e861b1c3ff8991217d2006a2b8ff2892713b430087df243246bc95583bb092605f22c5c42d0b490816276876d0409128637387ff0dda1034302816d09da3fcc3b6866f03b212842c5927c8ff30374014465f8cbe2ce212bc0bb0d9e095a3ecd2130b8242b232fc65f18591f36070931e8f7b34ec3d08ce685cf0b3c1738cb68f2f1e5c65282e9196d1e5e16982d71a111e462f588b31172228446a850b0ba6401a3c7c83505411dbe0f983a50ed34f7c4ca47678c6a21223add17f2859141e23385068eaf0e8c993465b882e196a39cc8db0e6b490448147258f361482387c6a507561f6236ec3c10879047e618803d16720a5436e8c1903822e6c8968bb305be047c61984172442124c5ee86391845047e36e8c19129a4aa480a8077185e07a45ee811f0dba30648968bb30d9a0b7c3ae46dd8bf207045cd870f176610240e9804d17921b745f782d3074618b43c08c228e1f243c08f46f988e63fca320c7e323b1074e3018640808301040e946f780822202379c0f112ad1b7620a8413188e3274299c40900990a568da8bff007a0a5447c8b39179230642118533121e2eca14acb39007a2ffc5e48c2f0dba17fc16b831317364bc4078902718661c1420e92210b5a308c64587811302261c89b88b1123e3e8ca16880d052a17445f7879b03e229341a18bdc8dbb2f2459c8c1925e203c41de86870e0247e461946c599be348a1abc6cb280d092e1fe88d9089a0e1c8e4926f1d7e474c12583568d6b20b478146878e0a0ef6365854705ae24a43a183c1077a4502341c8292749124e93581e90b86006424987988cf3101402645cfa3aa471201ec03d1859092689c87db230e19e42e78248807b00f459c865f838e2ffa32dc4151971162e28b811c872b13d4a0c411fa36a2f2201ecc2d236a30c42f78b39007a1f845e49443185e153c16b811f1736308c3c0839518321b2c3528f44823f070c59c403d98622ce45e48c33083a070c5cd811f007a30bc38282d7136e196c366865e823f0ffc21185451832464c30381bb0b1606f201ec60f0bde00f45ee88d713162354909861a807b183c6118781200e24ec49e91372272241408f8bef007a2eca32fcc19225a2eca32ec23303d1078682c93f50d62198433186650cce416c82e90531f6a1b2c3c1878103c1196e30790e88c9f1e0c52a464ba23e07fc03e91a68c730ea430f46338c06409a026c6030d8206bc02680c38852030c2274623a35e0d948c545f791ce1e6c9db41cd884a07322f9c167009d1766304865c8b3b36c42c7d17f1f490ace20582b28aab07cc1d082cd2085116e379816c847f108c3ef839506fa06f2003c6e9000e1814a3f84ed0eee1db433780e103b208fc997849124f911661f682d51251015e21587b30a4101060208555038a27c42c780410aaa070c2118057262a275202bc0570aaa116c22c80412532264c7d289ed250e281202bc0410aaa17c42d980568b1f3c6402085550386267a2c3c42b0f5a20822b9c7110d8914c6420825c808301042aa450589da1c342f3857d0ac605e20dfc0d5037d14068b583308903125c23741ed881a07b49368481036511be06780df005111b633186610ffd03d621880f48787203c408879b0e021402020c3c3008111564a8880e878716dc50042678afa0066085801880830f0c4ed82670aaa14145028041133e183c0e389f108464bc411981bb1402064423789e903d227ec2a285cd0a610106020845513c2115e2048f3888ab010432a89fb0bde183c3ee845508b6115c22c8ff50da217344c089890a7a21fc46489f50a1a123c0588e251c16041426c814c8083183c40487dd1576010402a8a0108de27a427880ff037206f40cb80d507b20b6487b404182d20104500443981fe06e423685c480831f9c0208455087220ec70f4505878628144ed85050a92285a282ca1704ce15544ed857313e214140e391db133d07b602a81ed1f3e1ffa282c60f0fba115422d84590b0e27ec2f6861b1276) (q (ReplayFast.packedGroup 6 0x3fd221cc1050e0622bc2e2819101a210e2338d28717f630144638c07012a2f9c7d281050e06264c0c88197227213147fa8baa812b2fec2a28b3080af024416d861300ae3c642478109060a025442986fb0e2a2dc4859448f8c26015c2888095262102465fd9287119e0b6c29e8545012204249df8b6b012a19c41be848f0d7102460828703262a0f3c5fc848f115e4e8446b8535234213d43a6809091af1c0c082848f274214d43a984f50123054c04880d48cfb101c04d867c919f0b6c463cbfb0a86300a462c6cb230d1c762ee93f28a2310c4082871d0a224eda460c5ed0bd6305a45fcb2f0ede2ca245ec2c7176d22e65c5876f172122ce5c68bcf08e22f323c6c4070f1a164a3fcc09b0b251dd636789668edf0e8c7d28755a25e1b4a16dc755250e0b6c0e3876f0d5a2cd42f69287165e044c5a086f105591dbe08293150e060f3c1ec8191032e0b6487b81ab0bc203523aac2db038a4efc78c8ba3172e17b49438b91245a0ab23a4c0d503751b4e1f486d88d5b04245958b2f16522cd459f83a30a1f0fb4287464790b24c9a2f0c04702991316049898e88f313c423c80d1018e03fc323447989e2149426280d501fe044216dd28708f20b6c78c8c068a4b10140ba81aa88f30b6c23c85f10bda34042518c5488f311e45f342db85b62cc2156c60f05590b6e04a82db17f62f9c98885ed180e11e63078fa5133223549a7861a88db1e845f342db8212071c5d58bfb1782300c36789b7180e25349df81c706fa2eac108cbfb1782243c6024207840e32a41718c6c840f0b5c1648c8483670e8c5df4111837a0f643fc85c481470ba496482df18e1025604a81090c26028c085811105b6233c08e883b24c64efc15481b2812b0ed404a86130da6042405182db0422081c41d4211891e1c74486934922560d1c356875f0cda084216dc0a30c260424420820786fa4efa051c095091e184c08487490a720a7c29a871d09ea22fc41d40958eea184c16d80a3119e047441d81b9022202549df80450edd028e16d87750a4a028c3aa820710464efc30487ff08da3b3c2f0852d08f216aa103c2db0c264aa441d40a38a4a0b6c3698613014622cc10392948a4b0b6c0dc40a3814622ca16dc7750c26149408588b9119e0b6c41d48b98a4a042c16d83b5033614940da86d30212184c41d85210b362d2c8408619210514960cb87750c2622e4467811d10760254292804503664efa45cc6130da61dd445c883b032e042445e88b30e9e14dc11884f5117f4efc206936a917b028c8dd87190a7122ce1da88b291731c742188511104122ce04e884a8eeb184c93281bb0c2621043a4810b05b70b6c9df4749929a20fa1acd22f06b11b4e08482fe83f708ec0fd41bfa23e06fa35fc41f0da506fe80e941b037d17ce152827886331afc34587490e5907f620f864083f707ec1f1831903fa17ca37ac7e10bcd06fe80e93c9037d048e7ac908102463a9a2d4d3b90f6616a213fc27f0eea1bd2457c48f053d08060dd819102f107fe3f186df0055073e91781ce8113028c88f8f8703fe080404445b5978e16d45e1477584fe19b413c45e38bc61dd41f148a18bca4fcc0054899898612dc75747238e4e1c8a3d5c0ef26261eac1a54897a8ea0432337c1d9092a49f223cc68d298109ce23c866f04e5220e2a789b691034a1c597487f8476244a43ed2f5166d1416303850490e34d243a9931280a709fc13e8053054921a6089884090c736dc2d545298a521ffa1cfc2d305d22f320cdc85d073e218a0c9c19b032600a2431c3a917a50e5e04f839690bb0e7c5f3485b9a0a331c3c08cc290a7153c2a28cfe8de316dc59b439786220e5a36fc6f10dbe00b22bac7810ae912be92d826d095e434a426c0cd1099169e5fb839b17c907460bc856303a2169a272d1d5008e1392426c0dd01a91fe62ee80ae8edf011c0d9472583a216aa311c1f320a517de06687f88ba316dc615417d8812176c2b1888f035e03740be454d92861ffc374883e8a4710b40de81bb03220432285c7a106d90f3614d8b36872b4fd496a429b8b6e150c2f687810d960a6c4c389891316247c46488d50c36174c2e8850b201e4002096c3ab0d4a218a084d2870ede1024896812d085a08ec0de81bb0212188c06a80dd280206ac44780530bbe09e414083e305e221741e6412d8ede0e5409685490a4644b49a98b35167e2cdc5a08337167a150c36585b70f021fa44c389891316247c46488d5200e174c2e8850b0a9a15d2291c8090a924a1c3098725109a0eda096c76f225a0e542a492f10bee307c2a285230a9230a421181bb03224bc43c98be302f21e1406e92bf008e04b22fbc76f072a44b42a49353084606ec0c892f1250e148c211912d02f2037495f81690bee214c5ec8bdb17c215143c086cb0d4a2ef416b8f4490a70fcc3c187ed130e247c7d48bed17e616dc80085d10a9e07e2426c52325e11c962118b7704e20be441b45f785f20edc13843958e4a1dbc896928716622cd459785ed072a21345a085f70a462cb22fbc431166e4aa40c18113167e2cac8ab8ee305aa260459e889f0bed0e569438b2f081206f40dc83d90322065c59b839500524aac06e9401167e06ac596878902d20c2c1cd8f48909b183c9438b2f0a462cb459b87a10b6e2d1a424c78510a51c963b7912d038e2fec2a2928717ce) (ReplayFast.packedGroup 6 0x2e42469cb930c0610240d7884302d22ff41aa849287a7322c5fe424187a609049b542d9880a46240b982d9036112ee3ee855f097517662ec88de81ff11e407f48cf90da1622463cc2d03322fc22e4c0bb0d9e172458848ad87e22db238acc01082e3dac6168715250e2f2ca168bf0911f1e847954345868a17262e48ee0864322c489b82370e0a07dc7b5821717d60c8460c485387362e42405c2e105d22ca23ddcf4317cd1ede08281508f5f16fc9d447ad980e1e365d181c1168112e686e90f909723af23b9c53f0a8e2cca398c4e90d1e1382388c3ad17811b960cd83b5211906ce0d98bc0803f2f0400f8b2a8d871b0c5e0839f16551b0e16a82d7166119b633680bb01722e2a336cb27017a2ca2320cc0517ea0e8c5e7808907724ef22ecd13907da36c460b4585880a2cb2108d1b504210dd6294896906e914a643b8bc886eb21dc5df435f986a30dc3988c00848b4c4c1ba87ba83cb0794122416f904615cc33e863106bd034e3d6816f01a61e3204dc7e1080e4d044138275075e4c4c36187b102de026c3c6866d26fd0d7e38b835e82431f7c7a08120814f20c42ec80a6879b2aec08f437581de1c448f7931308621f843b587730cea0f8c122935106e90bc60828703046214e400d918900fe0aa2053c40d0c121f7c21180c516ee52941be936b23160edc8d380a7260d013e178804e81ff102406b82fb01ce14940d5817301fe14a2027c429081208ec02740a381462dc21bac01b06e90a961fe8167075e05c2114c4830b09079601a81e483f710c411992a9129a1f842008275220e00d411441e5a9264d220b3c7e108064d0411e842b06224e6c0f281e302de090c9a4839706e9043e12083cc81cf035c2049401111e06ac22985df02e60a949a0404f809e1904372816701ce4f62027c2f1047610a42048a49005603340fd83e3056e043c0274791885200e22a6c7790a9900e63ef8609255600e48d746fd8216090a36bc7df0243462c9558121018e090c37e452983724bf40a542bba36a3112090d18b018e46bc20686090852114c16c82bb02421b5c29447158206407411d82ef0f6d16d659481c71755168e1f483e71699015e8da805689cb1e045d843cd884e44f214dc5430b99062e0a88153008a03b202bc0570316109414d871502120c0c0dd92f103222f1459a8c1f26a62ebc0e1823705920fdc5cb9443183a305c2a786cd0f0225cc7a2944d0e02080434f86a3016220842928c09257e166c2d184e48537062c02b87150b6a0ffc1e8944305362f3c4298bcc8537015c97880f1250e062c38a85b528860f441ff8109117e150c14d82370d9e0f3459f8bf5185202ec3c8846285372ec414d8bb8879b243c1e645b582120c0c2dd81090b6e16d43c54303884a06ec97887e10802209c0e682750f5200d43d783e302c60d1c18145b58bda0fdc36887ef121e262459388ab017a3ffc22ad44310150e5611b82cb28990cbe1ca9048837f150c19788ad1ffd062e0df818b184106fe0c580570e2a04249438b3517d62ebc0e18b970a92307c60b83f70b39062e0c58bd1031606fc02b860f0e2a0424370928725e22efc5958ba50836070c5c683ff0a924da45e785db1fea17344c085ad0b6a44dc22a485385362f1a0c5c1bf00ae062c2a492f101e2231c61f8abb0212214a463c5491576042445f8333132e22dc10b8b290d0e2ee245fcc3b167a243c5db43c3853630aa197c5ed11aa234c197418b80ae0f0c0df860f0e2a04242db818b10172e7c0e18b3c8ec3401c5cc43c39746070c55d8b408317150c0c541bf80ae06fc1e18549171a070c0628b2a878706fc38a8109179e2f445958ba51fea183c2a289810b9a44dc94385ad0b6a2efc20d83c28b773de4595458f971e070c59641bf80ae163c41884230a9203149438f0101d606fc2dd85b68d5b2e8c0e18b408b771ab40e180bb0b762e42356cb27165e02f42dd45b79652070c5c5458f80ae1d849438abb0b1e2eec4058c3e8b1f17b42c78bf5167e30a42a285b70559163e2f6858f0a8a243c5d486ad0559214e5dd880b921e2d023c5cba103862cfa2c7cb2f0b1e2ca23b7c60f08d2202a3b0c1090e2b2aec02b46e18a8615145b041d9a83e1e2c0ec87608d7308dc16594908d5b16dc5d8428f906e1132144c28f1ea60a247a546738d2e4e3a338cbb71fea30ea30bc6cb0d9e2ee22ddc1f31df90d5e2dd9036810f150c2a28b3c80af021c02b8357038e071459a8c1f178a2e5c7a1810508f21c0c5f58bd90322065c60b915705b20b0c0a8435780ae021c0e381c5166a128c5cb425785c6095a103c5f906ad021e27c80868147081c08b80a286b3418c1ac42178596085a14ac7e7052908fe55d823e862f107c18b4593899e3d9a29ec419138907d63ed81f4878f0fa41e3448f80564d3221cc0f108790b6e20a84131935021e02b81c505b6151429e8087172a2ccc94384791e32128c5f48bd7182a110c60940878ce20b6c29e85450a86015c0e285930c32185c943848f0d5a10e45d08ba31722021c5cc467185b614f42a2854300ae07142c994bd250e19c43398109117e2caa339d287020a128c46b88af171a2e44339876f171519c65a084a31745164e6088b9f08722cf21a3c8230ae6101c33e809b0bb6164c37080d3068e4dea048c415082e32ca02bc2db0122015c338458f8b1e))) (q (ReplayFast.packedGroup 6 0x4c9a05dcba103822cfa054c8430b7e176c2ee849f0c4d002600b8009015202ec60e81878fce22fc8da8bcc817700243f380bb175604de1088b3081f746d45e040bb80121f9c37d880b01762ebc59a86cd03822e5c07d91b5060a20e485940fb8c062ebc366880b129a4da42028bd90eba46d45e240bb801203ec05d8bbb1652046c8da8ba481771f9c37d80ba81f700241f686cb10161f9c37d894d255202ec59481c11e6a2e2c380860326d24d242028ba707161e0c1d48793219502ee07d91b507da4104365880b165602ec38883c681f70fb4820898911561b2c4058285082a243c28782bf0c9a0c14058866d1bd61b040fa85848153005c00487e710ee02a460e8c03176e2f343688671131222ac15f80b1030e39ca054c01710ee00240548bfb17562f041fb804f1e32301c5738fa70c2214fc5ff8bf9020a18aa054c01710ee00241f680a9175e2f1417086cd082a08dc78c8c210e0a062c15e8beb0e8207dc45388dd0c9a089436940a9802e00241f688770d9641044c08989131a44dc42a88591e3202a45dd8ba5082e1c140279483117502a61f69041131a216443b87e710723d0c98a8703020a18943138a3d07ae0f3c118829f0e42111c83185990732066c8e98f64801300246018c3b0fbe180407d8b3d038202a45cf40fb980603ec43b91d1187a2f343008bb71e864c5438181050c4207ec5f983cf0b5a11841d187a10ef250fc3694009801204dc5fd8baf183e2cd440583e903822e5c2c585a502262f14208842918420c841148bea826f002409b8617167e151c1724331a36a2f3a172c009180a202c8da86fb060a428209bc13717562cc436780bb23a2301c8da8bc10a8e0d1209bd1b5026d0ade0e08ba2826f18043ef8137165207040548b8a826f0c1415b86010fbe04dc054801e826f1b3c182880b05ca03ac33687ad1e0e1c1409b923d1e110b9630087df01531694206837d231606e4214936b138e02a49459218856f202c41283c501d619b4785400990ee00245fd8baf183e2f141f482e123a2105411b8c210e0a062c5f581f7045323741d18446831721dc5e29287085230640de8611087100260c58c0517561b3c43b91d1180e18047a18703020a03ec31081fb08da08a49578008831721dc0c58bb9179e3d0c78c8bf5187e50b41d18754831721dc3008f430e06041407d82290c421f7c2e1928b09ea062a114c8430036062e180818a83f704dc91e85370a7213d42cc826509a6291c076814c81f71c0c7a18877094646bc97e8301069903162d6884317fe2ff43cf8f6b0abe12ec4ca84eb232a08a429a404f809e22f4601404f85aa0b2c5d5401798360d7c00b804f186e031417c833718722aec59d889d08460ff422583990bf210740de81bb01e2060c07d8bf10f4217545ef8161119a232c45b8463046a0f0424786c7202503ee9438847185a22245ef40c5809e30dc60d8bb5018a0adc59d40c59576005a027c01708460d7ca508bcb018a2cec60d88311e022ed40748c390376060c0de80f1046e10042268399014e03ac0278bf103e61e84657846281d30c0c0fd404f976a02ec2008423089a4a1c1d78c2d03f62f7c4338c3903be1e7c9a28eea802f0d7c60d8017186e17e40749163009e30045f8841316765094612878105ca18b2027cb3b18024a1c616833118720adc5da804f17960b4c07d4331a50e30b42148b3b0bf24aa4119818f056e2ed420485f7035630940b4930f0f0225d48b342b7921e2272074c01706be03a47a18f1918722fc461b8c01056e4f2c4c942b792d230b40ecc703020a06440cb84c481f730041f6943311c903a600b8c3718362ed40748877179503a660085c90a1d014e058850c802f30041af80e90dd2005c8b18b3b08d64aac8d787ff18721de43c88bf1270e0cf443f8bcb05a605a432388dd11be44dc4618969066230b44198bde802f300400b8f4110ee2f2c6128c01173a0bec20586e900a60b3433a82fb0dd20764372405390ee2f2c2148453037a06ec07d818f0486024c029827d03c62f7c0b582cd1efd005e17d8687179608ec216810306ee0adc00b871b27aa054a343c2cd104630e420b8f41173a0fac7a18bf1270e1e8421d88e511ba30b489b880d0e021c0c082925903221312074c7df0d0e458c1be918b25561824045949901d202a40dc946d12911a1e8da8bb50a133c6461c8bcb180250cc36988dd113e3d0c5f887a10a1205821afcc1b06be1c5459d825d186a227459d854705ae217c40e8c36823717e4365868702363b8240ec5f90d96151c352881d1e89217e4138c390e0a21e44b0913708464f44a1688c7037520763c08c248a17265c45b89951196142a38acabb06bf46d41af91631676116622c863a8c8f22ec1df83e717be20cc0b98c2d103a08aa22cc86904b90d7e1af8c1b1e3211622e4cf43284911666008c35179630e422c8c3518722f2c6008b9d07d63d0c38a94250c8e266a22cc7051e82217c61b83ed15ce1164308853f185a303c08288ae86bf46d46008bb507d230d41708c1b179608dc1af890718721c142e481f716763d0c5f8490797962ed460d8f1922c62cec089890f186d0d7e60083e9186a1b3c45389811ffe0d7c05880bd23162e72480cbbf0f4e2f2247fcb910f4e2e6a47dcbf50f4e30c2479c79f176523b63cf8b9a91cf1e7c61848d98742) (q (ReplayFast.packedGroup 6 0x124c9438bf708260e8c31682df05a607445dd41cf8c0617e45a08c2b0f024c3c4c3891f22ce05a44bf81af231202c42048be517760ea436882df078d02ee4a981cf248e46d459f80bb1852180c90c85ad03ba4a1c4218c130a8219020eec4170926239c3088f6b168e26545f19195231205cc2c48175098d073e9238c3e81a3105c14140c7882e3dac4c99139261e3fd45d8401f8012005c00f8c17248e307c9878981113e44dc3c085f510ee2f1420a89530e063d0c610818317d60e8c3d0862d28120dca062c703020a1c841188fbb053d007e00b8009003e03140ec80c70bf203420a0c2cd081d034620b88770e063d0c0c180d10a52308c5f7878107460b3431640d1882e1e7c7b58611132a03444658bc717da0e8c0b040c79ed2031a068d30f232e1622063c9531e8630cc5fb8ba3185616c41d186c8818b21dc7b78bcf1852105417d8f6f12a61c0c0828f43069a30fc0c1807102a22fd404987a1032230c41538f6a803f002400b9247018a310c43b801f171a2e945e785fb017a1b4496889811312262c89b88c910ae06944a98bd1082e3dac2949287177e06cc5e387a1120a1e042e9902b0ad6143200fc0c512a6491c62187031e86031c98a83cf07ae041420a801f17162eec5d88ba919161e041d187a1130240ac89b85ad101a1c044b6401f846e0b1c368850f1fea007c126839913120774455834f057e201405885e0818f041461f8bb917ea08dc16383a311ca22ec61888dd03ee1c044eb896c818b405c30193150e0604147a183cf0b8a06bc06880c702ba0354a3193e30a721d4c1a640a98f422fba024c5f9009102169fe8ff480a709ec2b881690bae014c4bf40499fea13943f6401f91e2143a004c0170012007c60e8bfb00922cd40e08b9717f62cd417486032372074c5e28409009a2fac0d780cd01ba0c942188c2105b60c82024cc1d10ee2f1420a82d51e323d0c610832117d5007e00b8009003e01246018085180e2cc42a391b517821b0c38280a909264a1c5f3942d132e21543a286a30b962fe2054cc07083a300c38285471ed6265c42a8878810b300c5988547129a4aa421880f10306165c1598b93180a02e436583f90ca611c423289811312249443d88c910aa46d41038bc10d86174c1de874702821c0477b808526921ebc3cd8bfd0b12124a024c01f002e00247b48b931e32300c60385fb033e21dc5e093150e0604147a183db03062f9c236942d132644e42388c050c02446c31080490b9649142cc859b17f213cc29c853f0d461cb43459100809316b46018c0717822f9ca168995232a11b420e8bff0f7218442c680c50906073c5fc401f802e00240548049003e2cf461e81c1173e180c0e991b9081206bc5e6839f01ba01345f983a3042230bc4198be107ce0c2c45d853d11b908461d188e5077e0f9c90a822917c107463c681d317a1007e8da86c30422124c9438a3d05022f4400f8bbf0366180c8dc88330f42213406e8bbd037206ec1f383db087607445e388e10b5a214479f4281a36a4a1c51e82810e0a0b9415e8321874650b44cd8859132e22dc4ca88cb0f424c9c1e083bf28a21bcc1b842e5a50e180c8dc8833109a03740cd83b5037206ec11583db0776074429785bf0ee642f2140d2870f1a2fdc30191b910660e8c42680dd02fa2f940dc81bb07ce0f6c99381d10e4a30ac47085ad0f362122108d1b50d8608445e8801f0c0646e420480dd009a06bc5df81b311ca0efc1f39215177a08a60c18173045508468da86c3082a08447b58611133621641148280857b2cbc0e08b9085030eb420a8f6b133621644ca91950c221e7c47286dd077e03c40dc8183242a16245f642298e0a10a40de81bb01e2165c36e843d086e0ea411a8ae701761f7c2059341165a07045c742118af646d43618b410f1a151c8dc8409009a1ee45fb83a30f4a08a41f6821084532fdc3d283a30af61ee45a085470d864c9c46f91392082084661f90a5217e531457c83b4809302a400b8009009221dc5e68c3d262a1c0c0828f4307b22fcc1d18211185e065c0c885cb0126304461380fd029a119c06a935500960ee431142119e862fcc1d18f69173e0fac43b8bcd059a2392024c0a90012005c3818105009220e4312862704620a7c2d686950b3208441324049802e180431085ad0012446c7a181050e0602a47b4887704220eb4973822907d601245e88bbf0a522f0c3d085990b36073e29f86a3039e14e2024d31507b60f641e78f43020a1c0c16a88bb11ba238c89b8855057a065c0c885992516024c29c84f5029a1c0406a804905021b1c3528740857b30cca168bee84532e6c2cd8b8d172a2e445d1853f0d461e84382910b039f073c88042118e06060c98a84111e863da443b85cb042230cc2948b9b17de0b541f58872842308446158bc717322fb416a83eb13a108462af821104522f441ba8901054f1844467422987d60b541d688e508762fdc46e87a5113e0582108cb8d17222e8ca1687a10c223eaa0fdcb3703822e62054c01700122534954859708624c540548b3d03822e7a054c94d2552165c21882b3262a02ec2fc83ed236a01dc36186cb2082261c4c4898d123e215442c87471dee02a424981fb03823cd45c68b990e0210549938781269216041cc83a322ce03e45c78b9102d2507420182a683f70fb4595818b875a) (ReplayFast.packedGroup 6 0x46bc95592290e050ace2148453036e0acc0a842db8d1a4b520e7cabb039d0b661d7831116921ac4961868d0685073e0e78c00857b0b2c1c742a78c0a0a9a159c18f0195073e61a81cf17690a9e0fd829f820a0a0e8c683590f31073e8da81ce83f7101c3bd41cf9e3207ec9d98f4305c22f2c61c8bf10652073a140c43b1176105c65e420789da51d48c6879906b2125c10342738c0a1f7c276918d0f3251d424b80cb229e0d2c2b086f4811b126c046421187522f7a103c0cb02d907ee206930900110126304845305b201220ecc79f19124fa20a2c145129905be4118723068d034e2b9882302de493c3d880d283a30fb41cd82492461073e46e8756830f0404014414b87ea2c4208dc417079503f6049814a8173221c448867e80b310ac8eb80590ce62082024cff70b22250a00bc23d01f9002600b8009012e01241899021250e02e43c780eb02362cd45cb8beb175e02dc0c38c21106a45d42cd888e82370c4c05c878f01d601249439021023619b441a91750b7e166c0e78f1d1e5615043d08be8839f223c5974187906a07ec32b411b8626510c92381d1187d02e602480b9183a2cd408d8c21250e2fac8da829f1789046e10890208173012418992f1250e0a048da9021205a0a0c0c8817903060a9c08d8b9f17e62f340c380b90f42106c6138c8b1302262c89b889f10ae2034443870117c2073c13981e31822027435b84670d5207640b0411b82362e344598bbf017226044c4841b0f4244dc464880f0ba6081a153cc3b17ea2f3c14fd42d0e0a0b5c2854283967a2c9c5978b3f16561b2c2fd83f90eb61fba140d2f101e2408418991b504222e8c61e8b4117a240b461f83f905ae0ef489d87010d46073c60a42118cae20b40fdc59b0c4d02ee16b843c8093012405d8c19182e40843c7870b03062ebc60f83f7288609ac61040bb809207ec76f82110f1e10cc14a91b505022f1c05d8bb085031e3c0e9902104f7060c135c6110f3e16248cb8db084233b7c0e8c78f288646d45a08bbb17a21b4416481d083f7012441a81fb0422491c08f8b3f18522e8405c90210306108c30888e70b12249c496888b11a2221c5f183fb236a11345e78399075e05845fa42118e16510c61f41fb9dbe01263858049183e047c60b81fb062608a45cb41fb8092305c3858c1f023e30842128657105a18cc3cd8b9707f236c42d88781130e40ac48f83990cfe11341fd8bd880931c2c08f831303f6084459e8c27173e30ec8108183009230f4125c6110f3e47942c4404998762e7c61385b1017247e432b8693084608cc81091b504960122108c70b062607ec08f826b2042060c1088b510df603ac33686171e4d09ae385831303f618942f485df023e108c9789021236a08cc078826b04f62d045d18bd107f20b5ca59427ba3f2195c380879b04f62cdc1de8bc684f71b2c3c0827a84d72cfc5e78ba10a8e02e416b90a71e3a03aca67826b254606741bc844c84f71fa44c3891f10a2459c7f3839908a2113416183e507f63cd443e41fb823e07ec4168c3d184e2e7c61d82298c22157c2d887810f3e0ecc81089810306454a0fdc1fb204246d40c182118c221e7c10885f90d9608a42c487810f3a249a114cb3702362f1a108c79f0c2230a45e7858910da3e8a0fdc82d168230fc5d185470d964b444c488551e8d0776382850a83b33acc1118ff883a70fe41fb8b8a83a317e46158bbb17a22e8c3c082371a7106ce3cf80a882fb0fcc1fc8b8e81771074029409795760022024c049184e2e645d88bc70c2e11c41fc900a8093195c3cd882d084a1e0402487810df640ac64583991316113442b83fb110e1e4c04b912480932e342fc8b9f1716185c1ca401f8abe15d2004c0170012007c5fd80491662254c603817d01764a1c5f38f6f180a11b40d98b930172106c2fc8bfd191626044c491371192241440685d30e02073c5fc85410a0d073e38e884283674a1c5f385f903a62f044198bd510ba17520bec953180e02ec7b78c0509262fec2fc91b5178210749f48993227205f41e98b9282fb068490c88d30b85031e1aa8bfc81772eac92381368093007c5fd8009002e01245c980bb248e301406381d91755031e36880bd17fa17ec3c08ff5130e262448f88c9018e2fe42df88d70c4d031e23385b928c21af205dc01f002e00240248b93248e301443b8bc117fe254c603841d07f23dac4c991391b622ff2029c0211ed501265fd8f6908822eac6039247180a0fdc368805317fe21dc5e0841d0091014e2fc8603108618845fe8bf90b5a1e046d88467130e262448f88c900a501267b48bab07ee3dac4c991390091007e0048017003e02ec59a81c1172e254c6109247183e0fb420b817d18324a1c5f583a30bb215b4063843a82fb034460b40c785be2f140e98bae817702ec06381fb0f024c3c4c08987226e21444a9878d082e03442499287057a0e8c3d087d5101a16b42dc87010c421c748a840c78176254c0e780c70926180c2fc9219108616b400581b3237221340dc92871066066c0be87250f3639a4324878117b506ce0638493250e105c8da81b3166e2ec44878bc6836717e41f68781261e263442c81d11fc618b40d983a3121e2ea20e8cb29165e2cac1d186d8818f105c1f680d11ed6031c59b899b0812074c42c804d178e15dc5f641cf8bf22d0461581cf0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x1c04a344021804201245de402181a63c64010804901a607140c4805717b22f745f28be10bda16cc3cf81b280430794010404781b2195407a804700aa05541a58ec680d3208c03440218092034c21981c50312015c5ec8be5171e2f7401093e917c6266c0908f4110b2066c3698ba680d303bc98986930c0a10c42b9882b0dce01a43b581450f2a159c3b24205820a51e20f2cf1901a506fe30787050d9e4332010c60f07da2b9c5f081051e862f4c28a896900422e9a0c4c203171d01260698049037e015c5e48bc703123c645e841898c1a1e7c0c48a34837f09440e28b8c83172f1c2d78bc88093012406941418b662e6a024cf190091047621882332552291c2b7894d080a4d640f28f648093050408e818b00ae484c0248f41057e0cec0e288ed173e2e5c0d9c7050a861dba024c613028210cc08e883f0316015c2e09213037e071415e804919aa1ee488a91190e0a1e7c3de418b82820474153416f853e200a08ec141023a3d040b78057038a2e645cd8ba30c1a4fa43cf8189932a46547f28702823b0504219861302de015c0e2811d174630cc36b85b30f722fdc2e083a30f4a0cf208ec16f038a015c0a087031e8622e430482f1235e1c4c38c92fd023a19f20b7c141080e08120a0c14102de100c0c481c5031630845d18c3f078630f20c5c16f038a015c21986131076183c0b983ed04d2039c3dc92130b8206cc88c4189828205bc89681c517422e8c5cf83ed0c1e3e8c4cd8859031505be21986131076082402b86fb038a3d0c3dc85c12426444c88c816f18422eec3688c3e82df015c479821102e5050621986131076062407f816f00ae07145d08ba317360fb40a0416f85f6036c37587c3056a1d9434592c102dd06262198613107610541048057038a0d842e09213020a3d0c178836302a63d743ec8189050e41ca1b1cf4305e21ee41dc87512232431c3e3910e86c32e5c5d08ba31716014c5cd420984a207145d1820917150d66218901d27721ecc0cc8396857f07145d141bf838a0a9c02b8c2117762e8c61e8c3307d21b3c8c58c2b016216bc0df42a78866184c15342bd8c1e2e5c5c58b9f0a861dd2102c6052656041410242938c0a08149954269973e2b9c5cb424985622e42108c21100ae3d0c381818304921c04178424980ae08dc16383e9082a1cf44c98995132e266c89c9195116e21647fa829311762fac60c82bf182d084602b81c5172e3fd44c09137159e3d0c47f4209846e0b1c1f481c5040604148c68f430e022e440fb88dd11b222ea0b9cba108f230a46188f430e062fd447d81830579034e0e38b2b0422071c134841508664a8406981730212038c2498b350c1a2cdc0439007127644dc7b58113168105ce06984330c260c140518157007249943ec415781460c143ef861309e2015c28286f124d613b42e381790492407441f890d0a560824393815681a710cc06984a100ae124c5a0860d146a26548ca91af25562cdc0b9822b030647ca1aac6130b82484c87e43238a9e151460e431f8c0a101c9d1947f265604741028045247509a695081c70c2609a4084912d007a2cfc59b8b3509f603440438309168109a621986130b6a2cfc59b80bf04d20b7459e803d061203445a042dd80ae49ac278861304922d94420424980ae184c0bc870d0b8e0d5c8568305231a1d3412442bf86c2459215ec96910da4592158c2cd13a10a0679688c484d3101407b86cd1302262489b88ab06660afc5a080b12552253429281ab02ba05e212ac5eb185102fe16980be8493181c276817902da120429a4211838e2cb20fac0db0dd6290c31741e58fc249bc0f283e283df1f8421880ef2626253415892a8839303640a840f38fe20952032cabb020a00240fa82ef03de025c4a6883d0f320a7c032918d06fe03cc060922f0a2e07220fac1f5198a320c0f780971a160b7468641f597be025c61b821103ea0bbc124841517950926161861f184907d68da81ef00120b0c124839b04d20a0410181f485033d0c64041f5886a0e6c1f3828103ea067c7a18c4e85033d0c64f42699e8633a2124c203012e09246378c41082a4704327424987ce09a45e584151176092446f42699976105430f8d3683eb08dc36687db03e909263668237049107d6191831f03ea0af20f7cf4305f607bc63c82f5193208dc04b8c7304d2335c6628009058652ec6608359050203c446e8a3903ed07be7a182f506c6329ca5d800905f6320c0ef811709f22ad41348d0f012e34341aa81ef076220ec7f84363812e30dc134809705f6494417a82c3074e0a0446f91391dc630921afc429089d0d5611b83ef0e5e0b0c363874d0eb2406c12a903b11561c1c384898906bd0c8e3ed902506460d521afc6c720361fac002877d0f0e155c44986f686b308dc66284152976330436981f322bd09a6134800886ab523412a426985f64aa41a78871069609a41b181ef071639d21a1c34706850ac601a82b0869f051c4a6434b8e9a1d640774347868e226425c4347896212f425f8eb2868b3af4a2f84ab1d690d0e4bc8eba848b057487041dda85a0b440ee4097812e00220e7c0db263d025e302809701b6116a04bcbb5012e073c63088770a1105be082814e81a7208c069840701de05bc38b8244867b0ee48624313855246ba0f7c1ef16290ba6a3a80ca80d30ad403487a885cb) (ReplayFast.packedGroup 6 0x9a61ab949484b723040044101820244fa12ad3530011090e18e8020802f032400b420b87ce082a0fdc5eb0c1a07ec23f423f82d6078211cc501043b104c624421986160e6c90a4211a8de452a104c2c70db5046e1f3811a840f15140c641fb923a19da0f2c2c702370e6c08d41e18b5e08620dfc5af03f106ce3b4896883170c740b9417f87ee05fa0b9d1b50041041e276810682e310bc98940a9815230ca02ac055186505be276889682cf12a487a4145828a301a043c08706462cd20abc2a903550546306854f08d24f420a0c543050104862f785f1174104762f7825482330fec35f40ff97f603fc60340f98d4a0782074c0a102d9034e8c080f6816708dc165873501ed029e11b82c52031014e20382ea8083101c8f887f8806b1f7c3028273040d0086010803500822aec5e04041806a2ef402980a7006a01040598057178a2f245958bd10bda1b842d982ad177e0ebc0b78f7880832cac5e6854f0166015c5e28bc9031617b4306861b127a44e406980411166209c1aa40d3974a16ec2e683d1179d029e0538abb00a5029e01a8053177a029c02b8bc516562f242a28f7901462f1c27d8bce816701642dd40a787f605442dd4053806a00845e0403580a62aec01a802117a9014e01a802100a6029c2c78b2d02121d0c5ea912d07a2510c5ec832317c613ec5ed40a7806a163c01a8b2d004200d40298bd5174e0ffc0c483d128861d0c5f18be117b6183407b854f0d31014e01a802100a6163c084874317ca2cb40538be1225a16cc3cf854f0e0a2f642f6876e814f18345ea80a3225a16cc9f48bd926a626642a28f2480a700d42c78053006a008411f8bd480a700d4029858e814731840534053806a00845ea83ff03121d0c5f28ba717c610740298bd900b30ffc0a8403d8f4a034a01ac03d1e3200f4218861301460fec184803502124aa4119818301662ce49348b3d0d4a03a402c8b2e81d31e941d2816112f61f5a059c94d01e210c411992a902120c241fd86130082070c0a08b9f17361a940598b9100b30ebc0b382a500b20b642e0871f01f2407a059c7a5074a034c7d84041929a042c2188233255204241fd87e10c26500415493ff0b82484c29d8243257e243412d8e7e80770e947c54035807a0c2405180e9129a4aa4078810b023200d408e8b3d167e2c9c5948b2f059603dc3ed81d3033e08dc20c8981130e2624458929b10a222ac11c8291061e0c341ae864d12060d9c01d80b300821a843bf87d2823b00f405180e9129a4aa40858035023204740e18ba0823b253407883090b6e070c11b8b9f172203dc4c088b108c500d61fd87e106220ebc18b8083293600d49a8858728e504664a6810b086208cc1fd87e10312538c154816f075e0472051c03d0042184c0518109277e2534085843104664aa420187e1022650041548521072205e429d808303564d8c942825f234a24d2051c309060a028c08c93bf0c26044c42087d882334efc184830508621f84309805709e214149a7926b09da181c0eb85c726ae05e406a85e70b42033c290811902ad039e3d28b6881a7227c45882cf074a0db41468462807b0084069803d15762e4c1288bfb08f22ffc60380e7175605c4090817281ff2eac20e8c03009e06fa073c2510cd22fec309847909122ffc07f80e718062f9c38285430f4e1dba0b8cff513023d0c89b8144807b034c010803d02e2108c0d98039174506ce0b8803d0c1e152459381b300ae2e5c5cd85ed0a8a4fa40a084688367183c6308b9f0666153c0d8c99911aa1d820b8c03d0c262e4c5988c070c1205c42508c0303f61b1c44141718c1e2cc402b8bfb092617b42a285b3018f11a49f4403d807a2e4c5988c05180e17bc307841d02e2047c2d993e913322354063861b02d215148c4860717f505c6598810917560b2416e416f884609c41fd92f1037608cc08582a9257e41b40b893c2807b0fec01e816f00ae04240a88b8b17420fdc5cc859d250e2e420b7c423023e05bc90981b10366107459b8b3f166a1e0402984fb03b22ca4043839905f209c20d9d3530846183c9f489951332465446a861b0a8a305c9e791f28363108c32e416f823e10743078f6b132a46540dd818323e62e6201ec3fb0c262e8c5a08c3f0ba205bc01e818982a2015a0b7cc2b0bde05bc610854509f505be6158781225a181c5dd91890a3605a488841518c0e478c18a81b081eb179427740d381a6008407a812181b2183c2038abb020a0484149805717fe1e7c9f48995232a1c0c0c1858917f9048630784070c26300c41f833313322ff446a90070a8605bc5fd40f581a6008407a8120828b25a45f3412181b2107430780570be2184c55d883b180a2fec5ff810500a60fe45738f6b0f3e16cc5d58c031326266417d913911aa0d340a887ef0c364c547a1870327c6032427e83d70f7201c497e816521da087488c40f581a6008406c841d0c1e2aec60294690e0220444c9913907a5036655d8c0681a70684069805703864efc59c8b41084618340dd818327d226548ca91f3166d034e0d0861301a6070c9df8b41167a108c1fd841d0e0a0ccc0de899701e222dc10b85b705a2201c0f98297165e08d418883af13e60a3a069c1a101a6070c9df8b3f1682108c1fc81bb0306036408f826b166d03669438b370b3a2cba069c007063d01562d78c2a8093)) (q (ReplayFast.packedGroup 6 0x34c3078039269e07e201cc0ed01ee045c07d80390f1603b407b80fb0072045c30991f518c252842008831172e090c01082a101d6028e2db866d10ce0ae201cc039180a0cc402c811703121d0c3078c1f04aa15141ee80c68073028c250805717f6045c3a1860f010e17b42a28039085205144cc88d51a06186a07dc0f7022e03b407d878b180a30ec198818900b2045c3a1825507ba054207dc0f701da03ec8da8b9f0a9e183c5c681b1066503ee2a480f7022e03b49df80fb1806021c30989cb110503de07b811d15762c9a08ecb9301ef03dc08e81c9167d047607b806916e503de2a480f682072cf410b8b2881ef079c59840ed810e03dc5d140078206001a074d27d092e49f430384ed114251d424a85e708de15840744007800e516491b8292806b00845988c0501da04145ff8103006903de04380d3084600e461f40d3980e021e04381728167037c00c40879e3202cc04393be8167044c05940bd90162cf416f8bb681670c740438613017a02cc2f783f301a644b402a8057092610c495481830f26484c2e087830fda260449285210f360e2c8b290c307522ff2069c0871e324efa05ecf19016617bc04386130b6a02f40e3914b0752263442c86d3165605c43cd86f10c9102f604385b5277e02cc09b84ed2296261c48f86070f0610c411980870fc2179c1dd855d08de06b40b4900117f902ce0438c05038e25340828b3e810f46d40108087104e1094200831d04ea060498980550d26441c0e692a9129a07bc1c38163021247244f982af1ce1021e55d80210166510c084811f0c1a034c896808704aa484c0df861b127a24fc89c885101ee533405e40f78c1a063461d40d38166042422a80d3023e00842a7860d0242070c16240d388aa00840598b3f021249a48a58783025902cea218021016607240c48743023a484c30680d307e61e0c3f6898b11aa186c02c808681a707240c487430c1a484c0108c3b17722f3c59f8c2907de08dc2a781fb200e05a449e91e31152181c12b81be816702cc5c681c3039d02ce55d802103a2066c0c5817d024216dc16580b30cda03dc0e1854f172e05fc06984ed0e021a8c5ca93f3023e183416240f781ee260411b87db164e067c44a8b2f250e047c11f8b368337062c0be87db28862edc5cf8237033e070c59e80ff185e4a1c5f9819b22e1074655d878a839f2aec59541c9a00a01520cdc895130105de306860f18650506943811e8237492c42281ac820718143ef947f09da040417440ff80aa080c076818b01fe2aec5ea40ff81da062c0e28b8e81db3c6418e8abb008e15ec15440918ea651a2023c0471576015401082f5020607240c5828c80d3080c02a404795760154076804700d20c742bd861310761e4c90985c101fe024488b40ff863a184c3c992130b821e0c88b40ed81da081402a40ed80d20a1c18e857b00aa184c41d81f5057e03b4138810305ea0acc15340ed81da0714603841d296101a602a91db00d221dc138406980aa476c0e782bf00d2183411b80ed033e071460388ad0f7503b65c98209174502f638780918f0a30a202acabb236a3c640108091017a066c161805702ee046c02a8c191e8603b202ac0ff07ce015c0a081d10c32185402a83dd1f4e0a0461741d180ae03fc0a087031e86060c0e881e504320a3c306829a82832f1c5e48bcd179e16bc30681408237090c02b811b235d05de121805708ae046e3cb8105130a1c0a048cf1903360bd401080bd04b60bd417d82c300ae079c124809102362ffc6188c230cb618e2048cc17183e2fec04886388237062c02b8703262a3d0c52383cf0236079491483ef046e3fd43688177035509265e38bc117a22f3c20b83a70f1218b20f3c18b05c9046e5dd8bab02362ea2076cc2117f6046c5f540bda36a015c19d8289017a09c478c8290817b066c17d82f500423c6415f81df07de062c15680570e063d0c1d882492492006c52380bd01da079c76c428797420714602428180ae0f741f981bf0b5e309c5738bc683372aec8da802103363c6414041bf982e06fc60f42818042090c02b8297050e1c0c7a18183148e0a049148456850f008414b8243020a3d0c28a81d10c1a0a1a0f2c1e5187d0a1e02b86132426170441d8793222e1e0c42d8c3f18620a1c614429784860b920cdcf1903350a4602b82bd0c1a0ab44a5881b052d0a2615e8613091216bc0e28b988337015c15e82430c260a2430c8f430b820ed40cd92110f724312140c6fb0c2620f402b8291051e086407b86cd130242cc89b82e1050108666178c03187a08645f942c5831a2e8207fc0ff17810afe5d581c517150af65ff81c517350aa63098f4305510ab65cb81c517f50aa641f82a7876a066c90890d0852f0afc6034281828a0a02148cbf5187e301410c8c30851f2eec5d98bab04322ea2146cb8f038a2f52138cb8d038a2f020f2cbb917ea30141f481e483a3015c5e48bff176630c4138865b17de08dc36882c703a109265d18b9b171a09245c94289851a07146038281178204147a1870317ce408c18582892492204a146c05717462e6c5c68b9307ce3d0c1244187802e061a0d9c7a703650a1e2d8845e828317e40a0428180ae2ffa00fc5f5003d09ce2fa8f9a843b0f9c10e4087810e0022138c0571831029e20c80a683130ffc0c4406980a601a2135c5ad068d) (q (ReplayFast.packedGroup 6 0x3e4a07ec0db03b1008607e8f1900422aec8da80db010e089c04b872f107a0a7c85986cd03b103f606d8abb012e1cbc8da808703ea1bec01080970655005e00b810500c64c5438183d90322065c06a93dd01f9036e00480db00c61eda113c0970279086e35887310d6d083610d9065041a402210dc22704363ee212ec23d094e3b0a055c005015631a4748423d829a059c25e84a51d71059e26084bf02cd05361a2945f098612b4878414990864cba0a3c4d70d6d009e11e84af04da009a031c0630292051c0044149820a1c0c03185990f3200220a3c10501b61e648c6814d00ea134c7dd406384ba018c17d82f7069e096a031c25d028e0bec17782f7001205fc0e4826722f6018c3868171012e04f41f68f43069e058c158815080c7025c0a28009028e052409b86a700c63d0c1a78163107a3d7a133d4690011018e276853700c63c4c15a425da652036c00441db8bea076a11ec4af047a12d424e8eb8847b3acc25490d68193177431040af847a032405784f704fd0736128800881bb101436080dd129a0d949544087810e04ac16a81cc810f0b2c170810280933c6460a8f43026e012412e8415010e2fa212ecabb17f1096e980862680932aec43b825b04ba3c642949287147a00245e88bbf0bfe488442185ad17861a8c1d187a10fae25c489b80491019097678c872f04ba1f9c00485ff0da90976133857b10ee09745e7426790ee1cbc0048bcf09da488414f81050a6a132c3bb426389f2002212ec6010b86188212dc8771781095e3c085f51cd10036404800c84ab46d455d824d80b23e12124c5ff10024b120fec6431dce07f2121c631291108fe15081fa82470b5c164812280b301640044239a25a002210ec5b1031900e60e481450212054401c81d8843344b48b142179f7e084c7404211801651d2105cc11105e04da104c4b7071a24bc0e140658ffe1034131918a8043008403240978042025a004c02100110036010800c840f008431b40438042010a102c0210c7507ee010825c83f3008418d41f58042323a0f7c02119d507ae010943083cf0084a1241e5804250ca0f0c021289507660108bb483a300845b341cf80422d7a0e6c02118dd07260108bca838f00842a941c580422dba0e1c0210b7906fe010855a836300842ac41ab804233820d0c02119b9066e0108d18831b0084612418b8042347a0c4c0211a0d05fe0108c0082fb008467e4177804233ca0b9c02117bd05c60108c2c82c700845f84151804230e20a2c021186905060108b9c827b008461b41378042303a096c02116a904ae0108c828247008464a41218042316208ec0210aa104260108b3a8207008465340ff8042349207dc0211a1d03de0108b8681e7008469340ed8b7e488203fd2190b8613b4301857d003206e491b879900fe26140d740eb877649141e788eb02f103a62cb92a881cf14b414e40dd8c06462206cc0db2589034e1a1826b01a612e425a90e481a7130419a40c7818e00849b940cd824604ac09e8e6c818f00845b78b55058e2d7a05fcf510252420205dc021270102b61f382388147008429840958d9a0f1c8c7820a810f0b54190401f8b6225d400f4069a7fa1fb202bc02108b101563cf80e6808f08dca484039846e02ea01ac82f0dd9008601a802100aa011c20b803911ba44dc024873c807300d40e28057004200e45cd8877171a062c5c7928710a62e4402a84330da6087415f82d503ea2e7a02bc0690041011e01c802100aa00d40e28087174630cc0f382510caa4a1c61f8be502d230ac5fb85a704e500e607f8021806a071c21993bf00421d0c02b928703162cbc596839b00722cac29180df255646a459f816904e62cda01cc035038e10cc9df80210e86015c0c58b2d250e2cbc1cd81090b4616d40438b41017e08dc36988dd065207dc59e870101d100868da8035038e2cdc01a81c7165610cc02385b5046e02fc01c8b3f0bde00841f380871682105c9df855f0b5e3b8c3c481e10c3e261c193891f049a03cc2b88b350d8e11940564047806a071c59b803508664efc20481c700722cfc010808716823b8c0f0898102d244dc0d5896901ba03341af8b2e807300d40e38b2b004215ec0438b4108664efc30992690db60ea405f854d03b100d601a8877008d00d60108047012a028c55d80350072068415e928708862f9a051c0ff008d0256023808701b1011e8da803903862cac0d08021010e1ab401a82110886220414a40358072011c43b803500722aec02340358072011c02a81c30069011e0d0878b236a06849df84010386090c01080471062318415080eb01462cd2023c1c31656021c0d086ad167a0ccc4cb88b71326247401093bf0846011c9a18102808f070c0848b390cfe2cda01cc039012a011c8da8abb0042021c5d18b8d0fce110c10881411721011e04a82bb007202549df818b1896021c62e80c7008e315c94384431899031e01c80950316312c0438c5d0c1e17bc62d8ec91f4502568da80950072016401083f3018e034c076842303921f9c02b811f0a8a06ec13d8c1681db021c0e4805702ee1f9c0f5811e81a7108c0e480570fce047c1f981bb04f62cda063c1c90042021c02b81770fce047c2f78b41040e308204ac0691782031c04a912d01a6183c59885b5027e04a42a58237087a2fe438084ed04ce4632063c02117fa) (ReplayFast.packedGroup 6 0xc4420387df002a0a14087802f1fa20c4c12a9162805f1f7c00a815b080e4d0408483af23ea18248d780570d56090200ac429062204243ef8015075e47d48d7834900c900563ef8407268208d42148109250e00bc00a80112556458c7bd809b108e0464071815105860b9c0a28611228a03c44a481b6805f10a40de86fd0375001e0748007011605dc0178cf9007620a467a80491ded00ee045800702ee189c045800702ee00ec7818cec8077001c045802f19f24c4c954859b01de1c040bb894d01e200ec67b8625236603149888ca316d60ef467a403b8116001c0bb802f23a233e2017c007005e03a477b402f800e022c67780e9172a001c0458177022e03cc9238cf70bfa0fe40178cf11e862fa43c08068805f3d0c5f4841b022e2024045800702ee03a45ca80f3248e33dc0238cef1916260489b880d0e021c0c08282310c4216640174007826e2aec003902d023e03a45ca8009182623e49108c110b5a02544b8898122e20ecc9688bd70ef21b1c07e835317d21ad407c803a812b40b4003811f226e025441691b5182a4fa45e1400781d2001c21181bb001248840058595011103a602c808b02ee0024068c00b00fd02567818008811704dc04580d112a60252068c08b0866034477b8113026e037468e8bd6812b0344045894d026e10cc77b80e916f203748aa811318222f5c6098bad012a26fa068cf190117034409b84331dee002460a804924423c0c10580eb0115034660a813701a21f7c03f800881a303ac5f4928701a2170c07dd2210011034607f818b01a2066a075c1370f420e8c6098009181648842d6825680ff486430180fb09da03ac03f40fd8bfe408402c8315048a149a07dc4ed0afe01fa079ccf500922daa063c14102e605ac0c6408b849e2fa203ec7f700fa1a7434d8697289d008e011840503d2022c0ab407d89920dec1c181f103060e6407e810309ce01f4079807d018e0e0c07d92f1034e487a07dc72f04b5031e063807d870601f495d940e818f0dec08184e701fa0e0c0f88183073203ec06380f3831606ac0d980f2818f189c081837b09ce03f41cc921924ea123441a8d2118be346c0638d2882070e0c9f1863f10ee52a207ec37b0706126c1b480ba81f71b1407cc79f0f4a338a071c40128a902b6004916303d249ac00e84ed0456005c00c94630a69014e0a280e3022e04f40048c6102fe02b4029821903ce05440ec83e905be239400b8170815b0024630817f022e02b416f821903b102b60048c6102fe05cc0b186e701f205043ff877928ba02b207cc00918c207040bf40f7a06208b474340e3808204f2063c7810b6240aa05dc14d047a059c12e8eb6814f0eac0b940a1945e28341098a1c811317fc44d40858e961bea023ccdb19f100be93e8008802f00240038059002e00bc28287df244a07e4305402f800e016400b80a1076a181c0f28047022e171c1348dfd11361584017817f06de1cac05180bb01c60c14841402f89da0814017808501110286276800700b2011c00b901d0332171c13485a9040a00bc373808983da1dda017c83b03f23f0a003d287000e00bc0c68ee3130e058c452830b02820e743fe40858dc619bc050402f802e05ca003c141008e045c00b819f22c604f48da928725e2108c20087df001205cc0e4816301e21814003818107e20784185889b028a05442f182d70e0a1f7411a802e808f010409e8109008e080c004404782122aec0bf8105203a005c0b9814102c60e6c1858f970319010604b8108802f005c0238041012e10c40424041808e025c020801729460c0a023c0890082029c02c80f7027a46d47bd8123028205142fe81d9031a02dc3c08046814f005c21880a71e320422053c1170109022600b843128861444042d1630cba0022020c01701120104a2180850211010602080c70216005c1ac82c1121a10c441980f71ef607ec0b1874903c607cc1678009028a0384352832f04f901064198089002e03e48b18827014e1c8c02040f98112005c1ac82c1121a091c2189163049a03dc11f8163089207cc0f3813d01f2488a07bc0890211031e4a68016814f209c37787aa81133c6400bc089002e022401080a7039200240838144814f0224082901d02c6022455d817f08f2041480e81ef059a0e8404b8c4303b200240a8823728d21c0421d81f711b90226063842302124bc48da9287037603c40c18151011201647bd816303b2029c45a88cb03ce1e840b04089818e016408491b51ef64a1c0b18109018e4a1c8da842301124bc410081bb030603c402c81510846079c0f982cf07f61e840ee8161119a22dc231823526ca03dc17c922281ef078c82793dd27d9031e8da81e501f603f407b81cf038a458c94384f102ea20cc0e8822b02f20354063812d037a13d408883e9046e1b4c1ed81a911ba179c0fb859f02bd03f607d91f509e205d411580d50026002207dc0fb080a458a07dc10923ea06bc3038008810f15ac1044085906647d2010cabb01b603f40958021044e021c090825108f23d0c78c817d0312068404280fa810f03f455d822701b604ac1fb91b50206021c46d89811e323d0c07d8329034103f61138191032e07d407e88db130244dc0b893d11e3205420fac021039a05020cbd1b50391064611380fd0d9a008423c83ed157646d406d8087028207242fe841503ca)))) (q (q (ReplayFast.packedGroup 6 0x1f047ed8663005e39dc2328037000a011c08b808d10c2224c096872f014d011e0218109005e04ec73b404380863f3c004803f1faa133434785ff00023f7c96a80c90a3d010e0008fd3000e3f743e08fdb1fbe00fc7ea84830012228c93e4007800e3f3c00484f9007e3f5402180470cca4c84002872f0222024c47b4047805e00042704007807e3f54021802f1cee00047e984cd1f9a001c7ed91590ad223bc4988136800f00fc7ea80012646001c348838902b646c2003c03f1faa198c003403f805e00047e9869f0fa21f147e58fdd007e000434f8047005f00bc02d84db1faa00047e9862900963e64017805b099e3f3c26d8fd5000a00047e9807d00123ecc27c806d010a1f2c7ef8fdb0f8a3f741c3920e809700bc02d84cf1f9e136c7ea804b000a00047e9806b0f963f7c7ed87c51fba25649068fd709f21cec103405b80023f4c017805b09aa3f543e58fdb0fa23f2c0218fcd010e3d8c1a48075262e4b5c05d879280b73f340218005005e00047e98fcf09be018c08e88f5233e016c7ed87c10cb23f747ef82db1fad016e7e78001005e137c0318043000a016c7ec811d11ee224c7e6866300ce1cbc39991dd1fbe3f5c31e92ca80cf0014017810f025613fc045894080b73f3c000802f09be018c7e68043000a3f4c4be8fd700b63f6c3e787c10cb23f2c7ee88e9016a3e347d9806d0245016e000802f00b6137a031c0011fa61a1434086891fba3f647d980b51f961f3c7ed805b91463f7a017c0011fa600bc7e780f9000900be00280011fa603a40178fcd0d5e3f52021c043000203ea021c001043a3f4a01fc8851245001e3b58007234900ce019813b021100ce08b8097011a1e4c01983491ec5001e00a87948003001c7ea86a5000239dc04e8005000e3f5401f8f33024a016c0218fcf09963f3401b812b12322194046403f80c600fc7e74063800e3f540008923013e39dc002806104c6021201fc001000e39dc04e80051faa132c7e68037001213e47b99161021d00060038fd5013a134c7e7867b00c616fc01f84d91f9a00143d18ed709fe3cec4748f8d0002027c0334085830a081a031c09d00c63f3c2698e77000a001c7ea8a0d124608bc7e580851e6604940714085a66a0e141bf8427000a027c0ac8185028a1d8c3af84450ff6148441d406381de3f3400280070906009c031803f010a022e3d18ed6810b001c7ea84ff010a027c000c185000102160038fd51e7623a47c6867b013a019e7d9806d0241018e07780070906009c7ea8fcd000a03cc7998067022e018c0c2804280cf04a4084406381de001c24180270af63f340028fd501e63ccc03386ff1dae011451988f71126027408b808f012e010c0a4872f0e7613e47ef8fd7010a20dc3f98277015e035c03188150136064c0458805287503ce04e857b000e3f5433d87a31dae3cec4748f8d023903be04e84d909963f3c0038fd50b8203bc0798007013e248a079ce77000a3ccc09281090086053c39d92f31fad03be04e84d91cee132c7e78061000e3f5433d857b024623dc4498005030a05143af812b25e604c476b409d800e3f5404e8e7701de001204ec0071faa001408380fd1f9a3f3c93883811fb61efc7ee4007813a39dc26e80071f9e0014079845d1f99027604e8004818b3d840a4409d800e3f3c07f84d71f9a04ec01b80ff00c20234004886109f2224c0a4400789a2027473b80070009027607a8a0d00ea134404e80c50c3a3f7a04ec07509a2519c04e4007800e4c147e640f589a2171a054d2110151006e17e801b01ea042208cc34124ba4b948d1401b803603d647c80088037057c00d83f3063a002463082f905fa510c0a881d903be09540ec8237083a0b0c6688005026a05841298163114e4a1c89b8f6b023d006e0b983fb0012318417c82f302ce006c20f831102320ebc07a875904b2529c0fe922b29960d0402484732725006e0b382fd05f2016421181bb002e006a0b3c17304aa0024179816703ce058c32581f302ea112483581351df905d682a81351de1059e211919307f60be41888119075e1d640dd82b5291611d40244161846e04d40948253224e118a0afc00918c204f20adc5bf0af1055e1138021028a0bf40bf82c3031a00840a282f5039210540ed401f803e36c20a6c37f10de4d5401340939126043a031c0630125052624d81c6826f126c0e1412d893606fa095c49b0361048e24d848a8243126c40b411d89361212088c49b090d043e24d811c800f12d400341078966001a081c4bf000d03fe254800681fb129c00340f9894a001a079c49d000d03be2608006805f12f40034001894e0002011c3e9005d007600e802281d720c4150405780b2015a074c4b1000d03961808063060d01a641f883b0e5e01a2071c1530211034e90d8148819b02f460140bf819a02fa062c68f01ce1262049c0930be5029e10d80a68177123404b40a781a613a4003409b90c616ac2b18186802b025c00a40958cd621aa000c11d040e245400092ea80ab015459c408b876e05ec3c981f9014e031c7c1401b8036291c07240698fce014a032c3ad074a2f9a024c3410fe9011e27380bb000d00be16f88e4802306542148011003a075a013c4e3004e001a00ac7e702120054029872f005e00ee02b91f4805f1f9c029872f03f60164413816302a246d40ee8f7a802b) (q (ReplayFast.packedGroup 6 0x1c0a280210212015c01492870019001e00c801d00261f9c94380068033006400d8846803b016400ccf430009004e015813d022e00146308008800b00140b9801922c60024009860709da0d7c06f857d0a0606b200cc72f00a605fc8da810903920b4c0c6915702c5001600280290159001e0fc85c1000e007a008c0792399001e10e865e800b001c0048203225a181c02c8011006a23ac360804d035e033c1928033065a0f5c00c81e9003a18841dc80050092146428983410b7e11f43b68476800b2d2c17f814d000a06e403d80270e6e01944994005886206d406a80650f72001401740198012181c01a81af11d648a400c81b8806b002491b80b3079e06ec2028009235205742e740338c060f6c1ea8325035d004600880710e3e1aec4bf4011837206ec03783cf27fd001e003828b000e4c240044007847201640848007001200cc056801103d100ce02c80090c0e076408d817303be2d74000402f80aa422a016c00902ae3c0c55d91b501220392015cf43021100a67a19162803f1e4c063817b1f1d005600a8431003e008ca21868329b207940bf80170f3605c449c818c803f0024397801f001a00a40518021021100a6004872f003e13b421887e10bfe022407d894d22da012c0bc401f802e17fc27687e10c8a4aa200ac7e1001204f42ff8f19167e01fc8138ba103823012006c01f002a05c4004912d0282108c0dd8183001a0cdc0758151027a092c0c640159576007c0ec8059003e06340848171028202dc05c8173002a04f421181bb030600341259443005d007e0048f03106a4084006c02300560084004802b02e213b4011800d0fbe18141a881510c22108c8da81c9037a08cc8b6870501e2042c01487cd00710036015813d021205c4011842300b246d40a081c9037a0fe42fe80f1005a0764019801f001a00bc01a8981131600f442b8163034a05a4152403580b20504645818c801b0034084401f827a01640a081a307f2007c0c64033827a01640a0817322e2261c48f867f031900b605b8046805746d401580090bfe409c0178f03205a188402c818300460f3455d861125e20924363876700e6090c3da927d04ca00b426591c5016200cc5d08bb902962f3a019c61103a600cc5c6824b178d00ce588870511e6397a015c009205a00fc2ff90270c4200ac2e1802d8bfe1884019808902ca00d40bc402b9576002401f85ff204e3c0c31087e30fca002c01980770056112402786df0df200b2027c00307b60f7c0048631092249f448b895b10ea0e4c4468e7480570024781800b00060f841fe85ff204e00ac0ff827909220384052927d01060ce40d383190152376c509820f1ca500fe004842104760bb4027803f03fd013e00484ed0bfe013c21189f6809f002420f902d0bfe18840c781d50112012e2e180358bfe11d423e91c51fe618d432192f6806317fc0a9815500ee032c27694dc804b02840978030804700240a28023005e1ad4011802f004a2e7c7b88f19167900966018023028a00bc06e8be10752044c61d8009225a46d45e68c27082a013c30f402380962cf40a28009006a300c7b88b9f225a00940118c2f01da0342011c009225a2edc0a286db00462f841d1867917e500d60a2805b17e64a1c01a405b828a01648168c3b25e22e7c00485ff08361e8402d80ed0016309c6458981226e2034380862101ce49f202dc145006b40b461d8035185d012e55d814500123c0c40488390fbe46d4082805d037100d6613805904522e7a019c5ff0f320a0c2658ff2805f00bc603804b187e0fb401a842900662d0400481c103764a1c1198ba3031e30cc23791a902d2007c615403580b604545fb802f180e00cc5a08bd105a6104c0a8800900c20e8c02f8035056d017e0178c07187e0fb421d88df2272017a030c02f001205442ff86d500970544004802f180e00cc5a087df0095017e9878c2a80bb4634044922120c6206202dc02f180e00cc5a08151001206f41ed804b838201fc5d14033805e301c8da8bd1006603947a1810517ee0ee40dc90230aa900ce019802f075a301a019c15100123c0c4178c3f00662f940e68ba30bfa46d45e880db177600bc60382c7082a1944615403382a20024781882f187e46d45e8802f180e036c5dd82c7082a0ea430f8c2a805f00bc0194047846e0b2c39c4043a386453c4358154807f1ca48e3927c80674bc408a8151204200cc0c7800911f230f45e88059174640b461f85fd25e205e491085c302a200242ff84751856470c3c080b101c21ae45dd4033805e2f440a8800911f230f455d8b4105ae108c2768233204201645d185ff033a27dc0ae83d50006189405487b91be63674615844902d64f045f2402f8012054427690210bfe03b40058644804b033405e8b3105c62eaa003c007022e46d40f58b4b0a660094019400780ca0ee4099813f005e3c343d18006806f0434044927d0aca0852019c2cf178100be09c813f1d4d001e0938f58800b0ee403280be800300047e9802f1cee001c0818004800f001c0178e770002017402f8f991f6600cc03e8fca806700bc73b805f1f6601847e7869d00ba3e640008fd30f9e1f247ed91df1fb9001e0178e7700023f4c01f8fd5000e3f743e487c11f963f6c02180371f9a13340028fcf103e23f44328032806f002427c803f1faa00047e980071fba) (ReplayFast.packedGroup 4 0x104491404380361e8c04a816c804f1e6400d91c30f46009a007c001003605b401d87a309ae212a000c04700021a741bf87f7266d00060238001260a0004023869d007619840e580188003003c02480010036011c0408043238601145c280188087133c94e400f808e003c0104001808611ec0008223044a3a82024c04706fe02044af82a32319010e0218e79000208b47f440478f32027c93e404380863aac1108e9a8087087c14c402180764b94010401185860042006c5c30019010603c8e80807f08344bb8e7a807b03fc106403b80363fca01cc35b0cce009a009c92306d601e474340058026001201bc119000900d601b8004806300c4002403381120012017c0d3000900ae06c800480533c0c0024021a38a001200fc835000900763108004803717fc0024019a442001200ac02d069a0054004800d09b2134c00285ff2386050c3cc4015800a00242ff802d001a00540098042802b002400a800d000a17fc01685930f32050c0214015800a00242ff8015238613b40a1853707921e6200ac009000a17fc00991c2801b03ec00240078f320aac93e4005801a001c1dc81e7000a04248da802d008205fc0e48015059a01a48464005801a006408b80048033003401d4017818a0482009c5ff09da040442182110195003600b800c800f))) (q (ReplayFast.packedGroup 3 0xcfc98f884e800b02ac49180790e7e085a001c02924fa0064007879900860004276801b09f205b40018117005a00140158025001a00c401b80330d6602ac01f89230ee2005c03c868501ed003e3a7814680071e6400c804324fa00a4000800f0006009473a800724f5003e00d816d00a21e6400c8043000200e49978011001e3a7c73a4011a4fa00a40198019003605b40288039005e1dc41738799006a0294021800109da49ec00880c1006e097c19f843f01860ee2008c0ab007e248c00980791cfa160c0118011003e020c1dc40398f320064021927d0052000400d84730072170c73a80ab007e05bc93d803d01fa) (q (ReplayFast.packedGroup 2 0x6c8e18029001a248c0028023003e1baca0b8b4a801b09bc93c4007803600ec001868f0cc2072c00e4003a4fa000c01d897d004d000e93e87990052000400c8043001e000c9799329001a001c858927b1ce900363cc8019008600a400192f3265249f43a5800f000213b4425851d167a0014060803704c2) (ReplayFast.packedGroup 1 0x24001800100360014265801c800b002c00184ed0036007414e85c28003000c00d91c3000201d4022809909a60072000c015000e00040108e750076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36916 : (runProg 6 (evenMask 217) (s36916,get4 s36916 0) p36916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3206,Z7529,(R u1 Z3 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4095 u12 12) u76 76) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1530 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6516,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3422,(R Z7635 u104 104),(R u65 Z130 65)⟩,⟨Z1146,Z4380,Z1146,Z1146⟩,⟨(R Z1763 u106 106),Z5449,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),Z6800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3654,(R Z7806 u104 104),(R u103 Z333 103)⟩,⟨(R Z1249 u84 84),(R Z4667 u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1940,Z5723,Z1940,Z1940⟩,⟨Z2787,(R Z6974 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3873,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1393,Z4874,Z1393,Z1393⟩,⟨Z2199,Z6124,Z2199,Z2199⟩,⟨(R u60 Z2958 60),Z7243,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3263 u111 111),Z7547,(R u65 Z27 65)⟩,⟨(R u20 Z1002 20),Z4134,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1581 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6568 u64 64),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R Z7662 u104 104),(R u1 Z195 1)⟩,⟨Z1179,Z4491,Z1179,Z1179⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨(R u60 Z2639 60),Z6823,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3712,(R Z7845 u64 64),(R u16 Z358 16)⟩,⟨Z1310,Z4730,Z1310,Z1310⟩,⟨(R Z1972 u104 104),Z5775,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2823 103),(R Z7026 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z671,(R (R Z3976 u12 12) u76 76),Z671,Z671⟩,⟨(R u20 Z1418 20),(R (R Z4919 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2231,Z6240,Z2231,Z2231⟩,⟨(R u60 Z3006 60),Z7313,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3316 u124 124),(R Z7566 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4170,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1641,Z5097,Z1641,Z1641⟩,⟨(R u113 Z2514 113),Z6632,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3563,Z7712,Z269⟩,⟨Z1200,Z4546,Z1200,Z1200⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z376,Z3762,Z376,Z376⟩,⟨Z1345,(R (R Z4750 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2043,Z5960,Z2043,Z2043⟩,⟨(R Z2862 u64 64),Z7090,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4022 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1470 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6392,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3055 60),Z7496,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,Z7592,(R u1 Z92 1)⟩,⟨Z1128,Z4334,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5158 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6704,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3616,(R Z7746 u104 104),Z292⟩,⟨Z1216,(R Z4595 u106 106),Z1216,Z1216⟩,⟨(R Z1866 u104 104),Z5667,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2771,Z6952,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z4822,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6036,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2890 u104 104),Z7202,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z908,(R (R Z4063 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1497 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6456,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7512,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z7533,(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R (R Z4102 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1534 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),(R Z6532 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u20 Z153 20),Z3451,Z7639,(R u20 Z153 20)⟩,⟨Z1155,Z4407,Z1155,Z1155⟩,⟨(R Z1788 u39 39),Z5467,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6805 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,(R (R Z7811 u64 64) u104 104),(R u79 Z340 79)⟩,⟨(R Z1253 u84 84),Z4687,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1947,Z5739,Z1947,Z1947⟩,⟨Z2805,Z6978,Z2805,Z2805⟩⟩,⟨⟨(R Z536 u12 12),Z3877,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1401,Z4899,Z1401,Z1401⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨Z2965,(R Z7267 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3298,(R Z7551 u64 64),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z4143,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z7667,(R u65 Z227 65)⟩,⟨Z1183,Z4518,Z1183,Z1183⟩,⟨Z1825,Z5538,Z1825,Z1825⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6832,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u16 Z362 16),Z3719,(R Z7851 u64 64),(R u16 Z362 16)⟩,⟨Z1322,(R (R Z4736 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z1976 u104 104),Z5784,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2832 103),(R Z7035 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z715,Z3992,Z715,Z715⟩,⟨(R u60 Z1426 60),(R (R Z4954 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2240 u111 111),Z6352,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3025,Z7318,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z7572,(R u65 Z64 65)⟩,⟨Z1101,Z4182,Z1101,Z1101⟩,⟨Z1650,Z5114,Z1650,Z1650⟩,⟨(R u113 Z2518 113),Z6648,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3572,(R Z7722 u64 64),Z276⟩,⟨Z1204,Z4552,Z1204,Z1204⟩,⟨Z1843,(R Z5610 u106 106),Z1843,Z1843⟩,⟨Z2743,Z6876,Z2743,Z2743⟩⟩,⟨⟨Z391,Z3769,Z391,Z391⟩,⟨Z1349,Z4767,Z1349,Z1349⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨Z2867,(R Z7094 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4034,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u29 Z1475 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6408,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3062 60),(R Z7500 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3373,(R Z7606 u104 104),(R u1 Z102 1)⟩,⟨Z1134,Z4351,Z1134,Z1134⟩,⟨Z1733,Z5185,Z1733,Z1733⟩,⟨(R u113 Z2553 113),(R Z6723 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3632,Z7761,Z296⟩,⟨Z1221,Z4606,Z1221,Z1221⟩,⟨(R Z1870 u104 104),Z5698,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2775,Z6956,Z2775,Z2775⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1377,Z4848,Z1377,Z1377⟩,⟨Z2150,Z6064,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4071 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1502 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨(R Z3179 u64 64),Z7516,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),(R Z7539 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z994 20),(R (R Z4107 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1553,(R (R Z5017 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z6540 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z180,Z3458,(R Z7644 u104 104),Z180⟩,⟨Z1169,Z4420,Z1169,Z1169⟩,⟨(R u103 Z1797 103),Z5477,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R Z6810 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3679,Z7825,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1281 93),Z4696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,(R Z5754 u106 106),Z1956,Z1956⟩,⟨Z2815,Z6995,Z2815,Z2815⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1407,(R (R Z4909 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2217,Z6184,Z2217,Z2217⟩,⟨(R Z2994 u124 124),Z7284,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3305,Z7555,(R u1 Z36 1)⟩,⟨(R u20 Z1013 20),Z4151,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5045 u12 12) u76 76),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3536,Z7680,Z247⟩,⟨Z1190,(R Z4527 u106 106),Z1190,Z1190⟩,⟨Z1829,Z5555,Z1829,Z1829⟩,⟨(R (R Z2676 u84 84) u124 124),Z6841,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z366,Z3729,Z366,Z366⟩,⟨Z1330,(R (R Z4740 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u103 Z2022 103),Z5809,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z7082,Z2841,Z2841⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4002,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4959 u12 12) u76 76) u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2245 60),Z6368,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3043,Z7390,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R Z7577 u64 64),(R u65 Z68 65)⟩,⟨Z1114,Z4187,Z1114,Z1114⟩,⟨(R Z1657 u80 80),Z5134,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z284,Z3579,(R Z7732 u64 64),Z284⟩,⟨(R u20 Z1208 20),(R Z4564 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1852,(R Z5633 u106 106),Z1852,Z1852⟩,⟨Z2754,Z6905,Z2754,Z2754⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3813,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1355,Z4803,Z1355,Z1355⟩,⟨(R Z2051 u39 39),Z6004,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2873,Z7107,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4044,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z6424,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),(R Z7504 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7616,(R u65 Z116 65)⟩,⟨Z1138,Z4362,Z1138,Z1138⟩,⟨Z1737,Z5427,Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6766,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3639,(R Z7770 u104 104),Z300⟩,⟨Z1231,Z4616,Z1231,Z1231⟩,⟨(R u109 Z1906 109),Z5711,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6960,Z2779,Z2779⟩⟩,⟨⟨(R Z483 u12 12),Z3858,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1383,Z4855,Z1383,Z1383⟩,⟨Z2157,Z6080,Z2157,Z2157⟩,⟨(R u113 Z2933 113),Z7220,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,(R (R Z4079 u12 12) u76 76),Z936,Z936⟩,⟨(R u29 Z1506 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6484,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,(R Z7521 u64 64),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3258 u111 111),(R Z7543 u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),(R (R Z4118 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1564 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),Z6556,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3495,Z7654,(R (R Z191 u76 76) u84 84)⟩,⟨Z1173,Z4447,Z1173,Z1173⟩,⟨Z1815,Z5516,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6817 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z3696,(R Z7832 u64 64),Z354⟩,⟨(R u93 Z1293 93),Z4714,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R Z5769 u106 106),Z1968,Z1968⟩,⟨(R u103 Z2819 103),(R Z7013 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u79 Z557 79),Z3885,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1413,Z1413⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨(R (R Z2998 u106 106) u124 124),Z7308,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3312 u124 124),(R Z7560 u64 64),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z4156,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u16 Z1623 16),(R (R Z5050 u12 12) u76 76),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2510 113),(R Z6616 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,Z3542,(R Z7687 u64 64),Z262⟩,⟨Z1196,Z4535,Z1196,Z1196⟩,⟨Z1833,Z5576,Z1833,Z1833⟩,⟨(R (R Z2680 u84 84) u124 124),Z6850,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3756,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1337,(R (R Z4745 u12 12) u76 76),Z1337,Z1337⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5845 u106 106),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2850,Z7086,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4011,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4964 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2256 60),Z6376,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3048 u124 124),Z7492,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7582,Z88⟩,⟨Z1122,Z4318,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5143,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6684,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z288,Z3596,Z7739,Z288⟩,⟨(R u20 Z1212 20),Z4583,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨Z2763,Z6948,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z3822,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z4811,Z1359,Z1359⟩,⟨(R Z2055 u39 39),Z6020,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2881,(R Z7120 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4050 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6440,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7508,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R Z7626 u64 64),(R u65 Z126 65)⟩,⟨Z1142,Z4368,Z1142,Z1142⟩,⟨(R Z1759 u106 106),Z5438,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),Z6795,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3647,(R Z7797 u104 104),(R (R Z325 u15 15) u39 39)⟩,⟨Z1242,(R Z4650 u106 106),Z1242,Z1242⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨Z2783,Z6965,Z2783,Z2783⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3863,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,Z4864,Z1389,Z1389⟩,⟨Z2162,Z6096,Z2162,Z2162⟩,⟨Z2946,Z7231,Z2946,Z2946⟩⟩,⟨⟨Z962,(R (R Z4086 u12 12) u76 76),Z962,Z962⟩,⟨(R u29 Z1510 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6500,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,Z7525,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3207,(R Z7530 u64 64),(R u1 Z4 1)⟩,⟨(R Z985 u84 84),(R (R Z4098 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6520,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z139,Z3424,Z7636,Z139⟩,⟨Z1147,Z4383,Z1147,Z1147⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6802,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3656,(R (R Z7807 u64 64) u104 104),(R u79 Z334 79)⟩,⟨(R Z1250 u84 84),(R Z4670 u106 106),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1943,(R Z5732 u106 106),Z1943,Z1943⟩,⟨Z2791,Z6975,Z2791,Z2791⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1394,Z4875,Z1394,Z1394⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨(R u60 Z2959 60),Z7245,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3292,Z7548,(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),Z4135,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6572 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z206 1),Z3512,(R Z7664 u104 104),(R u1 Z206 1)⟩,⟨Z1180,Z4507,Z1180,Z1180⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u60 Z2645 60),Z6826,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z359,Z3715,Z7846,Z359⟩,⟨Z1311,Z4731,Z1311,Z1311⟩,⟨(R Z1973 u104 104),Z5778,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2827 103),Z7028,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z682 16),Z3979,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u60 Z1420 60),(R (R Z4920 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6248,Z2235,Z2235⟩,⟨(R u60 Z3007 60),Z7314,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,Z7567,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4174,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1643,Z5100,Z1643,Z1643⟩,⟨(R u113 Z2515 113),Z6636,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3564,Z7715,Z270⟩,⟨Z1201,Z4547,Z1201,Z1201⟩,⟨Z1838,(R Z5601 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨Z1346,Z4756,Z1346,Z1346⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R Z2864 u64 64),Z7091,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4023 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1471 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6396,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3056 60),Z7497,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3355,(R Z7597 u104 104),(R u1 Z99 1)⟩,⟨Z1131,Z4336,Z1131,Z1131⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3617,(R (R Z7747 u64 64) u104 104),Z293⟩,⟨Z1217,Z4599,Z1217,Z1217⟩,⟨(R Z1867 u104 104),Z5671,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,Z6953,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z4831 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6048,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2891 u104 104),Z7203,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z926,(R (R Z4066 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4989 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2323 109),Z6460,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7513,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3232 u64 64),Z7536,(R u1 Z13 1)⟩,⟨(R u20 Z991 20),(R (R Z4103 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1535 93),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2381 u106 106),Z6533,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨(R u20 Z160 20),Z3452,Z7641,(R u20 Z160 20)⟩,⟨Z1158,Z4414,Z1158,Z1158⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6806,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3674,(R Z7813 u104 104),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1255 29),Z4690,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨(R Z2808 u39 39),(R Z6981 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3878,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1402,(R (R Z4906 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2213,Z6152,Z2213,Z2213⟩,⟨Z2979,(R Z7270 u104 104),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3299,Z7552,(R u65 Z32 65)⟩,⟨(R u20 Z1007 20),Z4146,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u93 Z1592 93),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6588,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z7669,(R u65 Z232 65)⟩,⟨Z1184,Z4519,Z1184,Z1184⟩,⟨Z1826,(R Z5544 u106 106),Z1826,Z1826⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨Z363,Z3722,Z363,Z363⟩,⟨Z1323,(R (R Z4737 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u103 Z2015 103),(R Z5798 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2833 103),(R Z7036 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z3994,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z4955 u12 12) u76 76),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2241 u111 111),Z6356,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3037,(R Z7319 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,Z7573,(R u65 Z65 65)⟩,⟨Z1107,Z4183,Z1107,Z1107⟩,⟨(R Z1653 u80 80),Z5116,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),(R Z6652 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3575,Z7724,Z277⟩,⟨Z1205,Z4553,Z1205,Z1205⟩,⟨Z1846,Z5620,Z1846,Z1846⟩,⟨Z2748,Z6887,Z2748,Z2748⟩⟩,⟨⟨(R Z400 u80 80),Z3773,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1352,Z4799,Z1352,Z1352⟩,⟨Z2048,Z5992,Z2048,Z2048⟩,⟨Z2868,(R Z7099 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4036,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u29 Z1477 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6412,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3066 60),Z7501,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3375,(R (R Z7611 u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z1135,Z4352,Z1135,Z1135⟩,⟨Z1734,Z5188,Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6724,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z297,Z3633,(R Z7767 u64 64),Z297⟩,⟨Z1225,Z4608,Z1225,Z1225⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨Z2776,Z6957,Z2776,Z2776⟩⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,⟨Z1380,Z4849,Z1380,Z1380⟩,⟨Z2151,Z6068,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7209,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4074 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6473,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3180 u64 64),Z7517,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,(R Z7540 u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z995 20),(R (R Z4108 u12 12) u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1554 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6544,Z2435,Z2435⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3471,Z7645,(R (R Z188 u76 76) u84 84)⟩,⟨Z1170,Z4431,Z1170,Z1170⟩,⟨(R u103 Z1798 103),Z5480,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6811,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3689,(R Z7826 u64 64),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),Z4702,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5757,Z1957,Z1957⟩,⟨(R u103 Z2816 103),Z6999,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,⟨Z1408,(R (R Z4910 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2218,Z6188,Z2218,Z2218⟩,⟨(R (R Z2995 u106 106) u124 124),Z7285,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3306,(R Z7556 u64 64),(R u1 Z37 1)⟩,⟨(R u20 Z1015 20),Z4152,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1606,(R (R Z5046 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6604 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3538,(R Z7681 u64 64),Z255⟩,⟨Z1192,Z4531,Z1192,Z1192⟩,⟨Z1830,Z5558,Z1830,Z1830⟩,⟨(R Z2677 u84 84),Z6842,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z367 16),Z3733,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1331,(R (R Z4741 u12 12) u76 76),Z1331,Z1331⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5812,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2843,Z7083,Z2843,Z2843⟩⟩,⟨⟨(R Z722 u77 77),Z4006,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z4960 u12 12) u76 76),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),(R Z6369 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3044,Z7489,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z7578,(R u65 Z69 65)⟩,⟨Z1116,Z4188,Z1116,Z1116⟩,⟨(R Z1658 u80 80),Z5138,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3589,(R Z7733 u104 104),Z285⟩,⟨Z1209,Z4566,Z1209,Z1209⟩,⟨Z1853,(R Z5637 u106 106),Z1853,Z1853⟩,⟨Z2755,Z6914,Z2755,Z2755⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3816,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1356,Z4804,Z1356,Z1356⟩,⟨(R Z2052 u39 39),Z6008,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2875,(R Z7110 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6428,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7505,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,(R Z7617 u64 64),(R u65 Z117 65)⟩,⟨Z1139,Z4363,Z1139,Z1139⟩,⟨Z1750,Z5432,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6770,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3642,(R (R Z7775 u64 64) u104 104),(R Z321 u15 15)⟩,⟨Z1236,Z4618,Z1236,Z1236⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5712,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,Z6961,Z2780,Z2780⟩⟩,⟨⟨Z491,Z3859,Z491,Z491⟩,⟨Z1384,Z4857,Z1384,Z1384⟩,⟨Z2158,Z6084,Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z7221,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4080 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1507 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6488,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,Z7522,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3259,(R Z7544 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),(R (R Z4119 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u29 Z1566 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u64 64),Z6560,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3500,(R Z7659 u64 64),(R (R Z192 u76 76) u84 84)⟩,⟨Z1174,Z4450,Z1174,Z1174⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6818,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3707,Z7835,(R u16 Z355 16)⟩,⟨Z1304,Z4715,Z1304,Z1304⟩,⟨Z1969,(R Z5770 u106 106),Z1969,Z1969⟩,⟨Z2820,(R Z7014 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z558,Z3886,Z558,Z558⟩,⟨Z1414,(R (R Z4915 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨Z2999,Z7309,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3313 u124 124),(R Z7563 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z4163 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1628 u64 64),(R (R Z5052 u12 12) u76 76),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),(R Z6620 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3543,(R Z7706 u104 104),Z263⟩,⟨Z1197,Z4536,Z1197,Z1197⟩,⟨Z1834,Z5577,Z1834,Z1834⟩,⟨Z2681,(R Z6856 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z371 16),Z3758,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1342,(R (R Z4746 u12 12) u76 76),Z1342,Z1342⟩,⟨(R (R u103 Z2029 103) u111 111),Z5859,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2852,(R Z7087 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4012,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4965 u12 12) u76 76),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z6380,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3049 u124 124),(R Z7493 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z7583,(R u1 Z89 1)⟩,⟨Z1124,Z4322,Z1124,Z1124⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6688 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3613,(R Z7741 u104 104),Z289⟩,⟨(R u20 Z1213 20),Z4584,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨Z2764,Z6949,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z420 1),Z3823,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,Z4815,Z1360,Z1360⟩,⟨Z2056,Z6024,Z2056,Z2056⟩,⟨Z2884,Z7154,Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4051 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7509,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R Z7629 u64 64),(R u65 Z127 65)⟩,⟨Z1143,Z4370,Z1143,Z1143⟩,⟨(R Z1760 u106 106),Z5439,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),Z6797,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3649,(R Z7798 u104 104),(R u79 Z328 79)⟩,⟨Z1243,(R Z4651 u106 106),Z1243,Z1243⟩,⟨Z1930,(R Z5718 u106 106),Z1930,Z1930⟩,⟨Z2784,Z6966,Z2784,Z2784⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3864,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1390,Z4870,Z1390,Z1390⟩,⟨Z2189,(R Z6100 u64 64),Z2189,Z2189⟩,⟨(R u60 Z2947 60),Z7232,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z979,(R (R Z4087 u12 12) u76 76),Z979,Z979⟩,⟨(R u93 Z1527 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R Z6504 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3199,Z7526,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3208,(R Z7531 u104 104),(R u1 Z5 1)⟩,⟨(R Z986 u84 84),(R (R Z4099 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z141,Z3425,Z7637,Z141⟩,⟨Z1148,Z4386,Z1148,Z1148⟩,⟨(R Z1786 u39 39),Z5460,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6803,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3658,(R Z7809 u104 104),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1251,Z4675,Z1251,Z1251⟩,⟨Z1945,(R Z5736 u106 106),Z1945,Z1945⟩,⟨Z2796,Z6976,Z2796,Z2796⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3875,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1395,Z4889,Z1395,Z1395⟩,⟨Z2210,(R Z6140 u104 104),Z2210,Z2210⟩,⟨(R u60 Z2962 60),Z7251,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3293,Z7549,(R u65 Z29 65)⟩,⟨(R u20 Z1004 20),Z4136,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1583 93),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6573,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3514,(R Z7665 u104 104),(R u65 Z221 65)⟩,⟨Z1181,Z4510,Z1181,Z1181⟩,⟨Z1823,Z5536,Z1823,Z1823⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6828 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z360,Z3716,(R Z7847 u64 64),Z360⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨(R Z1974 u104 104),Z5781,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),Z7029,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z696,Z3980,Z696,Z696⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z4952 u12 12) u76 76),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R Z2236 u111 111),Z6272,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z3009 60),Z7316,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R Z7570 u104 104),(R u65 Z62 65)⟩,⟨Z1091,Z4175,Z1091,Z1091⟩,⟨Z1645,Z5104,Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z273,Z3566,Z7716,Z273⟩,⟨(R u20 Z1202 20),Z4548,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1839,Z5603,Z1839,Z1839⟩,⟨Z2731,(R Z6868 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z382,Z3765,Z382,Z382⟩,⟨Z1347,Z4758,Z1347,Z1347⟩,⟨Z2045,Z5980,Z2045,Z2045⟩,⟨(R Z2865 u64 64),Z7092,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4024 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1473 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6400 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),Z7498,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7599,(R u1 Z100 1)⟩,⟨Z1132,Z4347,Z1132,Z1132⟩,⟨Z1712,Z5179,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z294,Z3619,Z7748,Z294⟩,⟨(R u20 Z1218 20),Z4603,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1868,Z5678,Z1868,Z1868⟩,⟨Z2773,Z6954,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z3828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z4840,Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z6052,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2892 u104 104),Z7206,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z927,(R (R Z4067 u12 12) u76 76),Z927,Z927⟩,⟨Z1500,(R (R Z4990 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z6464 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7514 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3233 u64 64),Z7537,(R u1 Z15 1)⟩,⟨(R u20 Z992 20),(R (R Z4104 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1536 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),Z6536,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3455,(R Z7642 u64 64),(R Z163 u12 12)⟩,⟨Z1161,Z4415,Z1161,Z1161⟩,⟨(R Z1791 u39 39),(R Z5474 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6807,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3675,(R (R Z7816 u64 64) u104 104),(R u103 Z342 103)⟩,⟨(R u29 Z1266 29),Z4691,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1949,Z5745,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R Z6984 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z538 u15 15),Z3879,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1404,(R (R Z4907 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨Z2990,Z7272,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3300,Z7553,(R u65 Z34 65)⟩,⟨(R u20 Z1008 20),Z4147,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5042 u12 12) u76 76),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2495 49),Z6592,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,(R Z7672 u64 64),(R u65 Z233 65)⟩,⟨Z1186,Z4520,Z1186,Z1186⟩,⟨Z1827,(R Z5552 u106 106),Z1827,Z1827⟩,⟨Z2666,Z6839,Z2666,Z2666⟩⟩,⟨⟨(R u16 Z364 16),Z3724,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,(R (R Z4738 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u103 Z2016 103),(R Z5800 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2835,Z7039,Z2835,Z2835⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z3996,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z4956 u12 12) u76 76),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨Z3038,Z7323,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7575,(R u65 Z66 65)⟩,⟨Z1108,Z4184,Z1108,Z1108⟩,⟨(R Z1655 u80 80),Z5127,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6656,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3577,Z7725,Z281⟩,⟨(R u20 Z1206 20),Z4556,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1847,Z5621,Z1847,Z1847⟩,⟨Z2749,Z6894,Z2749,Z2749⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3774,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1353,Z4800,Z1353,Z1353⟩,⟨Z2049,Z5996,Z2049,Z2049⟩,⟨Z2870,Z7100,Z2870,Z2870⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4042,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u29 Z1483 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6416,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3067 60),Z7502,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3376,Z7612,(R u1 Z104 1)⟩,⟨Z1136,Z4354,Z1136,Z1136⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6737,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3635,(R Z7768 u64 64),Z298⟩,⟨Z1229,Z4614,Z1229,Z1229⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5708,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,(R Z6958 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z480 u12 12),Z3854,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1381,Z4850,Z1381,Z1381⟩,⟨Z2152,(R Z6072 u104 104),Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z7210,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4075 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1504 29),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6476,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),Z7519,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3242,(R Z7541 u104 104),(R u65 Z21 65)⟩,⟨(R u20 Z996 20),(R (R Z4114 u12 12) u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1555 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2442 16),Z6548,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z189 u76 76),Z3472,(R Z7651 u64 64),(R Z189 u76 76)⟩,⟨Z1171,Z4434,Z1171,Z1171⟩,⟨(R u103 Z1808 103),Z5499,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3690,(R Z7829 u64 64),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1287 93),Z4704,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨Z2817,(R Z7010 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u79 Z555 79),Z3883,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,(R (R Z4911 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2219,(R Z6204 u104 104),Z2219,Z2219⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7289 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3310,Z7558,(R u1 Z38 1)⟩,⟨Z1042,Z4154,Z1042,Z1042⟩,⟨(R u16 Z1612 16),(R (R Z5047 u12 12) u76 76),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2508 113),(R Z6608 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3539,(R Z7684 u64 64),Z256⟩,⟨Z1193,Z4533,Z1193,Z1193⟩,⟨Z1831,(R Z5568 u106 106),Z1831,Z1831⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6848 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3735,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1335,(R (R Z4742 u12 12) u76 76),Z1335,Z1335⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5839 u106 106),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2844,Z7084,Z2844,Z2844⟩⟩,⟨⟨(R u79 Z767 79),Z4008,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4961 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2253,(R Z6371 u104 104),Z2253,Z2253⟩,⟨(R Z3046 u124 124),Z7490,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R Z7580 u104 104),(R u65 Z70 65)⟩,⟨Z1117,Z4314,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6672 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z3591,Z7734,Z286⟩,⟨Z1210,Z4575,Z1210,Z1210⟩,⟨Z1854,Z5645,Z1854,Z1854⟩,⟨Z2757,Z6946,Z2757,Z2757⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3820,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1357,Z4808,Z1357,Z1357⟩,⟨(R Z2053 u39 39),Z6012,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2877,Z7111,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4047,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),Z6432,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7506,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,(R Z7622 u64 64),(R u65 Z118 65)⟩,⟨Z1140,Z4364,Z1140,Z1140⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨Z2575,Z6793,Z2575,Z2575⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3644,Z7776,(R (R Z322 u15 15) u39 39)⟩,⟨Z1237,Z4619,Z1237,Z1237⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5713,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R Z6963 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z502,Z3860,Z502,Z502⟩,⟨Z1385,Z4859,Z1385,Z1385⟩,⟨Z2159,Z6088,Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z7229,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z953,(R (R Z4083 u12 12) u76 76),Z953,Z953⟩,⟨(R u29 Z1508 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),(R Z6492 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3196,(R Z7523 u104 104),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3260 u111 111),(R (R Z7545 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),Z4130,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u29 Z1568 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2473,Z6564,Z2473,Z2473⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3501,(R Z7660 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1175,Z4462,Z1175,Z1175⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z6821 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3708,(R Z7836 u64 64),Z356⟩,⟨Z1307,Z4716,Z1307,Z1307⟩,⟨Z1970,(R Z5772 u106 106),Z1970,Z1970⟩,⟨(R u103 Z2821 103),(R (R Z7015 u64 64) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3974 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1415 20),(R (R Z4916 u12 12) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,Z6228,Z2229,Z2229⟩,⟨(R u60 Z3002 60),Z7310,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3314,Z7564,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z4164 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1637,(R (R Z5053 u12 12) u76 76),Z1637,Z1637⟩,⟨(R u113 Z2512 113),(R Z6624 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3547,(R Z7708 u104 104),Z267⟩,⟨Z1198,Z4538,Z1198,Z1198⟩,⟨Z1835,Z5580,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z6857 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z3759,Z372,Z372⟩,⟨Z1343,(R (R Z4747 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2041,Z5864,Z2041,Z2041⟩,⟨Z2856,Z7088,Z2856,Z2856⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4014,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1468 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2264 u12 12),Z6384,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3050 u124 124),Z7494,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,Z7585,(R u1 Z90 1)⟩,⟨Z1125,Z4326,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6692,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3614,(R Z7742 u104 104),Z290⟩,⟨(R u20 Z1214 20),Z4588,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1864,Z5658,Z1864,Z1864⟩,⟨Z2768,Z6950,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3824,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z4817,Z1362,Z1362⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨(R Z2887 u104 104),(R Z7157 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z883,(R (R Z4052 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1493 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z6448 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7510,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R Z7631 u64 64),(R u65 Z128 65)⟩,⟨Z1144,Z4374,Z1144,Z1144⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z6798 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3651,(R (R Z7802 u64 64) u104 104),(R u103 Z330 103)⟩,⟨Z1247,(R Z4655 u106 106),Z1247,Z1247⟩,⟨Z1936,Z5720,Z1936,Z1936⟩,⟨Z2785,(R Z6970 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3866,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1391,Z4871,Z1391,Z1391⟩,⟨Z2197,Z6116,Z2197,Z2197⟩,⟨Z2953,Z7236,Z2953,Z2953⟩⟩,⟨⟨Z980,(R (R Z4088 u12 12) u76 76),Z980,Z980⟩,⟨(R u93 Z1528 93),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6508,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,Z7527,Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3209,Z7532,(R u1 Z10 1)⟩,⟨Z988,(R (R Z4100 u12 12) u76 76),Z988,Z988⟩,⟨(R u93 Z1533 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u20 Z147 20),Z3427,Z7638,(R u20 Z147 20)⟩,⟨Z1154,Z4406,Z1154,Z1154⟩,⟨(R Z1787 u39 39),Z5464,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6804,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3671,(R Z7810 u104 104),(R u103 Z336 103)⟩,⟨(R Z1252 u84 84),Z4679,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1946,Z5738,Z1946,Z1946⟩,⟨Z2802,Z6977,Z2802,Z2802⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3876,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1396,Z4897,Z1396,Z1396⟩,⟨Z2211,Z6144,Z2211,Z2211⟩,⟨Z2964,(R Z7266 u104 104),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3294,Z7550,(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),Z4138,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1590 93),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6580,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z226 65),Z3527,(R (R Z7666 u64 64) u104 104),(R u65 Z226 65)⟩,⟨Z1182,Z4515,Z1182,Z1182⟩,⟨Z1824,Z5537,Z1824,Z1824⟩,⟨(R u20 Z2647 20),(R Z6831 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 Z361 16),Z3718,(R Z7848 u64 64),(R u16 Z361 16)⟩,⟨Z1321,(R (R Z4733 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R Z7030 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z714,Z3990,Z714,Z714⟩,⟨(R u20 Z1424 20),(R (R Z4953 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2237 u111 111),(R Z6292 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3018,Z7317,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z7571,(R u65 Z63 65)⟩,⟨Z1095,Z4176,Z1095,Z1095⟩,⟨Z1647,Z5109,Z1647,Z1647⟩,⟨(R u113 Z2517 113),Z6644,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3568,(R Z7717 u64 64),Z275⟩,⟨Z1203,Z4550,Z1203,Z1203⟩,⟨Z1841,Z5606,Z1841,Z1841⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z385,Z3767,Z385,Z385⟩,⟨Z1348,Z4759,Z1348,Z1348⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R Z2866 u64 64),Z7093,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4030,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6404,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3061 60),Z7499,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R Z7605 u104 104),(R u1 Z101 1)⟩,⟨Z1133,Z4350,Z1133,Z1133⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6719,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z295,Z3620,Z7754,Z295⟩,⟨(R u20 Z1220 20),Z4604,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z1869 u104 104),Z5694,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2774,Z6955,Z2774,Z2774⟩⟩,⟨⟨(R Z455 u77 77),Z3829,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1375,Z4844,Z1375,Z1375⟩,⟨(R Z2133 u106 106),Z6056,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2893,(R Z7207 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4070 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1501 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6468,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3158,Z7515,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),(R Z7538 u64 64),(R u1 Z18 1)⟩,⟨(R u20 Z993 20),(R (R Z4106 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1552,(R (R Z5016 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u45 Z2385 45),(R Z6537 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z174,Z3456,Z7643,Z174⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨(R u103 Z1796 103),Z5476,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6809,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3677,(R Z7822 u64 64),(R u79 Z343 79)⟩,⟨(R u29 Z1267 29),Z4695,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1950,Z5746,Z1950,Z1950⟩,⟨(R Z2811 u39 39),(R Z6991 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,(R (R Z4908 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2215,(R Z6168 u64 64),Z2215,Z2215⟩,⟨(R (R Z2993 u106 106) u124 124),Z7275,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3304,Z7554,Z35⟩,⟨(R u20 Z1009 20),Z4148,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u93 Z1594 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6596,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3534,(R Z7677 u64 64),(R Z244 u77 77)⟩,⟨Z1187,(R Z4526 u106 106),Z1187,Z1187⟩,⟨Z1828,Z5554,Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z6840 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z365,Z3726,Z365,Z365⟩,⟨Z1329,(R (R Z4739 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u103 Z2019 103),Z5807,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,Z7054,Z2840,Z2840⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z3998,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1440,(R (R Z4957 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2243,Z6364,Z2243,Z2243⟩,⟨Z3042,(R Z7342 u64 64),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,Z7576,(R u65 Z67 65)⟩,⟨Z1111,Z4186,Z1111,Z1111⟩,⟨(R Z1656 u80 80),Z5133,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,Z6660,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3578,Z7728,Z282⟩,⟨(R u20 Z1207 20),(R Z4562 u106 106),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1848,Z5623,Z1848,Z1848⟩,⟨Z2750,Z6903,Z2750,Z2750⟩⟩,⟨⟨(R Z402 u104 104),Z3811,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1354,Z4802,Z1354,Z1354⟩,⟨Z2050,(R Z6000 u104 104),Z2050,Z2050⟩,⟨Z2871,Z7105,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4043,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u93 Z1484 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R Z6420 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3068 60),Z7503,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,Z7614,(R u65 Z115 65)⟩,⟨Z1137,Z4356,Z1137,Z1137⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6741,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z299,Z3637,(R Z7769 u104 104),Z299⟩,⟨Z1230,Z4615,Z1230,Z1230⟩,⟨(R u109 Z1905 109),(R Z5710 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6959,Z2778,Z2778⟩⟩,⟨⟨(R Z481 u12 12),Z3856,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,Z4854,Z1382,Z1382⟩,⟨Z2156,Z6076,Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z7213,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z934,(R (R Z4078 u12 12) u76 76),Z934,Z934⟩,⟨(R u29 Z1505 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6480,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),Z7520,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R Z7542 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),(R (R Z4115 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1557 29),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2444 16),Z6552,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R Z190 u84 84),Z3488,Z7653,(R Z190 u84 84)⟩,⟨Z1172,(R Z4442 u106 106),Z1172,Z1172⟩,⟨(R u103 Z1809 103),Z5501,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6815,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3691,(R Z7831 u64 64),Z353⟩,⟨(R u93 Z1292 93),Z4707,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,(R Z5768 u106 106),Z1967,Z1967⟩,⟨Z2818,(R Z7011 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u79 Z556 79),Z3884,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R (R Z4912 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨(R Z2997 u106 106),Z7307,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3311 u124 124),Z7559,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4155,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1618 16),(R (R Z5049 u12 12) u76 76),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2509 113),(R Z6612 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3540,(R Z7686 u64 64),Z261⟩,⟨Z1195,Z4534,Z1195,Z1195⟩,⟨Z1832,Z5573,Z1832,Z1832⟩,⟨(R (R Z2679 u84 84) u124 124),Z6849,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z369,Z3737,Z369,Z369⟩,⟨Z1336,(R (R (R Z4744 u12 12) u76 76) u106 106),Z1336,Z1336⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5843 u106 106),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2846,Z7085,Z2846,Z2846⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4009,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4962 u12 12) u76 76),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R Z6372 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3047 u124 124),Z7491,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,Z7581,(R u65 Z71 65)⟩,⟨Z1119,Z4315,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5142,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,Z3594,Z7735,Z287⟩,⟨Z1211,Z4576,Z1211,Z1211⟩,⟨Z1858,Z5646,Z1858,Z1858⟩,⟨Z2762,Z6947,Z2762,Z2762⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1358,Z4809,Z1358,Z1358⟩,⟨(R Z2054 u39 39),Z6016,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2879,(R Z7117 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4048,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6436,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7507,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3386,Z7625,(R u65 Z125 65)⟩,⟨Z1141,Z4366,Z1141,Z1141⟩,⟨Z1754,(R Z5436 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6794,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3645,Z7789,(R Z323 u39 39)⟩,⟨Z1241,Z4620,Z1241,Z1241⟩,⟨(R u109 Z1917 109),Z5715,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z6964,Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),Z3861,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R Z4861 u106 106),Z1388,Z1388⟩,⟨Z2160,Z6092,Z2160,Z2160⟩,⟨Z2942,(R Z7230 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z954,(R (R Z4084 u12 12) u76 76),Z954,Z954⟩,⟨(R u29 Z1509 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6496,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3197,Z7524,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3261 u111 111),Z7546,(R u65 Z26 65)⟩,⟨(R u20 Z1001 20),Z4132,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1580 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6565 u64 64),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z194,Z3505,(R Z7661 u104 104),Z194⟩,⟨Z1177,Z4470,Z1177,Z1177⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨Z2628,Z6822,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3710,Z7844,Z357⟩,⟨Z1309,Z4719,Z1309,Z1309⟩,⟨(R Z1971 u104 104),Z5774,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2822,Z7022,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3975 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1417 60),(R (R Z4917 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,(R Z6232 u64 64),Z2230,Z2230⟩,⟨(R u60 Z3005 60),(R Z7312 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3315 u124 124),(R Z7565 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4167,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1639,(R (R Z5056 u12 12) u76 76),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3550,(R Z7710 u104 104),Z268⟩,⟨Z1199,Z4539,Z1199,Z1199⟩,⟨Z1836,(R Z5591 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6860 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3760,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1344,(R (R Z4749 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨Z2859,Z7089,Z2859,Z2859⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4016,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1469 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z6388,Z2273,Z2273⟩,⟨(R u60 Z3054 60),Z7495,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R Z7589 u104 104),(R u1 Z91 1)⟩,⟨Z1127,Z4328,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5153,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3615,(R Z7743 u104 104),Z291⟩,⟨Z1215,(R Z4593 u106 106),Z1215,Z1215⟩,⟨(R Z1865 u104 104),Z5666,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,(R Z6951 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z3825,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z4821,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6032,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u104 104),Z7165,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4062 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1495 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6452,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7511 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,Z7633,(R u65 Z129 65)⟩,⟨Z1145,Z4378,Z1145,Z1145⟩,⟨(R Z1762 u106 106),Z5445,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),Z6799,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3653,(R Z7803 u104 104),(R u79 Z331 79)⟩,⟨(R Z1248 u84 84),(R Z4659 u106 106),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨Z2786,Z6972,Z2786,Z2786⟩⟩,⟨⟨(R Z510 u106 106),Z3868,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1392,Z4872,Z1392,Z1392⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u60 Z2957 60),(R Z7237 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4094 u12 12) u76 76) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1529 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6512,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3205,Z7528,Z3205,Z3205⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36916 ok36916)
