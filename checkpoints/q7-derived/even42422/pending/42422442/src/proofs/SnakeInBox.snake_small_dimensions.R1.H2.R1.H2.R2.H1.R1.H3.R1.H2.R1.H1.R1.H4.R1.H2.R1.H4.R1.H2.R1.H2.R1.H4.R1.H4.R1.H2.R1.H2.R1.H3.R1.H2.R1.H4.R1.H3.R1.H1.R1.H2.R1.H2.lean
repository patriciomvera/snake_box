import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s22465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833289694380084) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 1130537656821645332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 186924762046484) (lf 9076861015148939018260) (lf 186924762046484) (lf 186924762046484)) (lf 1720444884563640382)) (node (node (lf 9731907719) (lf 900825483422728222) (lf 9731907719) (lf 9731907719)) (node (lf 106115288719541) (lf 1130537659237564472) (lf 106115288719541) (lf 106115288719541)) (node (lf 794655) (lf 1153029269094957112) (lf 794655) (lf 794655)) (lf 3227973)) (node (node (lf 14295408787) (lf 8264961099116549947444) (lf 14295408787) (lf 14295408787)) (node (lf 17248559289) (lf 1071986464089030764) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1153049061915164752) (lf 16577798375) (lf 16577798375)) (lf 123158389719136)) (node (node (lf 810742502000967812) (lf 1107970729612066824) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668906181) (lf 1098997065461956616) (lf 128107668906181) (lf 128107668906181)) (lf 140753327947984) (lf 918844288233209928))) (node (node (node (lf 1597579) (lf 1008916277358231624) (lf 1597579) (lf 1597579)) (node (lf 64325255864341) (lf 882795697320525860) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 972868789983297572) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 1155085) (lf 123151745400862) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 1130537660042870852) (lf 2056383) (lf 2056383)) (node (lf 17248821457) (lf 1153049060304551992) (lf 17248821457) (lf 17248821457)) (lf 3424599)) (node (node (lf 14429905047) (lf 8265105220901695832128) (lf 14429905047) (lf 14429905047)) (node (lf 125908377215173) (lf 7231754255613330292744) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 9076861061328427384936) (lf 15906726091) (lf 15906726091)) (lf 1144021518205829148)) (node (node (lf 2617548809) (lf 891797947766325260) (lf 2617548809) (lf 2617548809)) (node (lf 1053954476615417994) (lf 9002749775282748817420) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104664576181) (lf 1135023667417153620))) (node (node (node (lf 13221568645) (lf 1008892084880654364) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1130511269750145062) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 9003056033251550101540) (lf 14564384981) (lf 14564384981)) (lf 3326223)) (node (node (lf 7527046286980976582788) (lf 8264952087519248678956) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094009373) (lf 140750777180230) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 1044953873959944260) (lf 1990891) (lf 1990891)) (lf 3359091)) (node (node (lf 1777801) (lf 9371954912317672259668) (lf 1777801) (lf 1777801)) (node (lf 98531217821735768159698950) (lf 9002749773083725561864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906480301) (lf 810742501865848876)) (node (node (lf 860169) (lf 747682759824424974) (lf 860169) (lf 860169)) (node (lf 8707800064226900869260) (lf 1153049057351761932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826975260759) (lf 95667175669790))) (node (node (node (lf 2617434119) (lf 94563234840606) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925158) (lf 140748629696550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1153035864956862502) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 9731956873) (lf 819750794927980590) (lf 9731956873) (lf 9731956873)) (node (lf 8523358271) (lf 138004280311912) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1153035867104346182) (lf 16443613413) (lf 16443613413)) (lf 9664225310)) (node (node (lf 1843357) (lf 882790748243132424) (lf 1843357) (lf 1843357)) (node (lf 57729796874309) (lf 8560172030501967134728) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983726) (lf 107214061289518)) (node (node (lf 846771849111306380) (lf 1130538755930636302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432137) (lf 1153052356020912142) (lf 14027432137) (lf 14027432137)) (lf 7852597305) (lf 94567664304172)))) (node (node (node (node (lf 286739) (lf 1135006071808557108) (lf 286739) (lf 286739)) (node (lf 4362461229) (lf 891797948437413910) (lf 4362461229) (lf 4362461229)) (node (lf 119311307415701) (lf 972878684648570902) (lf 119311307415701) (lf 119311307415701)) (lf 1153061709118619838)) (node (node (lf 110510650499205) (lf 1008911876090232862) (lf 110510650499205) (lf 110510650499205)) (node (lf 105565532897460) (lf 1130512371275055172) (lf 105565532897460) (lf 105565532897460)) (node (lf 1040463) (lf 1153030368606601272) (lf 1040463) (lf 1040463)) (lf 3227975)) (node (node (lf 14295670933) (lf 1008905279020580916) (lf 14295670933) (lf 14295670933)) (node (lf 1614019) (lf 1108015261108060268) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1153056758496673872) (lf 16040911047) (lf 16040911047)) (lf 774708756574732316)) (node (node (lf 1368103) (lf 698136016963354636) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 9003056017858387312648) (lf 119311039013001) (lf 119311039013001)) (lf 16577896691) (lf 112163272900684))) (node (node (node (lf 872488965) (lf 116557896908878) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593222676) (lf 138003206144036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 1153012775078117412) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 95117487743115) (lf 1008922871206674462) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400987) (lf 936857584546742342) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 1153056756886061112) (lf 876647) (lf 876647)) (lf 3514795)) (node (node (lf 10134659209) (lf 7822338331533634011208) (lf 10134659209) (lf 10134659209)) (node (lf 125907840311429) (lf 1152998479547695112) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941613) (lf 1153056760375722092) (lf 1941613) (lf 1941613)) (lf 95668450738206)) (node (node (lf 860199) (lf 1044920335097200652) (lf 860199) (lf 860199)) (node (lf 59928820162573) (lf 7231952416195958210572) (lf 59928820162573) (lf 59928820162573)) (lf 139104664330421) (lf 1144052856904466556))) (node (node (node (lf 11074183301) (lf 783712102304301084) (lf 11074183301) (lf 11074183301)) (node (lf 65424633159703) (lf 1130517866820010022) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 1153055656032239652) (lf 123709622493385) (lf 123709622493385)) (lf 3277079)) (node (node (lf 9961593105863866925062) (lf 918828887218683948) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953559213) (lf 1044949473161969744) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1108004268743245892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251)) (node (node (lf 1286299) (lf 1130480481410842632) (lf 1286299) (lf 1286299)) (node (lf 1035945575462789314) (lf 972868788104249352) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1957999) (lf 918841537910636588)) (node (node (lf 11611234443) (lf 882790748645785614) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806791) (lf 8781388847497343172622) (lf 61028331806791) (lf 61028331806791)) (lf 140204310323415) (lf 112159850332190))) (node (node (node (lf 10134560903) (lf 1008901980485435422) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 891813891691561016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 140751985229862) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 114908697043081) (lf 8265006131814288850990) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341871) (lf 138005219836022) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 1098997069622706246) (lf 16443547813) (lf 16443547813)) (lf 107214061830190)) (node (node (lf 123158188490896) (lf 936833943771676680) (lf 123158188490896) (lf 123158188490896)) (node (lf 114912455614661) (lf 7674737322161552801800) (lf 114912455614661) (lf 114912455614661)) (lf 17248936169) (lf 1135014320159031342)) (node (node (lf 8707709974640019669132) (lf 1130494775867523092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 972878684514353172) (lf 123709085524113) (lf 123709085524113)) (lf 2089211) (lf 1144008873016803372)))) (node (node (node (node (lf 1335429) (lf 1008906381753581622) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 1044920335768289302) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 9002947939163911618582) (lf 134704470204565) (lf 134704470204565)) (lf 141304359002337)) (node (node (lf 1138699) (lf 954873077803057182) (lf 1138699) (lf 1138699)) (node (lf 1564861) (lf 138003206406212) (lf 1564861) (lf 1564861)) (node (lf 23623114832) (lf 1153035866164822072) (lf 23623114832) (lf 23623114832)) (lf 3211601)) (node (node (lf 30238650327059) (lf 8265006136212335362102) (lf 30238650327059) (lf 30238650327059)) (node (lf 1613893) (lf 1099009161364930670) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1108013066178445416) (lf 15503777959) (lf 15503777959)) (lf 864780749122306076)) (node (node (lf 127005875364007) (lf 738675560435449868) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 9076861008551869251592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224480056519836713138) (lf 1008918479804039244))) (node (node (node (lf 1409392645) (lf 1008922874427998292) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460757) (lf 1071946881670430756) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1153022670682914852) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 112709673787525) (lf 1144037459110920222) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 1044943975603830854) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9076689904751377694788) (lf 1925349) (lf 1925349)) (lf 3178861)) (node (node (lf 14563860617) (lf 8265105227498765598796) (lf 14563860617) (lf 14563860617)) (node (lf 8412670170696942895236) (lf 7231790284410349322248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484331) (lf 5235040286)) (node (node (lf 466981) (lf 1071941932861472780) (lf 466981) (lf 466981)) (node (lf 112713566560397) (lf 9002839847275296391180) (lf 112713566560397) (lf 112713566560397)) (lf 1103514964915290292) (lf 810733704497758236))) (node (node (node (lf 1105927) (lf 9298023790048298139676) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 1130531060959739942) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 8707691956389057855526) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522845)) (node (node (lf 783705509597364358) (lf 9298077842039919706156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980091061) (lf 1071971070926241872) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1153049061109858372) (lf 7315693637) (lf 7315693637)) (lf 3416479)) (node (node (lf 156134677913620) (lf 698140414741495816) (lf 156134677913620) (lf 156134677913620)) (node (lf 1035945575395639430) (lf 1153012773199069192) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13503516619794991923246) (lf 1135001675037114412)) (node (node (lf 15771984011) (lf 936833944174329870) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 972878684111699982) (lf 1712209) (lf 1712209)) (lf 1144050111280365782) (lf 123154966773790))) (node (node (node (lf 11208351879) (lf 1008905279020367902) (lf 11208351879) (lf 11208351879)) (node (lf 3825655861) (lf 118759605100600) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 9076861025044543668262) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 1543675923) (lf 8265060175009817395246) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 1130533264412213352) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1153051260267364422) (lf 7047274567) (lf 7047274567)) (lf 107215269789760)) (node (node (lf 1368227) (lf 1044920334828765192) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 1153030365385375752) (lf 128107132035271) (lf 128107132035271)) (lf 15906709713) (lf 1008913530995081268)) (node (node (lf 7449468967) (lf 1130517865612050452) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 7674737328758622568468) (lf 16309199059) (lf 16309199059)) (lf 208915598835772) (lf 918829991159496750)))) (node (node (node (node (lf 1335431) (lf 954868683783176256) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 747687708499165220) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1098997066401480726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249050849)) (node (node (lf 13624254603) (lf 112155421147166) (lf 13624254603) (lf 13624254603)) (node (lf 2056381) (lf 1130533261996294212) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1098997068683182136) (lf 17248821469) (lf 17248821469)) (lf 3391829)) (node (node (lf 12282159251) (lf 8265042170506912530496) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 1130538762775740532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 140753327816812) (lf 15638241481) (lf 15638241481)) (lf 963859940924637212)) (node (node (lf 1035923583015338118) (lf 828747552983023628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443753096) (lf 972858892767887372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389566517) (lf 123158389325902))) (node (node (node (lf 4630814725) (lf 1144037460319125600) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759956) (lf 140754334023716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270018969750) (lf 972891879727824932) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 8264925065921484406828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389140541) (lf 1130534361642156102) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 8707800059272789360708) (lf 1925351) (lf 1925351)) (lf 3244399)) (node (node (lf 12416360585) (lf 1008923970718318670) (lf 12416360585) (lf 12416360585)) (node (lf 98531217821735768226848834) (lf 6789140484234552836104) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 15906676941) (lf 123158389325854)) (node (node (lf 7046897701) (lf 1130538755796418572) (lf 7046897701) (lf 7046897701)) (node (lf 121509793800333) (lf 1044953870201847820) (lf 121509793800333) (lf 121509793800333)) (lf 7986896983) (lf 1008892088102420508))) (node (node (node (lf 4764803079) (lf 1144000075715428380) (lf 4764803079) (lf 4764803079)) (node (lf 105015642742935) (lf 1130534359494672422) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 972886382303821862) (lf 1810587) (lf 1810587)) (lf 3162407)) (node (node (lf 95667109314694) (lf 8265096202707324796972) (lf 95667109314694) (lf 95667109314694)) (node (lf 9298023808193998979228) (lf 1130538760359821392) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 8560226107782356140102) (lf 15906709733) (lf 15906709733)) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 747682759421771784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1153022668803866632) (lf 40136939708425) (lf 40136939708425)) (lf 16040911023) (lf 900815593925050414)) (node (node (lf 7315234829) (lf 1062934733740933134) (lf 7315234829) (lf 7315234829)) (node (lf 12396644407632502292552) (lf 1044953870336065550) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1144050110474928310) (lf 810742500590780460))) (node (node (node (lf 13356032135) (lf 100060793061406) (lf 13356032135) (lf 13356032135)) (node (lf 4362543157) (lf 1062950677531951160) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 7674728341350577111096) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3522881)) (node (node (lf 46731190509587) (lf 8265096203806836424750) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 1130537662458789992) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1071975472529522768) (lf 7449927719) (lf 7449927719)) (lf 10939924558)) (node (node (lf 3557138469) (lf 1071941932593037320) (lf 3557138469) (lf 3557138469)) (node (lf 128106595147913) (lf 9076734907762302648328) (lf 128106595147913) (lf 128106595147913)) (lf 140753462198504) (lf 1008913531800387648)) (node (node (lf 131403384938639) (lf 1130531059751780372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1062968269248233492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445872513900345131196) (lf 1135002773273673774))))) (node (node (node (node (node (lf 90117) (lf 98965710815284) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 738675561106538518) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1153055654958497812) (lf 134704470319301) (lf 134704470319301)) (lf 141304358953199)) (node (node (lf 110510650499207) (lf 105558351282206) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416639157) (lf 1130538758749208632) (lf 12416639157) (lf 12416639157)) (node (lf 712783) (lf 972886383511781432) (lf 712783) (lf 712783)) (lf 3293509)) (node (node (lf 14295474325) (lf 8265006135112823734324) (lf 14295474325) (lf 14295474325)) (node (lf 1153027620231151800) (lf 1130534364192292972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 9076861048134287851600) (lf 15638257863) (lf 15638257863)) (lf 138549405024380)) (node (node (lf 1026919682631049378) (lf 1130538755527983112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502109321) (lf 140751984984072) (lf 119310502109321) (lf 119310502109321)) (lf 1990771) (lf 109964249645128))) (node (node (node (lf 1597587) (lf 1144024266179592264) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 891802896575283236) (lf 64324987297813) (lf 64324987297813)) (node (lf 1540295949585793046) (lf 8560036937906308562980) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3187075)) (node (node (lf 24740957888523) (lf 138546787237918) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466539) (lf 1130538759554515012) (lf 1466539) (lf 1466539)) (node (lf 1153045214430691536) (lf 9076861034940148318264) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3318163)) (node (node (lf 118209782145171) (lf 9298167925027583557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853765) (lf 7305541231908302716936) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 1153055660595642472) (lf 15906726059) (lf 15906726059)) (lf 94568939094046)) (node (node (lf 7046750245) (lf 936833944040112140) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 1153011673955860492) (lf 1679437) (lf 1679437)) (lf 134706483601589) (lf 1008923977362178134))) (node (node (node (lf 10000375941) (lf 1144000075715035164) (lf 10000375941) (lf 10000375941)) (node (lf 31339772698647) (lf 891803996086911014) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1153049058962374692) (lf 123709622509769) (lf 123709622509769)) (lf 3195157)) (node (node (lf 1171471) (lf 8265006130714777223212) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 140754334302278) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 1062968272469459012) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 1777849) (lf 9372081013107238862932) (lf 1777849) (lf 1777849)) (node (lf 127008023060679) (lf 1153011673687425032) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 864785697394393132)) (node (node (lf 7046897673) (lf 1130494775464869902) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132620) (lf 9076861010750892507148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204310421719) (lf 98965710602270))) (node (node (node (lf 4764917767) (lf 1008900880973791262) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925142) (lf 140754334040102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1044953871946678310) (lf 1663131) (lf 1663131)) (lf 3391797)) (node (node (lf 114908697059465) (lf 7896026214343152943150) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228309039) (lf 129756868862060) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1044953874094161990) (lf 15906676933) (lf 15906676933)) (lf 94568939913260)) (node (node (lf 1581201) (lf 1130511267736879112) (lf 1581201) (lf 1581201)) (node (lf 44535120437257) (lf 8707745983091911983112) (lf 44535120437257) (lf 44535120437257)) (lf 16040960233) (lf 954870335063883822)) (node (node (lf 1062952877763674276) (lf 140754333843470) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 972859992816402452) (lf 15101206733) (lf 15101206733)) (lf 206716105818216) (lf 954857688666898476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013271063314484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532527) (lf 1130512368188047382) (lf 532527) (lf 532527)) (node (lf 134705007206597) (lf 972885281718435862) (lf 134705007206597) (lf 134705007206597)) (lf 1153061709118554302)) (node (node (lf 13490004101) (lf 1135012667535654942) (lf 13490004101) (lf 13490004101)) (node (lf 516147) (lf 936856485035114564) (lf 516147) (lf 516147)) (node (lf 647199) (lf 972891881070002232) (lf 647199) (lf 647199)) (lf 3260743)) (node (node (lf 117110136283269) (lf 8265096207105371308084) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630403) (lf 1130538762238869612) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1062977069904658536) (lf 16040911015) (lf 16040911015)) (lf 783715955829489692)) (node (node (lf 3691372583) (lf 1130481581190922252) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035209) (lf 9076842994153359736840) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547) (lf 954875284275494988))) (node (node (node (lf 1409359877) (lf 117657408553038) (lf 1409359877) (lf 1409359877)) (node (lf 101716973740197) (lf 1044925283906158628) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 7674674287159932289060) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)) (node (node (lf 112709673787531) (lf 1144030862041055262) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056363) (lf 1130517868967493702) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 7674737355146901635140) (lf 843811) (lf 843811)) (lf 3162467)) (node (node (lf 1237129) (lf 963880277192065096) (lf 1237129) (lf 1237129)) (node (lf 8412670172896167502018) (lf 6051171642093026263048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792478797) (lf 1153056760912593012) (lf 68726792478797) (lf 68726792478797)) (lf 98966985670686)) (node (node (lf 3825524745) (lf 1130531059214909452) (lf 3825524745) (lf 3825524745)) (node (lf 59928551661581) (lf 7674674273965792755724) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980628) (lf 85771570888732))) (node (node (node (lf 13221666949) (lf 8264925057125391384604) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 118758397141030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 7231952430489609371686) (lf 15101272277) (lf 15101272277)) (lf 3391773)) (node (node (lf 9961593105864873598982) (lf 7822338316140471222316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953559197) (lf 1130531063778312272) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 140751985475652) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 1269907) (lf 698136016694919176) (lf 1269907) (lf 1269907)) (node (lf 963880284776317062) (lf 8560036922513145774088) (lf 963880284776317062) (lf 963880284776317062)) (lf 69826438324303) (lf 94568939372588)) (node (node (lf 15772000427) (lf 1130511268139532302) (lf 15772000427) (lf 15772000427)) (node (lf 44535523106831) (lf 6789149494732342476814) (lf 44535523106831) (lf 44535523106831)) (lf 140204310323383) (lf 9664315422))) (node (node (node (lf 11208302727) (lf 864790088797028382) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 1130512370469748792) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 8707908129171172032550) (lf 16980386013) (lf 16980386013)) (lf 3408183)) (node (node (lf 14026940557) (lf 7527172397661583638574) (lf 14026940557) (lf 14026940557)) (node (lf 12953575607) (lf 17181638811) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 140751985492038) (lf 15369543845) (lf 15369543845)) (lf 98966986424372)) (node (node (lf 303139) (lf 1130517864806744072) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 972886380290555912) (lf 128106595147973) (lf 128106595147973)) (lf 16040927441) (lf 1144009973803499566)) (node (node (lf 1062952877763625100) (lf 1130504671472320532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 7305793440084505690132) (lf 14027399313) (lf 14027399313)) (lf 2056435) (lf 819750799357165614)))) (node (node (node (node (lf 1597573) (lf 1144014370574942262) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 1062934734277804054) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1044953870872936470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304359002305)) (node (node (lf 1006739467) (lf 963880277192015902) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 1044942876092203076) (lf 1548467) (lf 1548467)) (node (lf 123709890961617) (lf 1044953873154637880) (lf 123709890961617) (lf 123709890961617)) (lf 3244369)) (node (node (lf 47832447049751) (lf 8265060179407863906358) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 1130537662861443182) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 140753059381352) (lf 1908841) (lf 1908841)) (lf 107212853329948)) (node (node (lf 127005875298439) (lf 1130493675819008012) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 1153051256106614792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007157) (lf 116561319460942))) (node (node (node (lf 4630618117) (lf 1135023663994601556) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 1130537657895387172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 972885282657959972) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211529)) (node (node (lf 95118293082253) (lf 1144052852273938462) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362575925) (lf 1130531063107223622) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1153030369411907652) (lf 1990885) (lf 1990885)) (lf 3195245)) (node (node (lf 1220745) (lf 9298167931624653324364) (lf 1220745) (lf 1220745)) (node (lf 8412670172895966150788) (lf 7305577260705321746440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093) (lf 13086867486)) (node (node (lf 303113) (lf 1130534357749841932) (lf 303113) (lf 303113)) (node (lf 130306155323589) (lf 972885281047347212) (lf 130306155323589) (lf 130306155323589)) (lf 9298262528114529304756) (lf 864776900026302492))) (node (node (node (lf 1006706695) (lf 7527172387765978988572) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 1062940781927301158) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1153022670817132582) (lf 1810643) (lf 1810643)) (lf 3440927)) (node (node (lf 79174434898054) (lf 9371864818334892130348) (lf 79174434898054) (lf 79174434898054)) (node (lf 12684992669) (lf 1130534362313244752) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 1153051260133146692) (lf 7315693605) (lf 7315693605)) (lf 3441021)) (node (node (lf 156134677913612) (lf 1130485978969063432) (lf 156134677913612) (lf 156134677913612)) (node (lf 1646665) (lf 7231952413996934955016) (lf 1646665) (lf 1646665)) (lf 17114718443) (lf 1144008874291871788)) (node (node (lf 1417261) (lf 1130517865209397262) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 1153022669206519822) (lf 53331750412365) (lf 53331750412365)) (lf 1144050111280365750) (lf 138548129792030))) (node (node (node (lf 13355835527) (lf 1144013269854748702) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 138003206307896) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 1153052357631524902) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 3422740499) (lf 954858784151945262) (lf 3422740499) (lf 3422740499)) (node (lf 17114325175) (lf 1071984265065775208) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1153056757825585222) (lf 7047274535) (lf 7047274535)) (lf 109964250185800)) (node (node (lf 1400995) (lf 1130531058946473992) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 972891877848776712) (lf 114912455614601) (lf 114912455614601)) (lf 17248919761) (lf 1144013272338382900)) (node (node (lf 7449468943) (lf 118757658886164) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 972886381095862292) (lf 14295916691) (lf 14295916691)) (lf 208915598770236) (lf 95667175931950)))) (node (node (node (node (lf 1597575) (lf 1135012668878323776) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 1130494776941264932) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1108004265656238102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249050817)) (node (node (lf 13624270987) (lf 1008918473160097822) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 1071964473856475204) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 1108004267937939512) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)) (node (node (lf 14429642899) (lf 8265060184905422045248) (lf 14429642899) (lf 14429642899)) (node (lf 117111747322053) (lf 140754334679156) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542600) (lf 1108019663248212084) (lf 128108541542600) (lf 128108541542600)) (lf 1134996726765027356)) (node (node (lf 1035927981061849222) (lf 1130504670935449612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 972859992279531532) (lf 15772262603) (lf 15772262603)) (lf 7852433461) (lf 138551552344142))) (node (node (node (lf 9463472261) (lf 1144052853481914492) (lf 9463472261) (lf 9463472261)) (node (lf 9002839869819446395028) (lf 828753601303609382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1044953871812460580) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 7526974222789667537028) (lf 7379508371979579588652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094074925) (lf 1098987171132375110) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 9002947964452679057476) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 14563844233) (lf 1135030259721961550) (lf 14563844233) (lf 14563844233)) (node (lf 98530627489893313900199942) (lf 7674584199774221926408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676909) (lf 139648916504606)) (node (node (lf 7046733833) (lf 140754333827084) (lf 7046733833) (lf 7046733833)) (node (lf 130305886822541) (lf 1062968268711362572) (lf 130305886822541) (lf 130305886822541)) (lf 8523800663) (lf 1134992877669023772))) (node (node (node (lf 1543626759) (lf 8265105201110486532124) (lf 1543626759) (lf 1543626759)) (node (lf 135802505322663) (lf 1098969578946330662) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 1153030367398641702) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 79724190736521) (lf 9298167914032467279916) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592311) (lf 140751448268880) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 8707800060372300988486) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 1288063580368977934) (lf 1130494775062216712) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57729796874311) (lf 7305793433487435923464) (lf 57729796874311) (lf 57729796874311)) (lf 17114718383) (lf 918829992434565166)) (node (node (lf 130303739125925) (lf 1071941932995690510) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252525640) (lf 1062968268845580302) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 7986913385) (lf 819749699845537836))) (node (node (node (lf 7305658333200028598407) (lf 1008906378532012062) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543157) (lf 1130533261190987832) (lf 4362543157) (lf 4362543157)) (node (lf 794711) (lf 972885284000137272) (lf 794711) (lf 794711)) (lf 3547567)) (node (node (lf 46732801187861) (lf 8265105211006091182126) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047702584) (lf 1108013062084804712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 1098997070293794896) (lf 7986798663) (lf 7986798663)) (lf 9664315459)) (node (node (lf 88255274414894044026257412) (lf 1130534357481406472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119311039013061) (lf 1153035862943596552) (lf 119311039013061) (lf 119311039013061)) (lf 130857723298000) (lf 1135012670153392192)) (node (node (lf 855780147877691534) (lf 1062934734143586324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1071975468502990868) (lf 1744981) (lf 1744981)) (lf 9445872513900345000124) (lf 1144009972528431150))))) (node (node (node (node (node (lf 155653) (lf 954862086713409588) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 1130494776001740822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 9076536757075279380502) (lf 117112149942421) (lf 117112149942421)) (lf 1153061709118619886)) (node (node (lf 13490004103) (lf 954868679756480542) (lf 13490004103) (lf 13490004103)) (node (lf 12953526455) (lf 140754334187576) (lf 12953526455) (lf 12953526455)) (node (lf 1040471) (lf 8560181064089500958776) (lf 1040471) (lf 1040471)) (lf 3162439)) (node (node (lf 12147925125) (lf 7527172400960118521908) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 1099008061853302892) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1153051260938453072) (lf 15638257831) (lf 15638257831)) (lf 139648916652158)) (node (node (lf 1026915284114751620) (lf 140747891343368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (lf 7986913395) (lf 1008916280780783688))) (node (node (node (lf 7158066364012550996100) (lf 112159850348620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 1130512369127571492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 8707610890496253411364) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 42334217805837) (lf 139646433083422) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466523) (lf 140750642962500) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1153052358839484472) (lf 843877) (lf 843877)) (lf 3408225)) (node (node (lf 963870385950048390) (lf 9371954901322555981888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377247941) (lf 972854494452875272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 1153056760107286632) (lf 16040943819) (lf 16040943819)) (lf 107213926793246)) (node (node (lf 466983) (lf 1130517865075179532) (lf 466983) (lf 466983)) (node (lf 59928820162629) (lf 8560036924712169029644) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461525) (lf 1144037463741677664))) (node (node (node (lf 11074117765) (lf 7527046286976412385308) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508519) (lf 1130512369261789222) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 9003074047650059616292) (lf 15101272279) (lf 15101272279)) (lf 3162391)) (node (node (lf 43432789794827) (lf 7527172396562072010796) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107741) (lf 118761215713360) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1071975471724216388) (lf 1990851) (lf 1990851)) (lf 3408249)) (node (node (lf 14564139145) (lf 9298167937122211463254) (lf 14564139145) (lf 14564139145)) (node (lf 118210990497927) (lf 6789149491433807593480) (lf 118210990497927) (lf 118210990497927)) (lf 139104127393965) (lf 918828887084204067)) (node (node (lf 1400875) (lf 828747553117241358) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 972858892902105102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310421687) (lf 100065222246430))) (node (node (node (lf 4765048839) (lf 900815587817930782) (lf 4765048839) (lf 4765048839)) (node (lf 9076626847213796245654) (lf 882806692436803640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020867216195738) (lf 1062968270456193062) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3424565)) (node (node (lf 14026940559) (lf 8264961095818015064110) (lf 14026940559) (lf 14026940559)) (node (lf 4228309023) (lf 138004548747372) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1062968272603676742) (lf 15906676901) (lf 15906676901)) (lf 107213927612460)) (node (node (lf 1843345) (lf 891797947497889800) (lf 1843345) (lf 1843345)) (node (lf 57729259970569) (lf 9076680864566774104072) (lf 57729259970569) (lf 57729259970569)) (lf 17248936173) (lf 1008901980485435427)) (node (node (lf 1062944631225090188) (lf 1130493676355878932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 972867689397911572) (lf 14027432081) (lf 14027432081)) (lf 206715971502136) (lf 1008900884195442732)))) (node (node (node (node (lf 1106053) (lf 864791193677463606) (lf 1106053) (lf 1106053)) (node (lf 532525) (lf 118757658902550) (lf 532525) (lf 532525)) (node (lf 121510330671253) (lf 972886381230080022) (lf 121510330671253) (lf 121510330671253)) (lf 1148555360443678910)) (node (node (lf 13490069641) (lf 1144019866924613662) (lf 13490069641) (lf 13490069641)) (node (lf 417835) (lf 1130517868833275972) (lf 417835) (lf 417835)) (node (lf 1040415) (lf 8560226100085774745656) (lf 1040415) (lf 1040415)) (lf 3293511)) (node (node (lf 7822230220957683957892) (lf 8265105214304626065460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1663171) (lf 140753327317100) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1071984269159415912) (lf 16577781959) (lf 16577781959)) (lf 810737553593761820)) (node (node (lf 88859811120685952352403462) (lf 698139315498287116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 1153049057083326472) (lf 128107668906121) (lf 128107668906121)) (lf 16577880275) (lf 963882483530252364))) (node (node (node (lf 2483101701) (lf 123154966773838) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 1062939682415673380) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 8560118002699601379364) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 112711552835723) (lf 1008923970718318622) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056347) (lf 118760544624710) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 972886384317087812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195235)) (node (node (lf 1515671) (lf 1008916274136858696) (lf 1515671) (lf 1515671)) (node (lf 7822338331541218279556) (lf 6124958618387998687240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792233005) (lf 105564055535646)) (node (node (lf 7046897703) (lf 1062934733606715404) (lf 7046897703) (lf 7046897703)) (node (lf 114912724082885) (lf 972878683977482252) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513980596) (lf 774704907478728732))) (node (node (node (lf 13221798021) (lf 8264952078723155656732) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 138003206160422) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 972878685722312742) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 96216999387275) (lf 7896125292435443646508) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980123837) (lf 1062963871671484496) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 8707908145663846449220) (lf 7315726437) (lf 7315726437)) (lf 3219847)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (node (lf 1035937878814244998) (lf 8707610875103090622472) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 61030076637231) (lf 107213927071788)) (node (node (lf 11745452171) (lf 891797947900542990) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 972868788506902542) (lf 61028331806735) (lf 61028331806735)) (lf 140204310192311) (lf 116557896908830))) (node (node (node (lf 13355786375) (lf 900818886352863262) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558581) (lf 936849887965347896) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 9003056034351061729318) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 14026940553) (lf 900815588220796974) (lf 14026940553) (lf 14026940553)) (node (lf 12953575599) (lf 17181925592) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 1153049061244076102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 100066498052150)) (node (node (lf 319523) (lf 118757658787848) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 8560181037701221892104) (lf 110514274869385) (lf 110514274869385)) (lf 17248936145) (lf 864790095440904244)) (node (node (lf 1433647) (lf 891797948303196180) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 7674728321559367811092) (lf 15101206673) (lf 15101206673)) (lf 2056427) (lf 864786795630952494)))) (node (node (node (node (lf 1138823) (lf 900825488254632000) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 1071941933532561430) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 1062968269382451222) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249067233)) (node (node (lf 9597722763) (lf 1008916274136809502) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 1130531062973005892) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 1062968271664152632) (lf 15101305049) (lf 15101305049)) (lf 3342673)) (node (node (lf 10256632915856606773254) (lf 1008906378532208694) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 1130538762373087342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 860233) (lf 1071986468182671468) (lf 860233) (lf 860233)) (lf 954852741669879836)) (node (node (lf 819750800901554310) (lf 747682759690207244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 1153055654153191432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389566579) (lf 117660831105102))) (node (node (node (lf 2483200005) (lf 1144030863249358932) (lf 2483200005) (lf 2483200005)) (node (lf 6936804533563976614036) (lf 1107975678689460260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 972886382169604132) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227913)) (node (node (lf 112711552868493) (lf 7527055302971760164908) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362575917) (lf 1062958374113345606) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 972891881875308612) (lf 1876163) (lf 1876163)) (lf 3244397)) (node (node (lf 1515669) (lf 9371954907919625748556) (lf 1515669) (lf 1515669)) (node (lf 1630279) (lf 7674512142180183867400) (lf 1630279) (lf 1630279)) (lf 15906726061) (lf 123156241842206)) (node (node (lf 860197) (lf 1098963530625744908) (lf 860197) (lf 860197)) (node (lf 114912724033677) (lf 972886380558991372) (lf 114912724033677) (lf 114912724033677)) (lf 1135041811574325428) (lf 85771571281948))) (node (node (node (lf 1543577607) (lf 8265060165114212745244) (lf 1543577607) (lf 1543577607)) (node (lf 100617327796375) (lf 1130533259983028262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 972885282792177702) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 95667176464522) (lf 963864884029276204) (lf 95667176464522) (lf 95667176464522)) (node (lf 16980091053) (lf 1098992668690514000) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1153055658179723332) (lf 7852564549) (lf 7852564549)) (lf 3506557)) (node (node (lf 1279055281468375052) (lf 738675560167014408) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 44535120453701) (lf 8560117987306438590472) (lf 44535120453701) (lf 44535120453701)) (lf 16040943791) (lf 1144021519279570988)) (node (node (lf 3020201997) (lf 1044920335231418382) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412361) (lf 972886380693209102) (lf 53331750412361) (lf 53331750412361)) (lf 1144050111280234678) (lf 139647641436190))) (node (node (node (lf 11208417415) (lf 864791188308672542) (lf 11208417415) (lf 11208417415)) (node (lf 4362543159) (lf 1044936279022436408) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 1153055656166457382) (lf 16980353229) (lf 16980353229)) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 963865983540903982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 1130534363923857512) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 1044953874765250640) (lf 7986864231) (lf 7986864231)) (lf 112163273441356)) (node (node (lf 1466531) (lf 1062934733338279944) (lf 1466531) (lf 1466531)) (node (lf 128107668906183) (lf 8560226073697495678984) (lf 128107668906183) (lf 128107668906183)) (lf 17248886993) (lf 1008913531129298998)) (node (node (lf 61026049810471) (lf 138003206012948) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 972891878654083092) (lf 16309215443) (lf 16309215443)) (lf 141304224719085) (lf 954858788178526254)))) (node (node (node (node (lf 1204363) (lf 1144019868133081152) (lf 1204363) (lf 1204363)) (node (lf 31339638464533) (lf 828752501791981604) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 140751985098774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248821441)) (node (node (lf 13624500363) (lf 1135019264605519902) (lf 13624500363) (lf 13624500363)) (node (lf 1564843) (lf 1130534361507938372) (lf 1564843) (lf 1564843)) (node (lf 15101272273) (lf 140751985377336) (lf 15101272273) (lf 15101272273)) (lf 3490133)) (node (node (lf 12282159239) (lf 1008911876090347584) (lf 12282159239) (lf 12282159239)) (node (lf 125907840344261) (lf 140754334695542) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 140753864687732) (lf 7449976939) (lf 7449976939)) (lf 1135014318951071772)) (node (node (lf 319525) (lf 882790748511567884) (lf 319525) (lf 319525)) (node (lf 13758980235) (lf 6125057699778824273932) (lf 13758980235) (lf 13758980235)) (lf 68727329169461) (lf 139651063988302))) (node (node (node (lf 10000343173) (lf 864776894657314844) (lf 10000343173) (lf 10000343173)) (node (lf 9002857884217955877012) (lf 1130504672680280102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1062968270321975332) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 7527046280383705464964) (lf 7527082324569524437036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094074909) (lf 1130537660177088582) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 9076734940747651481668) (lf 1892547) (lf 1892547)) (lf 3309935)) (node (node (lf 14564139157) (lf 1144037459110920270) (lf 14564139157) (lf 14564139157)) (node (lf 98531217785703672605851654) (lf 972867688592605192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980484301) (lf 783720904101576748)) (node (node (lf 466953) (lf 1130485979371716622) (lf 466953) (lf 466953)) (node (lf 8707854109071898132676) (lf 1098997065730392076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523800631) (lf 1144000076923781148))) (node (node (node (lf 2617368583) (lf 9371954881531346681884) (lf 2617368583) (lf 2617368583)) (node (lf 135801968320663) (lf 1130537658029604902) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 972891879862042662) (lf 2056403) (lf 2056403)) (lf 3227943)) (node (node (lf 9731956877) (lf 9371954890327439704108) (lf 9731956877) (lf 9731956877)) (node (lf 4362592303) (lf 140754334384208) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 9002947965552190685254) (lf 15638241477) (lf 15638241477)) (lf 116561319460899)) (node (node (lf 1286289) (lf 828747552714588168) (lf 1286289) (lf 1286289)) (node (lf 44535120453641) (lf 7674728314962298044424) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485231) (lf 918841538044854318)) (node (node (lf 130304812884133) (lf 1130534357884059662) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 1071975468100337678) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986913337) (lf 864785696119324716))) (node (node (node (lf 1122313) (lf 1135007169977434142) (lf 1122313) (lf 1122313)) (node (lf 466997) (lf 1071957876786708536) (lf 466997) (lf 466997)) (node (lf 794703) (lf 8560172056890246201400) (lf 794703) (lf 794703)) (lf 3178821)) (node (node (lf 10182981059645083369476) (lf 9298167915131978907694) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559225) (lf 1130538761970434152) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 140751985573968) (lf 6912794663) (lf 6912794663)) (lf 13087408206)) (node (node (lf 99517413499013) (lf 1098963530357309448) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 1044953869933412360) (lf 128107132035269) (lf 128107132035269)) (lf 140753462198480) (lf 1144019869408149568)) (node (node (lf 1071961176664260774) (lf 1130533258775068692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1098997066267262996) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513899808129212) (lf 819754097892048948))))) (node (node (node (node (node (lf 90119) (lf 1008905282241953844) (lf 90119) (lf 90119)) (node (lf 385069) (lf 1130504671606538262) (lf 385069) (lf 385069)) (node (lf 134704738771141) (lf 972868789043773462) (lf 134704738771141) (lf 134704738771141)) (lf 9445881521099734106302)) (node (node (lf 9731907717) (lf 963875879145439262) (lf 9731907717) (lf 9731907717)) (node (lf 12953526453) (lf 891820488761327684) (lf 12953526453) (lf 12953526453)) (node (lf 712735) (lf 9002902921859335503928) (lf 712735) (lf 712735)) (lf 3211591)) (node (node (lf 14295408773) (lf 8265060178308352278580) (lf 14295408773) (lf 14295408773)) (node (lf 581699) (lf 1130537662727225452) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 1153055658985029712) (lf 16577847527) (lf 16577847527)) (lf 89620666892316)) (node (node (lf 1026919682161262724) (lf 140754333794312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668971721) (lf 8781695088973470040072) (lf 128107668971721) (lf 128107668971721)) (lf 1666396741098692658) (lf 112161125417036))) (node (node (node (lf 1089541) (lf 1008918476381487180) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 118758262923300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 9002758795676143108132) (lf 119311441649815) (lf 119311441649815)) (lf 3219847)) (node (node (lf 9887797121270128132100) (lf 963886874261880862) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056371) (lf 140754334285892) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 1153055657374416952) (lf 876645) (lf 876645)) (lf 3490145)) (node (node (lf 1237141) (lf 918844280381472840) (lf 1237141) (lf 1237141)) (node (lf 117111747289221) (lf 8559919828922833928200) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 9076870070726705397868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 95660598911006)) (node (node (lf 319497) (lf 118757658820620) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 1153012773467504652) (lf 44535388872717) (lf 44535388872717)) (lf 139104664461493) (lf 1144052854756982908))) (node (node (node (lf 13221601413) (lf 8264916049926136627228) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508503) (lf 936839992360697894) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 9076861023945032040484) (lf 14564384969) (lf 14564384969)) (lf 3211543)) (node (node (lf 43433863667727) (lf 900814488709169196) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953559221) (lf 138003206504528) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1098997069488488516) (lf 1990819) (lf 1990819)) (lf 3424633)) (node (node (lf 972878684649324680) (lf 698134917183275016) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 127008023044231) (lf 7231871349203642138632) (lf 127008023044231) (lf 127008023044231)) (lf 9298226494919463764140) (lf 918828892922937388)) (node (node (lf 11745468587) (lf 1130504671069667342) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 6125057700878335901710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805995245751) (lf 105562780467230))) (node (node (node (lf 9597689991) (lf 95662746484766) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651826838) (lf 1130511270958104632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1071975469710950438) (lf 15101305045) (lf 15101305045)) (lf 3506485)) (node (node (lf 9731940489) (lf 9371765740242601426990) (lf 9731940489) (lf 9731940489)) (node (lf 4228243487) (lf 138005085618292) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1071975471858434118) (lf 16443547845) (lf 16443547845)) (lf 95668451541038)) (node (node (lf 1843393) (lf 1130512367248523272) (lf 1843393) (lf 1843393)) (node (lf 57729796874249) (lf 1153029265873731592) (lf 57729796874249) (lf 57729796874249)) (lf 16040960209) (lf 1135002774548742190)) (node (node (lf 1062952877763674252) (lf 747682760227078164) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 972868788909555732) (lf 15101206729) (lf 15101206729)) (lf 2072827) (lf 1135001673762045996)))) (node (node (node (node (lf 1138821) (lf 100065222443062) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 138003206029334) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206549) (lf 972891878788300822) (lf 134705007206549) (lf 134705007206549)) (lf 17249067261)) (node (node (lf 900799099506311300) (lf 109956397858846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1414164371881738282) (lf 118760410406980) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843297) (lf 8707800052675719594040) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 1237015) (lf 9298167918430513791028) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 140754334613612) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1099005866923688040) (lf 16577781927) (lf 16577781927)) (lf 819744752848519196)) (node (node (lf 100617059360903) (lf 1130484879725854732) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 9003074032256896827400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577880243) (lf 1008918477656555596))) (node (node (node (lf 4630585349) (lf 138548129792078) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 1130533259848810532) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 8707691955289546227748) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 95117487743109) (lf 1135030259721961502) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150015983770) (lf 138003206422598) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 8560181070686570725444) (lf 1892581) (lf 1892581)) (lf 3342691)) (node (node (lf 1777815) (lf 8265096220299510841420) (lf 1777815) (lf 1777815)) (node (lf 8412634141899923931268) (lf 8559928836122088685576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429720636300764741676) (lf 112163272884254)) (node (node (lf 7046750217) (lf 1130533258238197772) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871749) (lf 8707691942095406694412) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513849524) (lf 783712106733486108))) (node (node (node (lf 7231862348606289805445) (lf 8265006121918684200988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107859607) (lf 1044926383417786406) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 8560118003799113007142) (lf 15101272265) (lf 15101272265)) (lf 3490077)) (node (node (lf 96216999387271) (lf 8265060173910305767468) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058221) (lf 1130533262801600592) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 9076843027138708570180) (lf 7047258181) (lf 7047258181)) (lf 3391869)) (node (node (lf 1286173) (lf 698139315229851656) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 9002758780282980319240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438094895) (lf 1008913530458210348)) (node (node (lf 15772016811) (lf 1130512367651176462) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 1153012773601722382) (lf 61028197523471) (lf 61028197523471)) (lf 135805189939383) (lf 117657408552990))) (node (node (node (lf 10134610055) (lf 98961281417246) (lf 10134610055) (lf 10134610055)) (node (lf 3825655861) (lf 1130517868027969592) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 1153049059096592422) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 936828446616682632) (lf 918829986730311726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17114341567) (lf 1062977065811017832) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 9076861042636729712710) (lf 1892455) (lf 1892455)) (lf 105564056191040)) (node (node (lf 1351843) (lf 138003205914632) (lf 1351843) (lf 1351843)) (node (lf 119311039013063) (lf 9076689871766028861448) (lf 119311039013063) (lf 119311039013063)) (lf 17248919785) (lf 1008905283517022260)) (node (node (lf 3154436111) (lf 936833944576983060) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 972885281584218132) (lf 14430150867) (lf 14430150867)) (lf 2072701) (lf 900815592649981998)))) (node (node (node (node (lf 1204359) (lf 105562780581952) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 1130534358420930582) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1071975468637208598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249067201)) (node (node (lf 11476770955) (lf 1135017065582231582) (lf 11476770955) (lf 11476770955)) (node (lf 1548443) (lf 1062957274601717828) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 1071975470918910008) (lf 15101305041) (lf 15101305041)) (lf 3375445)) (node (node (lf 10256777044238822162438) (lf 9371954895824997842998) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681079912863791333380) (lf 140754334629998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 1108015265201700972) (lf 15638257865) (lf 15638257865)) (lf 954870333855924252)) (node (node (lf 1035927981531652258) (lf 1130494775330652172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560262142083443769480) (lf 1153056753664835592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389566549) (lf 123151745400899))) (node (node (node (lf 4630683653) (lf 1135030261064368224) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759972) (lf 140748495478820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 1153030367264423972) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195149)) (node (node (lf 112711552835717) (lf 783720898397323308) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575901) (lf 1130533262130511942) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 8560226106682844512324) (lf 1876131) (lf 1876131)) (lf 3309933)) (node (node (lf 1777813) (lf 1008922871206674510) (lf 1777813) (lf 1777813)) (node (lf 47834058006599) (lf 6125057697579801018376) (lf 47834058006599) (lf 47834058006599)) (lf 16980484325) (lf 123151745310750)) (node (node (lf 3825508361) (lf 1130537656284774412) (lf 3825508361) (lf 3825508361)) (node (lf 130306960629957) (lf 972891878117212172) (lf 130306960629957) (lf 130306960629957)) (lf 2023543) (lf 954848892573876252))) (node (node (node (lf 2617319431) (lf 1008892084881047580) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 1071947981182058534) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 1153029267886997542) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 95667176464518) (lf 1008900880974069804) (lf 95667176464518) (lf 95667176464518)) (node (lf 16980091037) (lf 1130537660848177232) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 972891882009526342) (lf 6778560549) (lf 6778560549)) (lf 3539325)) (node (node (lf 10537312397) (lf 1130493675550572552) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 8707691939896383438856) (lf 57729259987013) (lf 57729259987013)) (lf 17114718439) (lf 864786796906020910)) (node (node (lf 7315234853) (lf 1130531059349127182) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 972891878251429902) (lf 53331750395977) (lf 53331750395977)) (lf 1112522164304265398) (lf 783720902826508332))) (node (node (node (lf 13355901063) (lf 900819985864507422) (lf 13355901063) (lf 13355901063)) (node (lf 466999) (lf 1130531062167699512) (lf 466999) (lf 466999)) (node (lf 16980353181) (lf 7305793459875714990136) (lf 16980353181) (lf 16980353181)) (lf 3506497)) (node (node (lf 1220629) (lf 1008901980485697582) (lf 1220629) (lf 1220629)) (node (lf 1144019871287656622) (lf 1099005862830047336) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7449927751) (lf 1062968273274765392) (lf 7449927751) (lf 7449927751)) (lf 9664315427)) (node (node (lf 1351717) (lf 1130533257969762312) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 8707800026287440527368) (lf 119310502125705) (lf 119310502125705)) (lf 1153052362330144976) (lf 1144014371850010678)) (node (node (lf 61026049777679) (lf 1044920335634071572) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1044953870738718740) (lf 14430134419) (lf 14430134419)) (lf 9445872513900345131228) (lf 1008901983707070510)))) (node (node (node (node (lf 1335435) (lf 109960827093064) (lf 1335435) (lf 1335435)) (node (lf 64325255864357) (lf 1130504672546062372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 6789149506826970382372) (lf 1761367) (lf 1761367)) (lf 1157564759124213952)) (node (node (lf 7453250302387237781643) (lf 117653516173342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564827) (lf 1098986071620747332) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 8707908139066776682552) (lf 17248821465) (lf 17248821465)) (lf 3539285)) (node (node (lf 14429642887) (lf 8265096213702441074752) (lf 14429642887) (lf 14429642887)) (node (lf 112713432342661) (lf 6124949611188743929864) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 140753998905462) (lf 16040960235) (lf 16040960235)) (lf 1144003926019784732)) (node (node (lf 3825524773) (lf 1130511268005314572) (lf 3825524773) (lf 3825524773)) (node (lf 15772246155) (lf 972867688861040652) (lf 15772246155) (lf 15772246155)) (lf 139104664576213) (lf 1008922877850550356))) (node (node (node (lf 11074084997) (lf 85767141703708) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424645268) (lf 882796796832153638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 8707908128071660404772) (lf 119311441764553) (lf 119311441764553)) (lf 3244303)) (node (node (lf 7527046286980976582794) (lf 7822230229749414133804) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8389107765) (lf 1130538759688732742) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1153035866970128452) (lf 1892515) (lf 1892515)) (lf 3342703)) (node (node (lf 1515657) (lf 9298167936022699835476) (lf 1515657) (lf 1515657)) (node (lf 98531217821732469624815622) (lf 8707601867903835865096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484269) (lf 878297596391964716)) (node (node (lf 860217) (lf 738675560569667598) (lf 860217) (lf 860217)) (node (lf 8117504253868195217548) (lf 140751985016844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986667575) (lf 94567664025630))) (node (node (node (lf 4764852231) (lf 918828887084204062) (lf 4764852231) (lf 4764852231)) (node (lf 7010591510958326464662) (lf 1130538757541249062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 8560226090190170095654) (lf 1728667) (lf 1728667)) (lf 3260711)) (node (node (lf 114908697059469) (lf 8264952088618760306734) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592287) (lf 127557845606504) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 9076734941847163109446) (lf 15638241445) (lf 15638241445)) (lf 10939924510)) (node (node (lf 1581213) (lf 1130504670667014152) (lf 1581213) (lf 1581213)) (node (lf 57729259986953) (lf 972885280778911752) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452463) (lf 95668451000366)) (node (node (lf 130303739076749) (lf 1130537656418992142) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 9076861011850404134926) (lf 123709085556937) (lf 123709085556937)) (lf 7986815033) (lf 918828891647868972))) (node (node (node (lf 1188989884648439812) (lf 1144014369366392862) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532537) (lf 1130534360702631992) (lf 532537) (lf 532537)) (node (lf 1040481) (lf 8707746009480191049784) (lf 1040481) (lf 1040481)) (lf 3195205)) (node (node (lf 12147925139) (lf 9371954891426951331886) (lf 12147925139) (lf 12147925139)) (node (lf 17248559293) (lf 140754334580840) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 9076843033735778336848) (lf 16040927463) (lf 16040927463)) (lf 116561319952468)) (node (node (lf 125906229502117) (lf 1130537656016338952) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 1062968268442927112) (lf 114912455598217) (lf 114912455598217)) (lf 140753462165712) (lf 918844280247222307)) (node (node (lf 1071952929991475342) (lf 1071941933398343700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 186924762046532) (lf 140751985082388) (lf 186924762046532) (lf 186924762046532)) (lf 9335178535360133824700) (lf 864790094165835828))))))
set_option maxRecDepth 524288 in
private def p22465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a712c5090691383e02f8e0e847f0c2c11f43f18bd60fc26dbc0651b6d36461868d908bfb179c2fe46278612189a350c5e90d410d2e03b834a9b070c246c14d8f8612363a07ac14b01e916462f585908c0b17a430246098bd21822305c5e90c1506660b88198832f05c40cb43a1861a0e820acc14902b1061e0b78186830705bc0c1418582de06120cac17103290cb6184832c86670c2419945278bda149a2fdc5e70bf517e62f385f88bef179c2fb434f86160d3a1fcc30f07f106060b781808bff179c2ff4e23858a17c2197c309065d0cae184832a9ad701d46b546418a1a19026f4c0751bd136661798d989b030c246c04e2180be01945e34e1f876a0cba70ec025097a06620f5c3ef086507960f2829503d5386e1b68d749c3301b46ba4e178a1235d2133c377061610941334df989c637e269bc2f11a6d19c603586b88cc319c43304e15873a0f0a126c24d055d1afe28386be9ad705c412e8d6a9c2718943434de782e2094428781968d7305c435c4dd18a1a374234cc6d10d311016206840486330c1418c4d5b85a20aba35fc6030ba117d627085f4849f05c41278d5a8d73143c6f3465d8cc212b433886ae8c830c2c03b8431069d0d062378416819707bc27e816d060e0f3c70986b90d7e1b0c33886890cba19041a0818d0226032a709c3cf1bff14742a846b38d9a1aca59dcdff167518ee365863a9b571b0c35c4c3983b213441d58e00985713746d54b3b987230ac0a08b3a985706f46154dab881236aa336c6db0cda0a3a708c5890ba103f611083fd01f9383e27b83cf06790d36185850306f20d3220ec1711ab5106620c845308390cc618483309c1b0cf4705c0c90c7e1a22704c45b0865381e26481cf0aaa0802702c29503f5380e08b867d0c8b1b2c3224df98612011c6fc4e018a3a14ba6ffc143187137f607881169bf712f425f80249bf30eec19743b987720ec42324df7885611920abc157008602ea6fac25704b60aba356c6cd0d5a12b20cdc171033537ce319807e9be3140c1b584dd0a3537be33f807e9bdb1a342a886a30d7937ae0f885509bcf09440cd4dab8612379a2fac5890bea16aa33fcdab0cfd379e0258de69bd314146c64de787020cc26f2c04b028d378e006801b09ce101c1984de1898215826d1c30b06da368a6b6c0791ad9377e2208ddd87de10da6edc58909ce13226ebcdd7022d376627384071b4919e618486789baf19243454dd589f6108419f42678a1a01b41a7426584ca0a6c13340bd8076036c05e4dd389b6146a35dc5ab042a16ba31fc6c30c7d0d2618583488cbf197c324c6bb0c9108fe039834c847708fc149823a9ab701e46ad4103820611cc20b4dd1884a0d222dac45705e618222d7c5b5096616ba202c40508c9373e2c485ac9b9b162427385ac9b970bc412f4dc9898e00925d6cbad177b2ef42f08bb8817b025405e4dc78bd2179c30f45d98b1216c22eac5d5097617626e2c30908ce11a41994dc38ba6174412e843484a7094c21a4dc1812a02ea6dfc14d029202ea1f8c3f10b2136f604a80d29b7705cc0e480249b7300642644db789fa0cf6183833c9a37346c2f08c9a9b6b0c1c032833e9b6717746494db182e2142c2644daf852e11926d6c1ef0fe520166d688090b2e20126d6c5990b3620ca6d5c6cd0c6536a66cf868e8d0b1a14365863094032a0410e8a009b4f03ec2cb8a008d371b2434d4da586120e0c6d1c0410661368626485eb0b1a1192363c2b705f518ae31586c6862f0c1418b4339860e0ce26cfc6cb0d09367622c8463077d162e2f5858a9b370c142678361062d162e2c58464818316a42fd40bf817e003c0604d998bd217343044d978b4a167c26442c3858614b42f946a185de182a329c6a10ca517f623a85fc9b2b179c2fd85fd0b1213842644d9382de00fc274822f030d189e025832c8c4b002c31386249b2314941d0435180ee0c2c218850d06a1363e26e832a9b1b05c4127819a88170bcc30344038806102c2324d8b84320aba6c4c21104c135e60a48d788c1b17a4306434b86160d2a6c3c30902de01340124d8587de11926c1c4e3076e0cca321c6cd0c85276e4ee89db08c93606275804d065d1a0e35186828caf1b3432b45d78b12175a1a5c42706de0d2a6bfc3711afb140c6ba409f829a027a6bdc09b01a535e6232829902b135de185834a9aeb0c2c1a64d738a2207f26b6c30b1ad935c62408d6f8916235a6b6c511069935ae287819a820f040408380249ad3071c1004d6786160d426b2c46907be0efa31cc6810d8618e235ac6c30d69358e2c485aa9ac311ac1688d5f8bce17f26aec6cd0cfd356e288819a8d4318ac350464d8cca1b2432646078bd2181a6acc14d01a5355e2cc82bf0be1355633286c90da5354e0e381fc9aa312bc2e94d4f8c5a1b526a6c0a10a52351a6a0c2bd1a81352e13482a3040935260b98175055d351e0e381e68cb31964365867c9a8b0e742324d4380ce023c00780d29a8316642f84d3f8d560bea69ec6750c971b4432546638da2198a69dc30d061e119269cc0f70b26105a69bc2111a6b071c16782ae8d571b3c33a467989ce0cc206bc6cb0cb1035606a801501ad18be31786788c47188c35584ac9a670fbc20b46cf8da21b3a698c06701a51b6636d86d88c9f0b3c0f1462d8c5a193a697c39b077934b629382a908c9) (q (ReplayFast.packedGroup 6 0x52c14f814d03f61cfc39280250e961c8c77987468e4b1d343a487251de7031c4e483ab13113b3e14b82a903ce3b8c0a5814d1b0e3b3c778ceed070a3bbe777819d03662562777ca19034e2552776ceed036a06a450c4eed945606745274ecf852e0aa40f3814d02960c2401284b71dc6118c22c832f07863b3c0da819d0ad6293a767c14d0296361c50c8ee7029a052c18480251b0e0a7c76789bf03de1cfa775c0e31ab13b9e0728d589dbf0a5c15481e71dc6052c0a68a531dbe00940b78ee69dbf0a5c15481e71dc6294c76f8ee7833a28b2772c0e301a13b8e231814b08b205340b88025061212d41e28ee3135a3b940c28a2c9dcb0c2454b81d50e920e9c56681b50ad62bba771c45908c60c241e28ee303ae1d247728ee71dd306d44d44ee788b2118c18483c503ae1d24772899d074a15ac4d14ee586120eac1d48a8b061215b45524ee3896a0c2477181d90e920eac0c28a209dc706144c8473f8296053439f873d00493b860eb89909dbf12d40c240c188e20b440604183845e060a76ec0a502a53b6e299853909913b66187830b08693b5e27184e108253b5669f85f29da717b4768c52508c93b3e0b9817103f50c7e1f0831f07313b361f7843f08293b2e0e682009d930c2418683bc9d8f14dc29884c88b4316842d384c89d8b12ec25785b09d870e641c885031acd3b0628b8cd986860e3a65bc45b086d2dd665b8b7506b2336223bc52107410b5e23b82d684072cfc61f81af184907fe101829d03fd3afe30a8ebd8ab63aea15dc5cd05753aee17a860a9d73143c0cb4eb787ee03d275ac453086d1a6e34d86d2857704841314229857605e413e82289d2f03dc74b4eb380ea065216bc2d71abd1a6e34d84009b97063c6e54eb18b8a172c757c53b0a6b14d42644e838dae3a0a756c2bf0b3a17c274ec2d51d3902a605780a900493aae27183309d53116c1e14d55841e0afc6aa85f09d3b11ac74e4ea789ce0cba752c50b032d3a8e2ad82f503fa3a8603882009d3f0fcc07a469f8ca21a7a74ec6191d213a6e27281869d330fbc21a4e978b2608e274ac18b04953a4e03880249d2314fc6af4e8f8a8202d40f34e8d8a1a0d22745c0a10a52079a6aacd55044d3a2615181e29d0f02840f24e858b2e17c2741c5971c453a0615d80a502ab03ec0aa4e7f8a1a386273ec3a108c939ee26f8182849b0bc412682049cf3137c73bc03f0309356e2d885ab0422356a73ac0731c2d39ce26f8b909c570ff47154e7189d60dec35345d780e2175a734c4eb1cd1109e2138d669cb7012472d4e6f89d601347254e6d833234dc0cd4d8d80ea3632119c04909d208cc0c34d91888e0e62694c04706593486275804d0665328e04c8d90805700ac6518d210ad234a2735c4c1096216c2734c04d0661399e26e837d0d4d366e0258d9a8d4f011c3534e6581ca034a731c117083e359a72dc4df1c1f08b40c34d2780ee35f2677c4d7062d0dc6281837098e3042411c4c478736149a5e1c21104c52e461c0851a9613140c1b58dd28057349c72d8b910056328c6908c4719de2f0c0228b08988f0d4c72d8b91034e06cc6388c471a2f1414681c4df0a3533be6518d21001a396c5c881a7036631c4623850509be33bc6818d17070e146a677ce5b17222f7c7078cee86e30dc411f4e618a06397e1ba851a9c1f35f41ba8d169947396c0e08b90980314440cc4bdf89ee016401483c916171a1419e402b9cb62e440158b098366311a029c0531c1d00ae72d8b911612328c01581a718e12c2672d81bd172100ae6938e5b172207040158d211cbe340a015ce5b17222c2c58481c11a42137c726818700a201e4038822d19de2f7c600835d0056383e70786858d0a01fa72fc5751a51397627481869cb7050468b4e5984220bc41314e57895e35d272ac2cf1a8d394e08d80f49ca300fc0358e4c9c9f137c0c24e4d8a0a137c725c19b0332061c69b81849c9313ac0c34e47853a079a722c4eb03090d36036834c878f01b41bc808e87830f0422a83c69c8715042bd45d783f21b0a12ec50f04ba175a720c033074e2f261ed86910d1e35746cf8bc89c17017c70781f31c1538fe10882349c7b143c0cc4e3b84320fc271cc1cf099138de6e186d08c731344049803303b2029c31c83169c6b0fec01b83189c6705041c74e3188d617da717c467082938b623483bc9b5336a41ed46d180661b42715c4d5063138a614882689c4f010426e832e9c3f140428d4e1391ea044c4704ddb80d6023a616c1710a16066c012821701e91b263648c2d0352307a494c3fd1251375625283169b8718dc3404db39c260cf26cdc4110cf1352e0368d769a5b0e7404f4a25944628942324c2385e2352a602c243048a30125e4c317094a0cf236dc4f106791a5633086948da30e9c6cd46cd89c60cba365c3cb07922f22364c1bf034a308a361c50b03311b06288834e8d5f143c6e140cb80ce35d202ec05d01951aa62f68d2c8d4f0c2470f46a38612376a34ec3071ba919ee2ed8db28183179c060417b82d605ea18ac305062906360b6818c867f0c1c19f433b860e0cea328c67b0ca11a4e35486a68d1b1aa434e466f8d461a32332c6c90cc90a3e368828e8b0f1b6c2c346698db619a231bc6c30d2518a636686368c431b2c31045878d82161a256c6af09590a3e337828e801718a400546218c42) (ReplayFast.packedGroup 6 0x269e04983cf1c15235646a8086931b052c0a68d8712fb06d44aa48d58aca2612466c51f1b6122d60be81e090bf052c0a684c51b911f7e271837b07660cba3a2c14b029a37ea392c5050a350e361d387de810f021c1c686e592ea160e0a08ae2871b021c14b82a903ce1b940088013071a134e0e08aee871b06cc51684df08c60aa414f81a7037a294c53c85050332160c26485270bae381a1b4c4df0a06397c57140878dca0a5c15481e7010e0da4269872508be1164020803d082a118c1e2803f071a07643a283ab119627cc0a48845052e0a9407d88bd027e08d23a2c041151d1c96269836912d9188604980a689a70a5c15481e70dca021c1b4838d08c611640a084d3078625a40ec83a91df1134e1b482970552079c3728087071a0764231845909a60c441d583c510be127446a44d3852e0aa40f386e5010e0da40a0838d004e1c944b0816b00960dec4a784d306f6385c4b283070e8a3b9c4a580930c411d160a6805f1cca252a32ac1b50ad625c2269c4d302ee07640bd8eef036a088c28589711ba625f2310c94f0caa1884078812f12a10e364a38041007e00f47708991036a26a427f8745134e0e346e94745931a26444ce829708b20a9422f89b5047a106c70e436986d2021c35b81c1135213fc4d486e50022004c14b82a903ce0a7c0d381b3037a26544c887450332137c2608e068d6f053406c81f9034e26521b4c0870dca0a5c15481e70d6e22d41b488cd0382275477181f91303069c52748cd83822334549804d12bb06cc51548cd86b218e21b4c36903822ac21b4c46308b214246ba835306d20dbc1e288cd1dce07644e483ab07d61f7a466c639151d22d635b88cd12ba118c22c83c30d6e076403e80870dca0a5c15481e70fbe03bc45a81d910be01f42c089e7118a26041cc849f1ae1279e1a983671cea2ac24c0c04d029a03640fc8eec92bb118c22c83c30d6e076403e82970552079c19a88cd10be22d41ae88c50b020e5c24f88d58902233a466c3a9116b070456446b783661adc04388b503b21b9414b82a903ce118c0a5845908be05346c3804909be0f140de88cd0306106c0d38a3f13ce296c1d583fd119523360d38a3a8d6f06f435b48b58ad228da35bc08709fe076437282970552079c0cc88b50aaa1ada31cc3ab0c7122d62eb807d0ad60a5c15481e708c611641e180ef16760ea43ef46b78bae13fc009814b029a361c26f8db10b06271453283ab0c721aa61a9851a8b070a9422f86b912b9021e372801100260a5c15481e708c60a7c22c82a508be1aa404381fd116a06cc0e081bd0e8a160c5188af30d6e29f23a2c2a508be26444d489990d6f137c28286b91301160e22c84630dca117c35482a9053e021c0fe88b5036607040de88d5078a0804013801100260a5c0f381d90b061adc3a283ab1dea0dc4543474583b23be235bca9307561f7c072857a8b07160c54984d118720eac1ac86838d6e1a0c18b458389ee0c1c0ec851d0a0a233450e8a6509be134461c83ab09921ac43a285830c45233628282a508be37a435c88cd09be2606264895d83061642466c33508be10ec5108a03146a0eac21088cc91ab004400982a508be01344c88a2b143a141426e86b9099216446e98b0906a60df45118bdf167522d6154829f010e07f422c846308be1aa4372801100260a5c0f382a5116a3b944a381d91df60c4439281b5036225c44ae850509ba37a435c84c912a226042c88dd316120df41c08965086a25a421083c911a93bee772894703b20a5c15481e708c611641e2896107563be642f848b11913b96154829f010e0804070814d05520a7c04380d3040138761fe8223117d22d64bc88b5036204fc53e48b592f200fc51847258e4a013402089548e4b258401f8a20810f1c9404388b512aa3bbc0e081990a0a28aa45ac0870e4a3bbc0d981b5033214144b840d181ca0342043c725010e26440da819d13521d2c4ca473f829a3b92043c45908c61b9402083c5052e0aa40f387251c3a3b84020808714420eac45a81f10e7e2862043c041036a067404383ab15261d2c51f4087810e1f7a70eca31036a067470e4edf81b2276a392c6e5007e1c944bc81a70382387652b8af30e9714140cc472588b2118c0a6814b1b0e0f14372803f052e0aa40f38725128e069c4ca81990a0a07044d44725829a076439283ab116a1cfc06c8ef68e7f22d414f81990a1e1834469854f11911c964b081a7147e066428281c115251b9614b82a903ce3b3c3a582970552079c0a5829f029a3b7c77087470e4a08040fe8171004a0c2439f8ef501ca1b9239fcee1061226b45168a97074e1b9456680e3036625d2392cee10296053439f8725160207c452981711c391c9639f814d01b2052c0a68ef702e2009418487249dc33be477089ac9dbf1d2c14b82a903ce118c0a5829f08b205341e28309004a05c40fe8ee31dee1cfc77c8edf13593be60ea81d914593bde77b81f303de295a77bc46308b2117c4e081f113b53b8e0a680d89dbf26544c4899103de075c39f4ecf82960534767474b9dbe0a5c15481e7029605343a581d703b22644767c18502de12d4012474b852e0aa40f38ee31dbe3b3c22c8463078a1d2c6ac874701ca3bd23a4c2df05f51d1e0a5814d0e8e1d240124ef59dea0ea41d2899c9deb268c1d58a8a9de703846ac474b8552))) (q (ReplayFast.packedGroup 6 0x12fc39e870b03aa0294511875b1c3636720c1c02d0146009c319863106a63bb4231845908be35f40c14633829605341848041004918c605382a9005a0a5c05181e1004e118c22c845f077e3bb431883790307060c52146319dda118c22c845f1afa279c0c1c19d1449029e05180a6805b028c01680a7932a06744c8402d853e0aa405381fb08c6060c14b80a303c200b4013808708b218c433f83bf0c660e9c34286b703aa2314044838c8d6f286471089bf09fa0f2c04981ef1c191a160a5814d004a1d1c34287868cff0a7c15481fb0c62052c0a68041004a129433f468583aa0f2c4df467f9de21d62318c14b029a0d543198041004a18c42b18ef70e7a1d7c0ea86ca8c6728844e48a3f03aa0f2c0f788b68c630a5c152835306b63aac5158adf080e10240ea8af713ee08f411187408307029c0c1442783aa28820c1c2a90146021c231845906120efc016829f03f6060c21384a59dee158c77640a3805a009c04384630552052c14f8459029a05bc6c3803f077e009405180a703f6060c2138ef70ac6129452789c1147e0d6c1e5805f1c8112960f781a913a9109e3ae8761074e0f2c4e44183932a2624068c3cb03de1d82053cef3004d028e185802713422a1c1d386f501c20c2c52182a9053e07ec4e681ef0eb901560b7803f004900b652380270296116422f814d005a01540d4819d034a2b2459d8a6d02de361c01f8e5b1b26009454589ef15aa106c1fe876303de03844e840578aca2b6a02ac2a9053e03840fd402d9ab2291c4d180270552052c14b829f029a07ec4e881ef0dd21b9c012803f03c22cec0ea87d6804f034446a8027014600b4043856f15b500b6213802d00aa235406880270146021c0538183094a0e9c4d080570229129654383c90ac62a6a0c1c427005a029c06888d5004e028c04384630296116422f814d1b0e158c0c183c9036628c208ac115134100b60a5814d005a361c58440a7884e009c05389a106ba034404388d50146129427b8a5a894b016458540a791aa034401380a300aa0e9c0538427150e0d7404385630949029e21380d111aa009c05180870552052c14b814d1b0e07840a6814b1b0e118c22c845f030615bc0a6814b1b0e0d7405381d5146d029e0a6814b1b0e231c1c081b3144d001e1aa803307b6390434880070c52029a02ac055084f009c46a80d11cca028a02ac02708c6052c22c845f029a01541ae8363150e361c0c1c1b314490156068808711aa009c051814b029a01544d08059036626446c38b09133a158c5e48115879226c202bc3cb0d6e262202ac1b30052034446a80270146118c22c845f00aa289402c81bd0d0a015a02ac0d111aa009c05180550052069c0de8a4314d214140cd8de91cb60904504811513d9015601480590d0a015207cca9b0306272202ac0d100aa235401380a3010e06f407c41838bae28fa07cc059029a052c6c380290306109c07c86311b6e0cf46ea8a3e8c630f241e5856308c60aa414f845908be05340fe8ede81f301640a6814b1b0e00a4282819b1bd209042b184a51c820f2407c8115142912965ef8a9a884f01646f7418380b205340a58d87005229940d38a3b030637ca18ac3c907b5060e6ae8629062e188425289c5067a175c1e48a7c80ab00a4068808711aa009c05184d903a6075402a86330c6218d46ae8d9f0c6e06f402b8563029a052c6c38ecf00920c541ed83c914d22a1c4f681831c562aea18aca9b01f229f471581831621015e231845908be289450e80591dde37a435c8a030d3a28d202ac0d111aa009c051831500b2015c02a8a43141237a41bac1bd14d10c56014807e81f328c453e8e5b13fd028e231814b029211640a689a912e22b24558802906ba0c1c02c8375084e0754515816f1b0e0efc1c98a9310a61dfc3c080a3004a01244fb8df31aba189407c8314884f26a44b88ac915620dd402c835d0052118c0a5814908b205340d98a2b02de361c1df83931526214c4628781004a01240be89f7120a03ec03f867f06290dd60a5814d074e3724549402791aa0dd44b88dfb11aa03441ba8ac912e205340a5830b130205c401280270a222a4c1b181b3145601244fb84271422398c120841c884f14442138ade9cc70154078807f0c621914731411580aa03c403f86310c8a045c243811486eb021c6be83750ade2baa732ce0b010d397e09081469c1715bc4c249819c1626040438e1d89b239844b64e0b810e260426c81a71cc2292a52dc5631361279e5238a3f14320e9c0ea88c4930323544c040d181a223546b9897113e60aa414f8a5b13ce08040d38c01149d296e1b78ade81a323546b989f305520a7c5588a5b01a1381e0de8a7481a323546b9897113e62bcc4d4814d1bf62a4c1ac89a701a227526fdc14b029a37266c3895c930326044b84d738ae2021a584c029005e267252dcee7040127ce2b38086805b00b40148990931b25941ab896091ab23540a5814d131a27cc6c38a5b06ca0d9c5454a5b92d20d844b049f3838225f24c6c1c1131a021a4f3c2a9053e053406c8d73047d23560e088d4936b13042a3498d8ae6261246ac8d512da06a44ac85111aea111c6b348d591aa25e44c6896d128e144c0438965134e252c4da8573052e052414f80e5093a05a40a18302936b25944bc8961128e118c22c8969077e0e4c1d383c9124d) (q (ReplayFast.packedGroup 6 0x26b40228297054a01b455a835b06aa2bbc54b8ae309be30ac6f1818709a7051411c4055822226b4022816f029605346c386550049014e0a5814d00a6134c4ba806b00aa361c32ac30b152e0d5455a44d380a6052c0a6835d06c62ad454b80791b0d014e32a807100d601e4269850500a639cc571405393b225d455a8a97005e014c5808569161919fe0178e5b045e27ec5828def1c55134e26989748cab04444d6804502de052c0a6802506162ad432a89d907961e0c0a6814b02de04444d68045004a118c18583d1156a27641e584591b0e0ef46df80e712ea06f453c86b9005619fc6f483928cff0c2c55a845f0876284c21087948cab04444d6814d008a0f4422c84630296361c1de80dd1b7d0446050811113b219fc32a8685834e25d233fca5300e2009a32ac11113b20284033808680ab052c0a680548223028408889750caa0f2c55a806d010d195632a8a5301860f44231845901420f0c154829702920a7c0f381fb03de212447780a5116d19560888975014201ac043411181860f44231845901420f0c1548297029201f431c802703ce03bc03c8111156918e60d38a528c6708b420b44c3889e11141a4411187960442051c0a3004e01c403384c3006118c616285f2898703e425fc56f084d12960d38a470792290a213c1a714c10e360d38a568147028c2b88149084e05a424e813f071a00c2213c0a30ae203b40188143071b070456f431580f230020c1c6b9086d04463da87e1014a2092051c1110a5209ac1548149053e009c10080a300d6379c077860d03060c543f687af0f82083415b82df0fae14fc76a87f8862b118c22c845f04161f1c40e80c70a9e276a0c1c7f3022b082c40b40a38552044414f8201027e00c407781a71dee270452b80a3148d044608881430aca159c0a48459094605a4013808101dd0446013856300ce01c401880f9834e070452740e1850e0c0a053c1bd147500c6013800d05520a5c018894b00e203840538e0b01c3009c018894b00e203e44ac4031804e00c44b2807912b2038407cc1a912e1038601889651c3a009c018896500f20aa40068297014f079c7278eee81470f343f940898766079a018c0a303e625e401889550caa251c4aa81d5052e0aa40f080c312d203bc1e587e08063022405181f312f2009c03a895112da0c1c4a3809301860144053897109e204dc4a780f1006203844b480ef07960d6c37b8db281c3028c0f9897912da0cd44a3811101c1029e013800d05520a5c727856303cd028e05382a901860a7c051820112da03e4088c027001a0aa414b87df03ce391432a895481f3251c05182a901860a7c10080a7066a03864b085670ad625d44b8898d0c71029e01380890146063c03a895112da0c1c4a38093018601444b480ef07961f2c37b880f0192044431e8625026e00c44a740a38186028c4b480ef00ad028e013808900ea25444b68307128e024c028849d026e253c07880310146189431e80c9079e25e42b6898481471d942408726811325b419a80c3004e04bc03d405787961fca016c4b5096e0092013c027005a00fc02b81bf036a04fc50e402d80ae00b401381bf0112023c1c4813f14e1022601680ed004d015e01380570c66022202bc05702de05c47764089811227cc016408980ae00b4013808701123bac02b8af305520a7c10089d503e6015c57989a9005a009c15482970e7e30040cc89d515621d141e7803f03c228ac0ea88b681132bcc54982a902960a7c22c845f029a293c0fe81f11dda0694272803f030e29d40128d93045a2bdc20d89f707fa1d8a02bcd73005b00b40448057010d00b6013802d02e218cc053811501460d6c1b08a8681470454053802d0112142c0cc81ed0146152401381710c6606240708a8701f213c402f809307963832070c14d029600b40b880e1004a028c2318459004e18cc1df83a70dea02343c040e1822a029c043802d004e05c431980890ac6175c051803f01c20e9c36886810c6e0f6c0da89bf0796288a08ac02d004e05c4044850b029605341858025011635d2070c03f0305029e04380270112158c0a08ade8147022404380a30ac626a2051c02d0112175c4c4802702e218cc4ce814b029a0d84051803f004a0c2c4d083cb0f06023437e40a3836a2642044c4a5004e00b40b8814b029a022456480a30616009401f81b51675028e252808915922b44013802d02e218cc54589a3029a2aa41ab89a701c22742044c027005a0aa414f814d011200fc3a284268113009c01684a50146118c22c81710c660efc04382a9052e078405381150a2212fc0c1838d011235d208ac46308b20efc08a88c903060e9c25f4183952606d45104115822a060c1d3838d011223141aa83611561060e54383c91535029e0a5814d004a1d1c25a84c30a8e1d342bf83d30c321d3a051c1d3014e028c0c140a7807e3b3a051c1710c66029c05183611352075451540a382e2117c18a80a30a2212fc0ea8a2b037e287412786b91ace35d41bb8436862b18cc0538315097f3ba44c8431583aa0e9c5158a311c6e0c52252c027005a0aa414f814d0a0a109e0cc820101c3038406941839346075459d40a7884e2672003c3a7000d00b60168d59005a038401340a388c6116422f89a103aa2892016c0a3010e1294053829f055207ec01682970146078401381490306) (ReplayFast.packedGroup 6 0x14f42ff41f585c61b6433481f50cd927163558e22938311bc1de49bf8a1a174a181c2ef060514ce2a985329363117422b84148e1714fc38549ad9a7a0bea08ec11d1b9526a60de81c1034e313a4d3c1a5168d268e162815093432e340da8b42933b0d5c5b4499996a206a45c64955858a25524cac21104bd2566162895880f701ec0f0499192be06fc4b9498d8b5608da4bac97516a1262616281510ca23a0a1fcc3f908c90a36162828c930b05fc29a498180d638f24bec06b03350c0e30b830290a70bd44294979875217ca4bacb4303462e324b8c2b90be118062e6860c83eb07d430045338a66311a429c55f0aba214a4b4c54103c924f6245893c92cb34ec6ca45fd8a7a17f24b0c60f10b925761d58c7892b317cc6a786e492ab1b3c32586e50be602842948e54851b1b3c32582cf0c6a1b942f982a31d15092e033808e820711041f7810283eb0a340fa824a92a3052c1098d34929f0b140a88d4f1c450f861f08e4280eb01d40cc494b8b5608e24a3c2dd05be21a2482c27510f51ebe151829505521eba47ac2a3052a08da479c0ff004923be10a859091ab08dc11c8049030923262458798918f084c01248b79c660e4a429c2cf1a6a352410a84c8909311bc18d873f08251d3e2e5874e8ecb07f43b282009003011c1cc47af9a9238e4157478785be0b6c43d476385ba1d8a3c0c07307291dfe03886b88ecb01c40cd476385b623923afc215055d056e089815a83d307a411e475d855e35240e584c884570b3c115475b82fe07923acc047066516362c684c88457078c11582ae8e9f1714264474d85b634fa3a3ce2301ee164c20c47458396149a39fc45b07791c9e084841883d30a8c0f4470b838e078a2acc5550ab2132237ec3551c8118fe23a863e85770bcc15d46f786ba2f7a374c2c11db91b961628152871b01b41c64039807233ba214c0371c550976214825c8d97137c0c346c18616374234ec0630d391ade1e784f703e637fa354cd1b0bb6177c64c4685809a391233fc3851c4d195603c86c08c7f179c1d983ad1b5e357a31ec2fb1a7a3b7231ccd811bf2078231ac2c50c961b3c0a88e971c4518a617986088c4311a41f184a28a8b07f410080951d2514d61678e89046d12fe15c8e84894b15040f344278a8a17f21dbc3af076e11921c6c37300a90dd627281dd030903e6035850f1cdd0346596819d1655029e0068d74812701bc06c4083955a2a3c1aa8ac480ff04ac21b407b8a8202ea018c01b1b7100a602980a7006203e403f8583004e01e4053803100fe160c013837501f201c403a82a9053e117c0e08ab11422275404180290c720804579843b15f607cc03d408395620f3c1e58af30ace2b2203fc1c112b900c60538083006225c42c1897c8053147c05382a508be03e428583751b1a07040d98ab113aa2844515830700b213942c180271352006c0068029012636c40c38185045a08bc0e989f70b2203c46f381ed019218f431f86290c4a1a2431a86210956034403f83a315260d4c6c043758382381a053c5630caa160c0418031071a029c0de8a7c814f020c32a858300620e3401380a700f20dd4213853500e212fc1e784a48a6b140426c86a8897f06f44e244a589ee020c32a858300620e342528029004e014458544a5837a26621c6c4270a0212fc26c86550b06009c006818700a2020c018829f08be158c70f856f0c720e342b880a306a6182c14085d5068a10d42528b91034e26545238a431c8228fa213c427097f020c32a85830062009c03a812d014d109e2b786550106160c01884bf0a0a109a053c1a7014d12fe32a8583004e003472784d9030e006c0418031053e0a9429a8263097e0aa414f8071032e158c100453582de1364152845f045e164429a4583808a160a32ac0831c1606cc2b78a368c730aa414f8de71d421ae22c1c4e503be0612041c1410b0604fc538865500d618e40358149029a009c0418dbe8cab0694525463981ce009a2c1c00d0076009a1b4c1f7079e384c433410f87fa23ca016c14b029a00b2041c541017101ee21088f480a701ec0298acd021e2bbc1c38ae280f71b940e08aef00f62a5c041800d00a62b3473382a9052e079c0d98e4f145901ee0418051001a01ec1b4806b12ea07040d981bd15de28b453c84df0cfe061a1b4ca530b061a1203dc58312ea0d941ac8aef156a2b8c32a80830036003403d8a53034228b2088c7d9014a2002041c08315de043e0e086e4810f0aa414b8149029a02ec05f804503c5020e0438053159a020c6bf8ab501d635644ec83cf0ad62c02068c3590679020e0298acd010625d46bf8ab5004e399c54b835901d6207a041c08700ab03a401d808e80a70f440418111135a014c154829703c6039c02a408392ea014c0d98a2c80f7052c0a6817100f2009202ac463029211640a680bf0172011c1de4053822226b41e88463029611640a6804500a6294c02a8d87077a36fc03d80db0d0901ee08889ad029a01140a5805502de00941858ab500a6294c154829f13b207ec068405580aa020c50940558c722ad402a805314a60aa414f810f06d227641e581fb00f636b21b4c06706d1020e0298a5300d21a1203dc2a9053e030c1e581ef00f607ec04188ec8c7301b41b4c97500a618e202ac05512ea0d741b38ab506d22bba32ac4df1cc1015602a83530222)))) (q (q (ReplayFast.packedGroup 6 0x27c0f380250e3a06021a5ce53069636b44b9403d85561184153845d01c603a404f8025007a03d40988ae09ca705bc26f8a2686970d8c1a98acb15c20d2c729841d1cc3069c5284e539c6e0a841538d6d04d139262b68ac29c8b36c42bd47598bda17ac18587589c8315b44c341f98a1617b42f483cb0ac207e44a64c679cd210246334e398bd617a428785d09c6f17ac2f48e32937f17ac2f489be9c67143421285d09c57176c56c4e27957a176c55f47df809a0aac14c87de9c4317ac2f3822f127d38761808dc69c2717b415582a10bd2142473a81fb0ac11f7e73887df03cd38362508ac69c170d8c5558e078aea2b0a6ffc575130d289e2f685eb0616289a6f3c4eb0bd6179c6f34dfb8bce176c6c68a81080e2a6a6fccc671cd137ce1d583169bcf101c2d54de386be0d945444de195c20d7c4b74dd585560a840fe85e9148a2ae412281f111c616ec4734dd1958637265538359130d36fe5488361158d36e621a85d49b6b36d41ad8361151136d65558357151935ce6b98a729b672abc1ab8a909b5f13a42d54dad82822b826d0ca6b00ca28f26c6c5df14e536162f685eb02de0c2427584c89ae7177c5744d5995662a541ac89729a9b39a41ef8d20973f075c5cf4ac980d62b22699c4e7193100061aa83a509a20cf4000831690a717a44294a1184ea28424f7c22f13dd346e6998cea854b0a9414f825e9807346c675421d843a087c6014d3397060d646654d1b99960d5467e4cef89fa36d2341c3ab00661a0c61c46598cb20632320c2910526190432a825e98a3119c2094c25984a2cfc5ab819f1699309662881b703563092628cc2f0342314264dc46f08253266233843d1a653216108828318e11a4e166861b0bf919de34986769463140c1a4469b856628c22cecead0b3a1a6a0adc2e502b5276615480290a520a5c0f3454593b215125e4c3551791054e15b815298bf06d40ce8c5e930b136c4c24c7996be0d845be4c4b846e366c11a4aa995522f340f88bdc94f3084409b812f047226b6148826282a726b40a9471d81fe29e238bc7170b2e1c724d3c9a71896069c5a949a7837a269a4e0c4091381319e2038238988f11fc24087d49803353c16146c785be1b1a5efc1e502fe146a5c8c015001a02e23acc51109910eee1dd875896ab35ac21941d183a2149a5a5c1c1037a31f41ac8c8496932cac596cb5f165a2df21a7c4af069d2cf614d8291046d18f60b78b3c87e71b8c10386e6824b0fcc09243f1842a0fc2160c365196907a6160863c816f02dc0f483c0932326440de81c114ed2d1e15b815296572cac660835919c52cf60b981e2965b0d5c5b54b2b86be0d9465646bb89ce1aea53cc3f714f12c460908994961b2b442bd4b0b89b6137c11b4b0989ba0cc2582cc091936092462641e9809a07a2580c3010c3d26a616885a10bfd084e109858a87f326a41fc81a9037e2d121fcc9a9169606945aa421384260fe24dac4b313690fe6153821507f102c6058802495f70844179825e95ef139473b4a798426394a116c22d14f10fc62d183f095e70a6c1f84aef84161fba3aec2cf0eb92b8e1fa85c3086d25764ae8c8e95ab335c67a835f16e52b46271832a8eb3138c3ac458b826e050c2c548f385360a4411e403d807a23ca43ac27f10e9013e082804e810f021c0134acd80da2b2601f808e957700fc1254ab5956a2aec0d181bb16912aee59e81af18412ad661d8b7d0342318a558c4e70b5507a61678047009607a2549ca930f8d2ab61518295047914d6167817f09b6078c29a82a3026a08f2037c06f00e226523f6c14308291f5e3eb87ec94f336041178418918f352446382ae8fdb29e43f64aa983e607bc6334a9b897612bc2d5498d82de05d44c64a978f82082c3e3498d898e12dc4c644bf897e0ae469f4a938f7e08243e0487584ee21d2171c2e31d292a1e11c8589129719b44a546938d2612423ebc20b041a1f5a53ec2b505721f9a53cc2070fb9043600b800d021929b617082df1161291e2388d970bf517ce162864b0d9e1b942f980a1148d293e2cd8a4e927f13a42d6490f94da24fc4874a6d8b3229b253ac00f001a034a2c6cd3b0b1a11922ecc5d90c11055615e81548cbf197c0c64a6d8b2e242a534c20f149d089e159822694cb0fd42324a618a1a368252dc4bb1bc1109e16a842694af0b541574a4f857a293a529c4e71ab5293e4fb8a129497373420b493f8b3624fa523c52903c9290e2e68dde9203290c48182751201290e13d8271122128fe1078224946b0acc51a41f5841e07d251dca131a9e3ab24fbc0fb13ed28de01d80ba8b7b085c13141f58b7a07d251ac2e1146309ec17d4a2d8a7a17da515c5890ba518061798600944f140c2644a25831e07ea511c217055d288602286ca943b137c0f24a158ca21b5c6a04a13857a03ec0a84a1185b60bea501c2c50c961b3c5014a09895e16b2501c6e51a9a17ca4ffc04d1c9127ee26d85ac93ef193411349f383ce078c4f7c0451cb927b636489ed036a06cc5aa49ed83621b22021c045008608d22d4c2d10b5211c42ff403986a600e24f3c343072d276e26f84db047527660b9817103f927560338dbc93a326243cf475f8bd61d7a4e6c46f1b0916562ca862293930fdc232458b847219b42c585aa8f1f1e3c3c880248db31b3c742466d846a13a411c466988ea) (q (ReplayFast.packedGroup 6 0xe261c48ae084bb04f4471824700aa17ac15085e70bd20a9c12e8a9515c229dc57c8afd09d208cc4fc85ab006e0fec2568af109a20c6433e8d9f0a9a29440d58cef12e6107c2ca454d8bce13a42f5854c895b15cc57f425d84ba133c26684ac84bb097457384d589d218ca12ec13d09aa08cc27484f1027a238c02a85eb0bce153c5418a6713d600dc2d583fb063219f46cf85d504ba38e4503841f00c60cfa2eac4f1066a015415085e9054e368451e833f035e107c4af85958baa04c412f454f838606b42a7814112b5153e27485eb0bce05044c1854d8b56110471c44d5837e2a0209ec8e3048e1984710813d15f22c644d88a5d035e05144bf413d8cc2238c09e8953163904f63308e21048e015434e80d7027a27e206bca9509aa26c4528806509fa05b418384570bce17a422e80f707fa10a420d867d01ae367c4738cef1b6e141c20f8af50baa09040c6854f0a9a16544a1469d93621a740e0814512b526c62f585e90a1e09442e9469d8d3a254e24d8e1c8d3b06240a2869c91cf17ac2f485d10ba6107c1288cef14a11986471824715d22b844a986710cc1238e4738143048e2b8447388e312a707044b748e7848e239c6c68ae091cf091c1c4c141132103a626780550ae615b453d899114fe1a0c0d48389133628f40748ac891c7364c2ed8ae68d3b261c0d78a62870f0124707436995fe176c58d424786d20e1c12384df00aa238c3198a9115ce1a744fa8e5b0bba29ca34ec4290cfa367c34e8a0f034e06f45268de914e5238e1b4838708ba091c19a85eb0bd2238c35781a71499238e2ba8b1c8cbb165433e46338bd6179c11989b10b550da612385751a0614141a3c1a714c5091e2b88dff09be0cd42f682ab0bd60a8422e803f071639e42b582611576023c0348ac9040a00c4280824684c30aac14c863280ab0d4c02a836904c236041a384f30aea3722279c4f306ba0d6454644f392d60d544b1434780aa0d4c1308d81068e0da44b38e0b151109861b48055068e0d4c1308e6909e612962308457077e160c1de426184c20da402481090d9509861b484df06a60a6422b85e70bd20a9c22e851b09fe12942c18a210cba399c2be8261082e08e424f8b0084c30da41a984df0a3613fc280850500aa0d1c15082a708ba08bc20382610866238c55f8dd514d5238e4b7835d158d19761b484a50b0601541a3846108ae0ef4279c5751ba112962308457094a1a141df857107891296155829909490da61b48055068e0d4c14c82a71ab22acc4ff8e691bc2101c204838c86d301541a3835305320a9c1b489ff1cd2042432e835f09e62aba32ec10906d20a64153896f09e7101c1c6c14304710da66f1896706ae258a02ac347007e01541b486cb13fe0e3455984f31b6518ce07481e689e701ac5228145035a29aa1c6c36913fe00fc365805500d60d1c1c68a95028236ca1c6c35709e50da6150805500ce01a4035801b068e17b415585eb054e05bc0408369139e2914505838d1566137c26481fb0a0207bc1348abf04921faa1c6c055068e01ac52281ad14d605141c6436980aa01ac1b483570cba09ac0d68299054e2934520813b0c65197614c82a7071a051409d8a670c67376411c438d868e0d4c22b845d1b6629cc7348d930c650da602a82a100ce01a40358347055611740fd838d09e6140427f8247887604fc15082a704d2091c50281a5140d091e12389c3034a271a123c369147a297c52c8421048e07cc471436986d2069453f44f3827e29440d28a76871b015400d85ed0bd605bc26484df1b59015601f834700aa12d40c38353011e0c2425e80ed06a60a64153834b1b6a13cc6e98ab3152a0d54565405586a600fc04782ab08c20a64153865d00aa239c1c68b1313fd239e01f8353068e1184155808f0cba01540a0834a80ab0154071809e8cbb00fc1a9808f054e11740b7802512a603b41c6c353007e023c1a382ab0532239c1a5ca91155e0d54563434786a619741a5803f00da2b3418582ab08c205bc1a3838d01c6027c0128dbf0e3a352a6dfc2ab053206040c384e503cd254e098813b01e90d1e1a983470cba0d2c4a98dfb028236fa6fdc3530cba0d2c56682ab0532239a589cdd909e5254e5668e5305560a6454a88e78d0a3a3c6c0465d868e394c32e8a950fbf394c0b784eb0eb2398232ec34706ce19743428d8511ce177c2ed8dfb1c422b5c3ef8ae691cf0c2c0b784570bda118415684eb14c21a1457487df15b119762f585e9152217047198aa28b83177c2ed8a671c422a822a5cb150bb62c4a256ca990ae62a9a1a5c16f068e258c275830b08ae17b423082ad14c2260c729897306a639a44b784070bb625fa1a3c30b0bda0aac23085eb055a0a8422b85e9054e05bc182834b099e0d94256875914c2132427785091c26014403b807300da0d1c4a98269040a25344ad898312f609240fb816d11c62384473818d0a96170432e4e1386960d940b784ad0eb20d4c1b08e131ccb06a44ad4e1382de0c2c3ac82ab08c20a9c22e803f159a06143308131027603d401280a9013e038c0d48a488cc306a452644f38276134a256c34b06ca0d4c27484e5095e133c182823f1cae014403b807900da254c4ad896f12ee25fc4a684f31c2625ec28e81f7095a38dc4c144ad82da161412484ad0cc20632731c30b0556118414c816f071a) (ReplayFast.packedGroup 6 0xf629485490006001e1e8857a80070004001803d0a52014406480d71566001c4b940d79ca6259c1c58e790ad6098402cc0591571032602880030002032406b8ab281c713bc27f85010a0a2ae455f8a450a3a16140b6862281af000470340c980060144729807d1322069c0648a5080a3014400181c10002035c0038e4112f5035e7248ab880b300fc2a4805505560a84564824b148a273c10281f70fdd0146001803d0a520164028803f00da0dcc56680e304c2398c1a7818480a301440e0896281931174288841d00f2093c1288d751ace0dbc21b40518006016401e84cd00aa1a0c02f81c1129227bc4bf80510bb626c44c1405f8a26264202cc001037e06a40e08a6b148a259c3388d931c4d00f6000803d156e15cc561403d82de0c2c729805915e213943ac8a51034e25cc01f806d06e62b3401e818680b305bc028875909ca35b41b9813c80a306a40e0895b000f0dcc0768acc800700045558e531596000c0008aab1ca62b2c18585ed08c20ab422b816f09d229847108ad90bbe29ba001cad70bb62b6471b8ac68003000407480031596001c56b81c1037e06a44b58a6f149219c47154007838206fc4b58d9314dd000e0748001095a137c000805101d201542f682ab0bd60a8422b845d02de2b3c0018ad309ee147400384c90a02141456c8a4900b226940fe81f1034e06944b58a6f048e364c72d89d315ae27c420d83cf021d01660b684d1060e153433e8d9f0c4616e467740078026393c00080e9159e000c569851d09ee0144268830700aa0aac14c84570bce11740f3800714de396c4f789f108362b5c1fe84290f421b7432e400780360aac15081bd034a25ac524824704021d2a001c00101d215a456e400180a2015400380030ac615a402c83a50002278c2eb834714c6261c0d2813f150901662b48b0e8007014400183a5074e0164578858313550166003805100060e9c02c85830aca26ea02cc05100060e9409e81bf035229ec52a86711b2600ac2ed8b068007001c07484a500aa016400185831356035c0fc898a80070164003805101d20cd402a825d15e226ac00089d70bae29440d381a512e629dc06d863315750006268805f07960f6c5e486910d1e000c3598d5d1b3e18ec00080c90952081c297425d800e016402a81f904ba0f2c6d485c084bb08cc0e081bf129a271c3388d9313c2176c4ef41f981d20cd42eb81f9008a06a40e081bf12b628f403380db0cc107e60d4899681af0cd419c405980b2014412e80a1000e03a425280550b02035c0e086d1037e06a4340863707b60f742478dc70676175c28581f9138e25f401f82811b7d0cee1808a3c81af0284155829903ce17ac2f48af113ae13442a681d90bae19f44698a511b3e33bc20f85bb0d7e2bf202cc0070aca03a425284e5000e016453181a714c606a44b980550352069453b8d93070e2be41b489f901ae2bf212ec05f07961bf2119c9d70352270a02cc5eb0bae23343c483cb13c5001e02880e9094a17b42f3816f04660164581858309ca151c4d981d3074e001c1e589dd04ba25ec19d8af5037e06a453f8a591b2619c42a5433b8ade2c5a12ec3350bd611740e081bd034e2bd453f8a591bd214143bf843b142e3abc58a84210f190166119805100aa13441d2825d12f601640178def062d097602883a50a5208cc07484a504ba15ea19cc3cb116e249a12ec0550bda0aac2f5829902de137c73c84fb079627740f3824780ce036c6de423381d21294028833504660f2402a85ed0bd6115c2f3845d02de09742c184e50a8e074c19d83391d5e1e0c3c48393074e06fc4cd83871b26106c12389b707fa1e4a19cc0510792160c07484a50bda179c272854703a60cec19c83a7037e07040d4899b1292265c6c9850f136e176c4dc4339879203a425284e5066a0154493838f072600fc19c81868677001c4d5433988c20ab414c84570bce0a9c226858a84bb03a425280510af608ce1e484f700aa17b42f585e902de137c19d84c900621e743c483a5074e097419e819903da08cc19c841f0b7638e40154233874a004c0c380550bd6179c34386891aba36ac2a884a70a562c1c11985ab1c6a091a295c5e70f3601542148597048e04243c9433d85560a8452a81fd03e21d8219dc3c90a0a137c02a85ed055617ac150816f0a2e13ec1d283a704ba29540fe81f111d901462ca8a9500a22a642b78aa680a303a4546854f153a0f242a78a9d09ee03a419d8595152a137c54684a500aa17b42f5816f09f614ac1d486bd133e19bc04a833d00a201644b180db01a5153e19d85d71482069c0d285d48a57165454a84df01d2129402a85ed0bd605bc27d852b09de13fc2828a9d148214746f5452b8bda17ac2f384c900621e6c2958aa70ad22a7427b855103da07c43a58a4089f7249c3c4854e8677165454a80e9151a01544e583cb06761a74344433b80be17ac2f4833d067613bc27d841f0ba22a8a34ecdab0d6e2a742b48aa68b2b06fc0e081a914ce258c520806b0d721652330c08f0c6705141c745d594ce04fc4b145c180be0f2c36d45958b822a8a2a7c517099115360198df2895b15bc56e425d8b0615bc4dd4247874a0e9c4fe8583131d04f60e0897681d304f412e84ad01d2178453940e984ba12b42a6813d048e17840748a668a9b12b412e813d0bc22a12256c247027a))) (q (ReplayFast.packedGroup 6 0x4c41e882490426017c0df847d087e1e4a109c1ab07a21124109878a80bf1e7c3c8846f00bd0926098808901d21b141fd85ef096a13142d5823303560f4416283091d0a1b5431686e50142092402f8d9d08ae111c117c98901ee165c51d83d10616006c0098309037e08bc3b887a30726144c2f285e304d616dc2dd85bf04761e943ba8e4d05e63622124c0230036004c010878f08f6111c3c64233889e06ae1e8830b06120e440d5808d0465091e17082fa846713142f784b5019216ac1e8821306121bfc37a8597026233545508a9f03f106ae1e88309061606ac1c8822f811a1c02109c46900bd07e624c8d3a83570f44184830b072206ac0dfc47d08f61e520d5c12b1db1060e162864b0d9e25e437241458c961b3c3a389a2827b0c24185813b811a0e42044c0e3011104c61d383a512b1043e6a7863081d3192c36789a307fa388a071c1650de50326184830f08ce032420a80d78b2603dc4a740c986120c3c62840898f0a11f43c1407d8936124c028405f861a0c2476483bf0a5202844ac4051861200f65528aa71a7500be01d8800800f10547538416800706c46464001800e000c56380010d0a00f40178007000227fc1178a731b020dfc1be896f03862b82017c0010d0a001c01784eb070e115c22e84171a4200f61da83b3007900be000868505560a640178d21076a0222017c00113fe0a641538c70800f00044ff8299054e050c003837b18cd001e0178003000e2b2a017c143000227fc14c82a7070230ac6fc4007800600bc0038ad6805f379c00040078286000c53780011b0a27fc3428299054e164c11c84091cd234840038ad30a0e177c56c40078a2615241f04003800227fc14c82a7000e000c0178dd90812134a017c02f00023614028850f0a1a01f40034051805e35cc0284057858a34fc318402f8006001c00084eb08ae11746c9802e8007000469084eb000e369400180570d0901660d481bf14790146003800100a20e141c18ae080a3001c001800113fe1a146c08e6900a2042414c82a70472376402bc54115c901460008e691b02001c275845d1b260e1c0a28340800f0004003805100ae1f7c0008d851566141407140578382014600089ff00ae08bc003896712fe394c028897280af001c00084eb02de015c4b38e530eb239944b94057800e000402f87df037a29aa003c33507a200046c284eb061217b42f580070a0a36c402b839700021a141e88e431b01015e0008d85000e14144c880570002001c6c2850500aa070457f4057866a0f442f68001061217ac27580071b623614282800313fe1a1414c85e70bd20a9c4bb85410afe360469083970892101c204861f060208e202ac49f1c39001e02a80011b0a001c02b805909fe398202cc003034e295452c85830dee265a02bc2ab0542256c4b984ff03fa25ec1e481f10a2e23b2003c1c11cc9000e0008529061213ac0018059000e25cc1e885ed0bd606a4722895a800f016400086850a520aac14c81e71b0a035c003850b00ae03245594057800e0004342852905560a640f382471b0a142c02c8057079608ca02bc0011b0a001c283850b0d0a14a4155829903ce035c12380e702560a8415581fb054e117421d8269101e03a402b81ef0f9620ac0898a0481d3270c4de824913c1001e2948059000d035e000868506da2b3405a8d8080b30004342852905560a640f380031b0a13bc02680551ca613fc280850501ae0e1433f8e69016a023c55d80691bbe03a402c83cb07922772074c92b090e223a06bc96712f6256c28e83c903e237b46db407d854217a4153845d0256097c6dc40038a52000c1e880011b0a01f472985090af501f6000868505560a640f38d8500aa01f427f85050a2e360405a881f01ae0f24071c1a71489035e0d38a5880fb0704570403d85560a640f3402f870e105a001c001005e000c4ff8461055a0a6422b85e7007a0c6c109403d800200bc2268d20805f0a640008e69080e27fc15384610a520f446c089c10719000e0008447088239a2000c001005e01e42888e53007a01f400183d11ada36446b3402f807a000472981c11cc10006000802f1566070401e402f807a0004544802f0006015406b8ab709a20e9418b86810d6a038c0e98e01021e2ae2071c0011512000c06b8ab7074a00f4017805509a20c5c33e84df060a17b42f5816f1cf6393c00984c90a0a038c5228abd035608bc535403d80060f44252800100aa17b415585eb053205bc01e84df1ca62a244b38e7901ae2adc0f383a5021e2ae427d824701d1043e2b48ac281af0004729856f158500f6000803d01ae259a074c3cd139d035e0008ab301ae06fc53540d78002051455740c98352291201ec16f007a032406b897709ca1d6473240d78282135418585ed08c20ab422b816f15ca2b9c27285db14c22ba2064c03d0616000c1e884a500aa17b415585eb054205bc5788a9512e6160c27289ab0eb213241d38a510a122bd40fe81f111d602343f8403d807a36b406481411521032615082a70192107406b82670262051413140d7819201b42888d6701ae06fc53940d788ba093c0c140c980060e94294830b07a2129402a85ed0bd605bc2bd8509099213a40d48a4d14ba115c22e8377027627a420d8928807b00f418585ed0bd605bc4b9897b0a121324274897f00a3176c4c18e3712dd) (q (ReplayFast.packedGroup 6 0x32e02a8388817b000405e8369145d02f60eb81d5135d015605e80cb00aa0c6a065c13f038200040da895680ab015457040bd80260c6c00085ed055611842f5829908ae0ce40b88505099215bc6e984dd0ad215d40f183bd067a032c09c80bd00aa2b9205ec001017a015451440bd83ae23140d983a5075625ac05e89a48273015454840cb88ae11841de80cb151a2a640ac80bd02720ea44cf415989e635b454440cb8026115c23083bd0bd617b40b884c9099626c40658acf15ae2b642c28ad300022cec0b583050a3a13d431186b1187226940d980bd12d5032e1aa836302b225dc0658ab682b30e9409c805512dd04e6000829908ae117409c80bd083605641a381d706d307644c9434780020a9c14c823d0bce211446588d11b4e22f219ec33906360aac2b482a104021d2c0358055000228a40d9896e86730c6c02a8338867706740d9895a86732934000819d14510c6e5768143000228e40d88a8480df0fbc21e84128087004c17881c7042234dc4a8814d13b2010c012806f144902c600980ab01610c3e00984e511990c36186830f176e0e945d9430f87520eac65a430d99ee2eec1d38cc286170a0c72c4309856e2842123c2b7048d0c1e179860a860702cc0f043018c261a82175c975034206ec63742d78d9206fe0d881b5033a313a098c35b06ce2d6a009c013026205940df403d983e069c59c4013826206fc009803d089e1bca156c1d7174509865b3826116e1099e13382ad1a4a177465042ad8bb617846544267994e34ac2ef8d2284c30d5c5c6425d814203ba127c00105560a640f1424b86be2d7209dc2f502750926220872684670b1c1438302800706d4001422f8a7a0b5a109cc49033a31d20fcc46f083506ae0008e4a8307166c200415185aa14fc2fc414585aa3a4209eca130d3e100209dc55b0401038e355874880fb309c0d38b4080bf11c420a40519a7a0542010c2eb04bd004e0b281610026059c378401380a20f9c01086150946119c02f801301c604ec75e807c80430144185830907ce0e4409e8021093209fc09f8c9c81c7131425a85ab0e2e3472010c02109121c4a010c02101c612243cd40e380a20f9c071413d8e4200843d48e9d041a1d52074c46b01c71864251407d84161da202fc46b0c22128a028c01301c5006e0da819d18c5004e1a984b5097a0c2c02f80e90616017c1848cad0026006c0288353011e0d840768cd680bf004c00d805106a6023c184805f01da01f2041c1d5177501f603e8cb506ae33d203ec35b06aa330202fc353097a12d428d405186120c2c02f8b2b00a215d468d405f80a201f42ba805e80fb0c241858d1a80bf0c2c1848b2c80a30c2c184805116be2dac1aa8b7280a30c2c184805106ba0d8c656405186160c2465a835919ad008602f8021007b00f4185830d061e0144109849f092a0d545608ac308c90146185830900fa0144124808280fb0c2c184834b07a208ca028c30b061a0c2418781f91806125c232403d86160c34184830f00a20f4401e8c0309320d2c0418464807b0c2424f84950079008e1b2899c8043008402f8353097a12d418583090046050403e8cb5195a0d6c28d8cc080fb0d4c25e84b5061601f41aa836101d3146c671407d86a612f425a830b19ae0d5c28d8cf48047008402f807d06a612f425a830b061203a45ae8b6906ae008a074c353097a12d418580e906aa0d8428d8b6c81d30d4c25e84b506160c245ad835b0a362d8203ec02100be0d4c25e84b506160c24074807d0d4a12441b1835d06ce146c657407d8612192c367807d0dca18c405085290782120439740e980420b14184870102c61ce43bc822f0cea192c36786e50c6214a403e80a107821e4203ec05f06a612f425a830b0612060c0d58cab06be008e28d8b748043017c162830900fa04c43cf80e9027a1c0407580e50042058c39c87790046051433a822f837a1d22011c353097a12d418583090286146c5a540218026008c010801b0f1e0c241178799049615d42b88b6707562e4a125c30b0a2a2e345b68b2f0ada0f3c5c3422f86160c245918b2916420d5c2ba8b26827b04c41f28700821f043c4d140e9826203b438040c998021ba2044c283162101f61e882c5037e124436c86a480bf0224098813b0e02017c1f5813c80bf04c409d870101120fac03e80c9026204ec3cf80e90d8a017c04485ef096a0c2c2628309045e0ff4223812f116e16ac3d18c110a26337421085e2845f04c409d80c913a104ee02f813b0427127424f849515b62b7469d413b8112084c185830907d204ea109c213045d09262508aea84673834576422f81921bfa109c4c50bde032425a85ab00be165c68e84a119f503260648131011210fc2248212819304c406481be842708bc3d141bf91921ce20d5c64b0d9e1b941d5863080fb017c028807d0263120423e873280a304c4250849700a104c61848cbf151a2a2c0fc407d80fa022418583090e020fac09d407d80be022403e813107d61c02098c08900be01f422685ef096a1314184879f0b56165c65d407d861201f424f8cbe80bf02240988233058a06fc0d583d100be1b6410941ab830606fc0d582130492113c3cf4249889a06aa117c4830f31084e0d584470bde12d426283fb0b561b140d583090b2e33545508a9f093e08ba0dfc1ab088e06fa098c0890356) (ReplayFast.packedGroup 6 0x71c0fd83130a76093a123c2f1038e07ec0c785e705aa091c054814b1445091e16a85e705e2071c4ec8d8b048d076e00081da830703ec0c1402386c2008a1c3c121148503e600080f88293119c0a443778c1e124a181c2f506ed01be233806e8603136c6e741dd853a0772169c0011ca10b360008a1a859700044ab42878bce2592137c14314f109b626c853483df13644c241dd85560e1a0dfc30f0c1105be16682ef02dd05ce10c859082df184c1e583008167183c2fe407b8c220772013c0b512d10066136807b003100860108be103de31ca00cc28704da05cc0b780270c7a079432782d505a602841658019096a1dea00cc2cb014202cc16e801904f6054a059c019095a1d9a013c28704da02cc01341718bce295a059c52902e605bc29f80b306060064105876712b202840f082cf0596038c39440b384161b9a013c26d004e14fc05085290ef6256438880b30ddd009e136817302de078413682d50ef60b3c3b684b702e2131c0b785ad0b32009c03e856f027e06fc1374287850e1294396848d02f21df225ac711095b1b9432886d71aad1296136807b82c6057c03d4287850e09b217fc2f5055d0ac606e81e0850f0a1c0bc8705091a1b7a143c17302de0c0c14382b1056e18f429f8018850f0bfc0bc82870e7611fc39a42ff82de05cc1818179091a05bc252871f0e920bfc33a85f30f4d0c0e1698302894b05c40b78273034a06c413c87771436286469b877284db00443a1820b0e7a05e4391848d0ea500f601e819d03662d12113c26d041e089a0bcc17102e605e217fc2d50e150bf609a87ec80a303ec13d805085db159c0ff417985ea05e2165c2870ede120439540e78b26039a156ceb509450a1e0b286f909161b7a10ec26d05721d342f841758cea284200cc71b00320a1c387817502de08742c985970e2a042411e82cf041a1c2210ec2b9043a25c2143c0190e1e1c6c15c870d1aae087636b862f1421006638d8707043a1c64090801901c61c3200cc17102ea05bc141899505220062071c2b904f6038c6ab421d890e1c1a109c6150c4107c64e282fa82f3156c0fe4149887a128a073c0f71931004600880e705da1ca4103872281cf004417682ef091a1d4c103876a804307cc0f88bce8023004401080e702c612dc26385e70b5a05bc25a86eb02f228ca073c16f004212dc26380110bce16b42528a3302e2067452e402180220a642f3817502de0a1c00cc23502122632008c17302ea004416684ac8023008425e8173003205d417e8010804f05c40b78212804312f40138021058e1d4425b84c70b5a1294163874105961c240b782ff129e329c62480f70439008625e8021004f05cc00c817500230abc0a48011004d008617f82cb097a0084008816f03b20ab200fc1d909890046008801f01ce02e2262c1d7174112f601084bd058e0bf426482cb0022007c26244c9896e131c2d6817102de129403e44c583b213140b180b8898b05c40b781d7007a06945ce44bd82e605d4256c2af02c612f2010c0290042352203ec4ad00f90fce61081a9187509be0b8816f188206a46134021858e0bf417f84c507e6058c0b786e3025605e401086ed04de30c21f9c2fd02de05c416b8173184a158c0fe816307e513160b186ea897b004400c801f029202e401344b58e06166437544ad836606745a7407b859200440b9816f003e01ec31e402182e205d401044a9895212b45f8836317d512b61ac835d17d912a65998b3106aa2cd2253c3df094512963a085990ea1126e240848d12791256148825e892714c43058291053a357c22a852688170dfc20544838b921812230c26d14d10dde2ad860c840308041bb81fa887f311c3e8848d107110a600a800d017510861088dca8837042464c440984220a0c11c43fd89b6358a1e5c3cb0c110c3e2e485c30441091e0e38d6903f6351c18781e080a30adc028824687f7192c36789a31a7217c21f4c2d10bf5077623586090796182a09ec0fb0279076e0ed81dd055d0f86045808500490f6e3428af707810f2e2838d5f0a3e088a1dfc51f0a120882009c0130eb90ed600989a88767004c463438d8026291a1c4c01310a50e1e00987ae86ff004c3a7437d80263ac21bdc0130a890dde00988cc86df004c757436980261562083c013020d0d2e0098ec6868f004c76d433d80261682054c01301510ce60098c2c8637004c6dd4313802636c2182c0131b2d088e0098d948443004c2644025802600920eacd7509720e8205ec0bd17ba0f2c67340bd87920f345ea405980da386a02ac055017a144c4c8814100b10656020832c82b338f4131819480b3016405e805502b217ac2f4845d0d5e35ca0accd6d00b302f402a8058827317a422e89bf1b71032e2d78dcd082902f602a80bd0002032c4af81b112ad032e00081b3037a287a05ec0cb00aa050409980bd0076039c6ed8001027228a205ec001054e015414c823506360aac230845708ba07842b780bd02b2075433f84150446136c11088bb117e0c4c548422180020882111c45d08ae10542f38001054e0a6411a85eb0b6615d418282218446287c519822113c90c1645d8741144e0d2a111ca01043e088c4f541d588ae11742308d7905560a6400081e1054e015411a831b0bce02f40ac867f11a222f442284151476232a0acc575078504e60d8819d1479))))) (q (q (q (ReplayFast.packedGroup 6 0x11661bb860f03c6102c111815d08b2082446f88f90e12212a22cc84711820ed609e88d884470ddc307854d044614dc385834a8713183c24186de83c70ddc30785fb0b6a172c2d3417f85aa071c0f18d4705ea17a44a8817f06f6157c2ae838908b20ed20aac2bd02aa166c4fb469f82aa1a7c0c146eb844e19340aa422781f6089a306c2f31b122f0c375860c81ff03fc0828024844f166c113466d88820fbc37c40d782fe035c33641eb888207aa386c74905f60b74434470b86fe38ea384c1830d3e3a022bcc5010af10fee2338416858b0b141fd462986fe18a2383cad11b1e1602382c27f097d1c0e1a58d5e8e030dfc30646ff8a121bf66b681fe8df7003406c46ed8b3209ec0f845fb8c1e0ddc2fd840b895e102a2d3c5c506fe0d2c2d3440b8aae102a1d9c5b506fe13a426d86ec815317a417a8951038e0b3c09d8ea3019a124c05488b5076508e6151829504711be62388ed70ab11bde3d580a50f7d1bd606680cf00491bce3078ebc81bb0b840f440118022037426046f188fa11fc45246ef8a761d6a376c1e501d61602375c50b00e91ba60728aa88dcf216424588428dc71ef405287e8830b13940c240fd806e03f227dc60f09f50e0e1b68382857f0acc15f454b85be152a260c2d5098107c615b81f08457093c1154043859e010a370c2d50a7e17fa36fc60f06ee0b442fd833d08a617e429b834b061e23ba2fdc2d1067a17ea36ec47d10cd1b6e23e84811105169e16885a70bf107461cf81d08db312243da46d58d52343a368c66118a6069c5ac4661837a1982364c829101e1ed42a488028d8b317c59d46bf97ee06b45f346399b0218e40f146bd8382069c63746b7838206cc62146b58aa6076a359c46f064a10520cbc1971d4a14142bc45b3825604cc75b85b28d3b1a7421c46b19abe17e42388ec487e704841f9405f87de017a357c4d914391ab61a18501087103d615180f506351a8e1fa83b68d4312cc6a8469d87ea174a348c50d145501a6034806d1d311a3e2e381da82e70fd40b9468987fa10e2341cd6d1cfe0992256c4531d6a39fc21a4123824612b20b9c5c702e5032e06584168cff349c21946718afe06ac2b0466f964e06a458f4661834a2d4232ec1e709ca078231ecc61034e2dea31dc7b3101a20642a487fe89f70ddc18784fb03b50afe15f82bd10a118ce2b98ec106dd18c6229873e8a67072c29945e587de10cc03b8ddc8a970b8416d887e844b0b6c16e88e0836b08940da85e4850f152c143462d910a21ac509883c8c4b39a40f246238ffe20643d98a3b1035184e41a87bd101628ec41d460b8522391a2f9c14b1391055e0ab81468b6716cc05680248bdf120423e87ca8bc7122c40b42ff98ba090c64542798bd2071c17f427384f209cc3fe45dd8aa6149a2eac489105d174629381da8b83084413445b38b6600922dcc8051a3900c62e785c70061092e5ba8023049632aa26ac9ff1cba104a130c4d504c116ce18d8d2c8b230fd42c845b182420c2a2d0c11f0b41130629f8d4689730e8426084b90ba516960e381e085c709dc17145a1823600920d8c1b11851063e0c78c2289df03c408b800b8c92002a224c6171d790f7e1ef84491091002e277800a8b2b13bc356458d89de18922c5c49d17051616250849d19950ffe18883fe846f16143e740d781ae08da2c2c48b1055160e30781448a6302840a944ef8b0614c42774583890213ba2b2c291052e182c76981be8ab30fbc23885e70bee357c2d28291052e06fc768860a8aa30b54213832b15a2139c2fc454f89ce0caa2a6c471044617da2a5c5211abd15261078271149d0dde2a9837689df13bc39b848b0f2d15160e581c91cf914d627085b08907155c241453188fa1cc2181c5cd06050e0e1c1838519c514be1cd81da81cf1b3c32589a301ce388a193c107004a0c9c20a452b808e19e228fc3491aee12bc006832e8a2b0cbc03744ef82ca13ba27fc61506923a3427d44ef89de1b8227dc5570c0913d625883a0869f0cb4195800d069d01ee14f829700f504f62cd813c8577084414182ba89e709d425f44ef89161bea253c469094d0fce2e6843880b3143402c401b80360fca26ac4d519a20d6467644d586ca0d7c65944d3967a2652266c19f1809132602486ca898f0bd46a9424789c214840ed40118022091a249c011092505be008816e837f00440df440b8022102a1f0c01107c10efe00883be861f0044187407b802201ea021c011008502c600880b0898b004451343b580220ed223ac0110b190e36008838c86ff00441bf437d80220df2143c011050d0dbe008836e86d300441b441078022041a1a5c01106950d1e0088346867b004419e40a9802202a2182c0110d45088e00883048443004411141db80220882012c011004906160ed8184840f11d451641b183662d42068c1a71685006606881a703662f1a008c011003105e60d281b1166d00662628019041a081c0bc8756898b0064106877d091a1cb2008c01103a60062101c203098a31ac0d08b84898b06ec0d18b4c897b0b442d842eb85d625d461481af188512de23383e70892128a25ac3ef087a10da157c41d16a909667528eb90c0906ae2bf851f0b0100fe035803f09d206aa12ac25904aa0aba256c2171d6d129626d84d90bed124e0a580a913b1000e0018b3a87970bc42f58d690bda) (q (ReplayFast.packedGroup 6 0x3042de816301521bcc240888110da225c22c847b05b6224c1818876818312040b180ab018213ec43640c1818202ac44088650a22225a060c0ab0b7a14dc230848f0b0621942388891027a030443640ab890202aa08cc88b064e21f2055c5bd08c2054405483d70b7a058c0a8811908fa1664441847b043a02ac44f41198b7a0544379811882a3058c0a840c183c603020a8c4fb0305030629f83770c1e0544060833d05ea065c2ab86e8830712042de81830446193429b83d708fa228c11286ec8307118429b82d50a7e183c2c181510bfa11c40c180a10902053c1ea84910d4a192c5a3862c844713ec2de84610a6e123c111848109d2197423d8387110d088e16a853f0c1e054411186b11b32060c2a88451069203ac601454391662554439453782ba1702288c2dd08b31a6c3558d5688170b5429f83770c1e17e42be858109b6155c19e81db13e6162414e860885eb0b5429f860f0bf216042be84db0a2105fe2f482f5015e25440bf86f50a52150c22c80291a690bf62fd82fc815f02bc29b42878816237a0ecc455050d020e04181d9173d020e0418c3c80e301c40cd40fb81f615242ce887c8ccf13842d643d3913a0f4c45146638d66373c1a0465d90d6221451d888a823311f44514101823204022e0c4810b81193623e88828c0f17045a3864b0cea0f5c23e8a3511490f5e23e886e87ab0f5c1ea88988bf705342378465073a0bf21c4ce7704750306060838908a117660ee852688c3118410685d888c3120423045d98bde058c36d45c188fa20fa0cdc41d033614141cb45a7883a169c0cd45bd89021bc22dacb0b0a3509e6223808b028d08062f482f512a20b3c05a820113b209e2100c2cf038e02d404f853703ce19741008024832306442e040ab860621e204fc1cd019a0e74055809e8403033c10045a9883a25f42d3c50f087102c605883c08b3f0d74671459b88a63aa22bcc6b71341157e35e89988abb2c2c46a454d8d3a10d229bc1c7059e22d2288c5570a3513ee240848304661bc2274c20b081512560398e988907102c10586da88c311f4430442788fe2232205c4810db90ffe0e881da876b0a0c09085cf04ca144421c43b389762822027c23b009e101c35d40c18c1e0302085c10b1c7d0ca62df881285ff0bfc60743278cee0c2217ec46f064d09d633781a703822e9212fc1190b7906be19480248347068c5a08c41035e309a0e1c2931c51068e0e181a303762d3a0e1cc6d03422e220dbc1c304be06dc0dc8b8484bf2d5c0dd8c9e838730bc61f81c3167d08a663c8b72844f012c19741e996fe342c0d78c6482ef003c37d4155826a050c52582fc828b243c65340dd82b2097a059c0b301ba122445040dd891a02ce0bb80dd0166058c49240b3816614fc0ae82d50c1e05440a2847102c6222424389210712060c050884f1222247c48081551205060e0f281e709d20a742ec41778166057406e8163124a213c111837703c614fc307891f120605440a285790b69037605982d5045207a43c382f9016603740c188b1126a245c0bb82750a6213020c1c2f90166183c0a881450b2611c475e818302ee244c497848708c224c41c48906830702cc307815106ee14fc0c18871067a155c24141e981660b5411481e9029e089c1d982f902ee157a1d9c0110165089e49a822303c60ecc48341e981ba02cc213815d12c1037617c815d10aa217442086f302ed02ce11380dd03d20b440598536844f089c06e8693081508a6059849b1161089e0f482d101ba02cc29e85a91282057442e8693124a19a42c98a6d11620f9413f81530d8e028433a83c10d320ffa06ec16301ba22242ae81e9071215320fac2271249037606e889b091a03740f482290712121c49841e982c607d427d815d108e0f94460886303d212541da44fb9186037446741f582c607d4106888909f60f9424a855d891a24922a6c487124113ee0fa820d1112121c49081bf091a08a224ac53d0c1e0ddc059854d0522155c30385010aed102e106822685c71bfc6ba421785261252080c21702023a7a0fac16303e90a3e147866b05c50556107815483eb07d4106890283eb0574106891f03ea213a1d9c855027a24ba114c92501ba24d2111c60f06ee102c1114227891224720fac59b01f6284c326822882ef05dc10588df090e23ec1c4848d11fd05de06e83b302ee13ec0fa8183828a11c443d88a9044e199c346818283eb051423881f5091624da0fac549091624520bbc21b0766240406e815d02ee086c480855d056621ec43481f50ce61c322aec60f116105de3078763056614fc2ae81530e1a028433a81e50c96198c0bb8a13091a245c4a08a3f08e2164c370455d891a21721d9c0dd0aba0ecc2af457986fe1a7c2748e8687670ecc246820b11fd0ece0a2847104360544735853f076515762ae855f841621a22aec48d0c1e24f227dc15d0416212a22cc29b04030a8c10a820083d3123446e40dd81ba11642ae84fb0de629b413f81e88abb1bcc10688dc88b30574106884681bb11642ae88ff11720574425827f01b9157622c82090a6f237427dc48911ad116622c84fb117214dc46f838911f6121c434453782ba212c4728869014a121c47d81bf0dd623e227dc2091ade218a0dfc3770c1e06fa241c60f05a20ddc2fc833d0af218120dfc66d09f606fc187859f15e5) (ReplayFast.packedGroup 6 0x38633480e106ee08740ae83d481c3058c33440cf82c6057c066c543049605a41778169019a0b1c22680e0819b14fc335816908f6033c2a48607019a05bc07d40cd88f611340b480cd0a7e150c33580cf04e2083c15e82e5091a0b0417786090b6e17242e18a150dca0284164844906de19a40f381c5051d09c6263866b019e152430383ef0a8611040b7848d05820bbc30480cf01f616642a4860704e2355406480f70cc618aa0b7c47102de10fa29fc0cd089a150c6cc824a889b05a42a18617049509f609085c70432377c13e4327889a14fa03fc14100fd0bb6105864c858703041618326859b071c07280eb05da182c0fd40c18166150c05980c08497123416040cd819a08da0acc15915f501de56a807704962daa165c2cd034e0b2a0d8c46b016506762af8e7b01a306c40ce80d08a2b0ecc6e944b99b1e2c32191c2dd0a290ba625f87ba85bb01bc0258c9885670acc1bb82e906450ace17082dd0565060e30f8182890313a4240860f0a9217e20a2c61f0289055e51b815684d301046f242598c4e0cb4020814684970d6c5be4249860e096203bc3670b3d00c603b826900623a32098c2f30e01008e25c824b004604c20becd21047a138c124410b859e05f408544c198fe323c1d38bae8973092c25c836306aa2db225ccb6106ba32ba254c6c11c4a1812173c66f06ee0b9c2a8448f8506397a154c2a90a89095612a8eb287d311ac1f44483885e12e4232447d95a21892153c48302ca1eb211ac2a7000208d2021c3e50085118609d8168889b14dc24780c9090102c61a380b0871b137427185808493012c19941f984ee183a0c5c3770316183a087c249021e02cc0fc82c3891611820fcc1f902ba0e34161441984160f5a1c6c9a30c96086a040c08103310b0e23f82c304160f52161c2b9071a09fc3a486750d9e0b0c24180a909350e36071847c83f3058c112410f862209240ae816307ca0e3420c8481129e043c2c985290c6226242fc81f9026e326a20cc311041a02d46b8438d862202d405984c102c602cc106853e849309240ae85bb02c6154415b80b3064e268c32886d7083e06d432586750be2164c18883090b2e16442fd8283190a0424167841909220504226826f019216f4320859d07ca12a2124c5eb01660c9c0ae85bb1346194436b81630aa20adc18885f10b2616642cb8583049217ea05ac0b50a820f941e04385870a0104198419185e2173c0c8407b87de11ac2f3807b0ab219b423285210aca0c3c1c686050a1207aa008c011128d02ce00880b28cf7004448246778022243a339c011120119be00887868cd70044408466980221fda332c0111171197600888688c9b004447e462d802224ca315c011104d0f7600883dc8c1f00444884607802220c22fdc011115117e6008891e8bdf004447c45ed802224e22f5c0111159170600889208b7b004444a45bb802221022cec01111351646008887a8b0700444384551802222222a1c0110fa114fe00889228a6f004448d453180222462288c011120d13ee008890a89d3004448144c780221f92260c01111b512460088862891f004446144838022211a240c011109d11fe008885488fb0044426447b80221ee21ecc01107b11186008893a88b3004442b4451802224da213c0111229102e008891c87af004447843d58022212a1e9c01111f50f2e00888f686ef0044474433d80222282194c01112110c9e00888ae8647004449242f5802222c216ac01112690b0600888388567004447f42b1802224b2033c0670f010a2e22784a1073109f62d7859081b7025406d8a3684f70b840a9425d8bd617b40ed422f836a08a60088889044b0044245891c844700443c386ec843b00444a386ec836b088c10081b500220874008827b02ca216c6a086d70c5e1b1c45641b5802208040da8165090e22ba0dac223044a09ec6a086d30c5619942cc82b30dda0a2c0da422582ca004407188408447004411181651219088e0088165090e21c210ec1651289086e13f86750d8d08060088165016507d636a85930cf61aa468841e3802220820cbc229032e33d41b18cc0832f0d9c1604183802216bc4878d1c828b00442d7814482ff0da43eb4151847e1bf209ec01104fe09f4481413b82c2040208cc01103e9040600887d10183004406040fb802220da067c011100d033600884870fa10306245882c815716ec194408d8c3208ba008c0110bdd01c614989ac80870d1c2be40118902058c230818300e2004443580a9084e00460388461030614dc008808d07ae0b3c100804301560c2433a8a0307a60462055c47d10f10236008853700e211840c180c1011a010e16781c70506010c00082b1079500460388461030600440bf83d6802314dc23081830022152c26088750a610236046830908fe21fa046c67508fe150a038c64d0306118406781510a6e04f410d81c7015602342ad83eb0276131c0668071089a111c23d80fa80e3071c038813a819b0fac18180cd08f6229a067c1510a6e04f410d80cf020214dc0c180ab011a053c1f58607019a0972080c54b0dda11fc45940cf88fe22aa066c0cf019a0234226810702021bd41918ec308320e640908ecd06023ad20a8c4610156054410d8461030614dc0a784c10142181a0c1c163090505461f5840a81f703ec45340c188fe21ca055c0ab08c2))) (q (ReplayFast.packedGroup 6 0xb340c2801283cf0f9c26385910ae2360413841cb87ce35b407d815d01da039407583ed019e02cc09e861f0396050c096828904a210e411741cb87ca0f9c1f68ca500ea2f4c6448d8103e60f3c2c883ca81f703b407583ed019e0f941f385670ada15ac0f28d81039603ec6b68225028604f403a40fb81da15b407d41cb859e1bbc72a81e714b6072c189855e828b04f40a24075991201d4640428187da033a119cccb05022e0a112c56b01da09c2111c5af19d1033606682c2829f12fc2f740cd820203340ae8458819b0334111814f002208942a883250cf619bc0f84225844a053c008866f09e6122c21340cd829e033429f848b08a1088e1198222864b165c2a14223819e088c09d8010844704ec22c832504461202192c67309d213ec33784be86172d4c63b835f18f90c0e2348e1485e733dc661835519c90bb66618d0b06ae3392163c44b026e08ec40242b7867632fa15ac24318390ac62c5858505030d64675425f9b7a35ec1e24255996a2dcc1ac8cd684a7015c1d58152844f30dc24f8c34836b0d8c5c9849f16fd06c61138405095e035c00a8d74835f2b1417e8ade8327064c5ac8c9106ba0bf46448df11941064e5ac8c8106c632420c8cb7f06ba33920acc15906aa0d745b3415996e20d8c6594131883a0abc21a411d9986078c685410f86c6330a085c4c108920ac206bc4b1064a0e82064c2b7056a0a9a058c0b108ce11cc0b440b19b1e027e6658cfd06c62e0a021c04308a6048422284351ada010c2338121088a125c234828304b2027c0cb83b50422022414885b4813f010c22281210959010e08082bb02420a0c0b181b10422010c6b686830112099414884250216051c07b810f01ad010e0b181b10576187c04f81210192114c21d84350b9e171c220847907ca0d1c021858105761584258851a813f0aec090871d0506058c06481b10422114c185811d0322187c2e38d75086a110423c83e50086027c05881af06d1009e229802681c30844070851b058e0a04585410b989607142378d8081c3004430f40d78c3e332a064c46d072d01d61ac8b58804f094c219401381c21932008c101045204c4059802708b20f5c0088491002619340648664802708246b8401182620404059822905da04041148131002202cc22c8013036a04f41c3867703e1004e17982110506035c03a8d890b96004a03ac28305e601d42e5819304be042a03ac2f300ea004c5e140d7859e035a009c37d0b8a0844179837f0026154c23d410b859e0a0c10885e902b2066424982550976072418d80ff0216252a098c101060604c41144027820208a40138303026306d405480b5841a0f52013c0b304520f4c29980b5004e13ac098837f0aae076c2ca827d03691656141860c87a708a42488d71045202cc104864d01c20aec24383d287af0f5c10482d488b3116424585ba8a6f01dc2508b830a6e0d7c689433b96f60d6467042cb86760b2a29bcce1093a33aa28ec2911c090b5616a853687d714742ca43e787d60f9c080459f88062ac22cec08b010a16ca2cdcd6b0b4d16662d781f48b2316941488d688af32ecc1ab8bb4824b326409283fa8ab32d941aa8b6e8a9732f466f835916f10c1e3148553060d152612584348a2303046b1447f9b860d9220cc00d06610b562a4854b072e11fc16a86ed0a210b5677c8419020202a416a848d0b39152e16f859c8a93030431641858c3e0082057c211059e27640e380af1caa0bc40c281e08a8b059c08045438f9a14fe0b285fa89231244104865c82b30bcc108815883430d746f8851b186e14140d08c5a83f309fc0fc44c78c1635a21eec14d02960f821eccce919f60d54663400788ce001a143c2871d310d9e3fd84890fe50d4e1a983dc86330d4c18c431786a60c5a19fc353067d0d961a983d883c70d940f1436386c6078a1b0c36103c50d7e1af81e286bb0d740f1435b86b6078a1acc35903c50d5e1ab81e286ab0d540f142fd86ce078a155c44105f9017e21e805e85530aac15443818702131a23ecd2908f901ee308807a84933aec12441d988c60762164c2c9018108d614c8234870b13741c243e987d20302027c105009d004e12e801288eb097423a441589ba089a143c467096a0fbc64c850d082a35d4006815e81c3038414345319bba0fbc33f44bd9abe12f42fb42fd87de17946ee811b05f9131e2258d8e88f7118c3a2447788ee119209dc15d027511c6246880a87871f1c3d587c30fa6152c376439b8b360f0c21b839b0d1d113621683b6873337dc0fa411182221ec206cc3ef1c12119200ec6ad19b1005e00e801701b1065e0cb839903c511261d4895c836306c42358100887f00046c08e69075a27321eacd7109210e5e0ae8100866f0cdc0f14393815608da1bbc56f07021882177c539068e097453242e58d460d1a164c2d1058318642fe426183c609846c0857880ef0e5c03b81e2857b0e3419842b189822ea41d28baa80470e4c01181e284e32d240f1c1e3056209c202fc3ef029218fc02f427184e214c20f1c16702c6078a158c2bd15de0b0415882c902ca208a164cebf05610b06244881f057b0594158c5bd09160ac2147cd1d1a26176c68f427182ce059440a424b88a6128a10ec7650fad083e37b87c8838b39a4625416f865e34cc196415f8cf2139c182840307360cba07dc56b0abd) (q (ReplayFast.packedGroup 6 0x3a62039c4410036015401881730242027c0a3840d04d201ca06bc13d032501ce1c6832f00e635b415282651bee173c2974073887201dc2e7851a8037006c222844100e6033e08080b3019a187a039c01b088a033a00dc0730242006c74c40c182ce033a039c13b0242006c21c807300ee173c018851b09ba0f6406081670c36038433b40c1824210e42b785cf0a36137409d83f3010210d430c81650c622014136811880fb33a42f08ce280e701cc067807300360fcc060861e80e704fc090801b00623a640b2808900e601ac047826900f901ce039807d87b218644024073870a27fc16b401b8242006c09f8682803735b4090801b04ca0a1409d807300220202039c1211ada006c132828300e6065c0188165096a27fc6b68619100a068a039c13b024235b400d8265050a32dc0e18eb5006215a46be85030a3637c42b7860100e6063c2ff83bd0c3e059421486af0fad006e6b6807d0035031e313832f01ae101200dc19707f20a0c4ff801a80fb10ac2e7823f0b9a35b403e813b019e020630f80b302d101f624c856900aa00c430c856f03fe020428d816702ca137c3eb826d100a01f2040c121082e01bc09a841509ba0a941dc839a8063048401880550102111425080c7096a03ac74c85c70b9e39fc6ba800d01da18644fd40ed832e057c06fc1af12d9031e01880810c3200c404084a102c2031c2228055024216bc54d80df02663864076843508720a5c167845b07ea17d42cf8631023302fc089c30d0125037e2d78283006202042508161088a04840a38d9b032e044c34440c782ca020601881010166031c2d782bb0101031e05983870103058c30f4031818e02041428461010204fc14180c71b3202cc2d7851507661104009857f023219c40d580771c2e12cc10c82f11ada00c2040c0df018e040405985af04222a6c0908013029e16c41328071010235b40e2815582b20ada0a7c51107fa13842c040df81be35b409084411d31037e090844101be3a6208cc9fb0cce160206fc12104ca173c2e382a5042e110434181470212103c06f85e703b237da06fc9fb127e27b2063c121088a037c08c84670292377c74c85c70b9e35b46ba8015001a017c0a38109042e031c2d684b1054a01546fb83e30741017e1f781211bbe119c222828302aa04d402f80068233037c222812102320a0c7358ec51ba6053c21c830504e1053e2d7846b1d8a39ac6b6814f086e070c1fa85351abd053e6ba801508d6179c1108297029e37da08cc0df088a04840a381611b36046413881971ada125c13285cf1aea00540868231132a0a7c1508df703b2358c258814f8c420e8208cc119022615c42a441139ada35f42818265021a171c08983fc823304646b68d7d04ca04346b083fc8233136c21c84350b8e0ff422984bc81bf111409084ad094604fc34184391d32171c08c80df094a15c425e40df888a188408c8121088a04fc3418e9902c2059425684a304b23a7405f814f01be083a08cc121088a04fc341843508be117422d84390b8e3a640b284ad094604cc6b183fd0b3e16bc270821112960bb41f182cf0231053e2bc8bc08233024c03d852d01be1f4a089c2d1018d022614181650266102411d829115920222076c283042203ac2228121091e38fc0b284a1159209940748a8681d71114141812102123a64341848e818f1864063409381261f22073cb710896127467081591cd20bf467684dd0341039640e8a11102503263ea810102c21ef441d80e71026039406440e785be0ae40808a1109e619d4073883481cb04040b087bd01c6202c1678283042218d410d40c9841a01ee08080e5046e15143ee80fb02c20a9c064807b0fc603b43f486110fce3a1451d86d70fb218bc15d83090fb501ee07282370a8a1f740808161054e0324075810100f60e1c3f387db01ce05d207dc10101ca08dc08987e30a8a1f7407d87e714fa058415387bf091a039c3f486751b3228443ed41138a8a1f7407d87e701ca08dc08987e91b321f6c08ac2db09e5044e170870481f7039411b810108d6111425187bf01da03443f440ed891a1efa075c7bf091a1fa2072c4870f7d037e00980190916205c10687e081a3004c0578ebf0201031e2358702815f006400980af09161fca057c01309160452049c48b104900660b3810100270fb41f2801302c602cc0ae80b5064d004e07580e50126004c00c855b098d00661f6801307ce0f94075809303ca36040768281003235b40e980af04e205740a1845900220b540fc82c305ce0c2c1298228815f0f9c68b40938032159c2b982490025006607682cd07da00641e5848b0cb900660ae83ed019e082c2058551018e0f9c00980110c1e00642e08337022616fc0ad8653084500661f680cf0026004406682cd0416024c0fc82cf0316102c2a880c707ca0f9c22080af045a006406f801703c102be0728bca812700440c5840b0aa2031c339828907f200f45e581770d95005e00b817703920c6c049849480eb09846b6855e80270fb406780b307ca03ac07280ed01f6004c03a8119015e187c06782b307ce071c0c280d10da21984326822d029d071e0a186d0815f033c37783e71ada187c392826080eb03ac00982cf01f60fb407680e5019e0f941f381c7015e0b3426386391ada15cc0f3814303f201d2009c0fb07da039406780b30396) (ReplayFast.packedGroup 6 0xebc21c83db05de143c16b40599d3201646ef40cb827a028c065812502c601dc06f818302060fbc02a83b702fa1b320c1c13d15a23aac13480550899058e2b7814902b21c1a092c0cb027a028c092856f06d606840a48179086a10cc690811f0242166c00941258196138c09e80a30a5201dc4f3834504ba058c06b802905ca05f419983ef08ca14840ed8125028e10dc08485c70b3602c44f6412587de04f4093812106a2049415783f11cba27b20bec13d001e09a4216847682c704f406580a3029203840bc815903b23484098c147024204c44f640cb820204f40cb856f02b2028c060813b013e145c1c880cb06de058c0b9c13d0242171c0b44163883a1b42065c0bf014a2efa051c0c1020204ec09e813f026a04b407480cb03ba028c2b784d902c6060c0b481af1ac637c41a286b902e60dbc05f817c82e705a40d783450d72060c0b989b50b1e0a24167823d03be05f6049863d02fa0e9c59481a7174d05f662b81a716cd028e09e813f025a032c0ee819700ee138c1a2825d01460c7c1a3885f05c9028e09e813f025a032c0ee819709c6097403b80e9026a0304080813b03e60a0c20e817d017e26d42a3868501460efc29085230b3e056c479833314ea08143eb417d86de0b3c1fa8ae3042a10dc515815b02f907ce09e813f025a032c0ee819709c6097403b80e9026a0304080813b051209f41b783bf03b6199c05f82d90a46056c051833314ea09343eb40cb825a04d409f80c1020204f400c81f301be01dc0cb80e903f2040c6ef83ef02b604e4065850d0b46091c20141f9832e01dc7558ad1001a150453a82e30fad07ce09e813f0ade158c0a481590972027a0f3ccfb17020d8c66341dd8d5a279a0ecc04b1b05025e05f80970c9d072e28681ca839f2ef45d841cb953607d20e4c081196a32b41ad8cc08103020466b835719e902061aa836119c50046040801080930124008405f80be004200fc01f002101ce039801081cf039c00841c787be00420e1c303002106f61638010836b06d400841b3844e00420d7c5490021001e0038010834738bc0084125824a00420d0c377002106761c0801083270a1c008418f858200420c5ce2d002106161fd80108307129c0084179849600420bbc2dd002105be0b7801081d303a40084175864600420b4c2ad00210236046801082cf1614008416589fe00420b1c4b70021058675f801082bf084c0084149829200420aec41b002101be037801082b7326400841598c4200420abc4c30021054e74e801082a33714008414f887a00420a2c44b002104f622280108233110c008410388ce0042080c165002103de227801081df186400840ed8c2a0042075c61d0021038e1f1801081c3128c00840dd8942004206bc4990021033e24b8010819b11a400840438022128402140c78a06054205ac01108ce1352059c0b3016a2de41b08b8a816b078c1b18cfe8167333c5b282fd19790296049807b041a02943d9406780ce36f2054c49f0021015e24e8010807b0e5413840178022127c008807707a214da009c03d037a05e2008c0110202058c114401185f204ec00980110165004e1618101016a04ec059866f08b2004c37685830152082c32e4013816a040417c81f9002604ec22c866f0586015c29481530142182c4ec82b905f619d405980cd0916121c07185ed06521104054828d0456005c09f80ee8167126c19e848905e902c64ff84c9032d026e5c98d0506ba33c2044ce9b0d961602040c09b012a359203ac3f7086901261f388b70856126423280010091017e30c8019088e048421c8265062a16c42cc401f8032111c09085190d5a15bc2b4801f087232dc1328437062a0fd40ee85d0803f15a42b780190242111c356851902c218642e383fd03b6074400f843508b60fdc293874507c20a8c14e8295039e051c2ae810d01b9007e2b7856903a20f9c223816502c218641a2836b069a051c24c80ff1a5e13240ab81e500f6201400f8c4503662e3a024c49907ce186445b828b09da37dc09982350b5d00c628c856f0ad2074423a4027809209e200dc083061a3be200cc0310036009c02f8075070e040c00c808080eb0064067405f804e128400d40278036004c01381010882006c0188121096a3a6416e806f0b9e35b402f8d75054a005403983ad00aa2732039c06f19320b7402a80c6804f00c40b9812102021114013813f01121a0c21c85cf00e616e2013c027088a006c1e88031024201d429b8d750b9e0a3a03acd7f08720ac426e8e1e804f006c222813b00620484006802701ee04d4086842107a201d402185371a9a35b4269407581aa0fa46cc8b09056235b42b580210ff61fd43fc89890db1009e00684450276006c247802700ea1b2c1f18571085207941588d6d033901d6222800d004e010a039c34b1c61010e5c1858503c6344a013c3d11a9a2c2429b8d6d05d5006e090801b0182009c222816102920ab42a484a30b9e39fc0b28469008635d4058800d021a05bc0cb40278182006c6cc8031027605a4059802700e604fc0998145027e102411d82cf1cf22bdc2c04073804e006c6cc80c1006204840398075026e035c137823b084a39a40aa4075813e09a415e4073827605a405982830286060a013c01b00620fbc2208073027e04d404f84170682009c6f8807480e7110409080730d06)))) (q (q (ReplayFast.packedGroup 6 0xfc06b8569071e0004004818b0036019c05c8097049e04d42cc400981320e7400d4001829a03a40be800101320022000c00101d211946fb83f51b5e07d201fc1af06f21602004c015001e11546bd8cb70a4a027407086030ac207ec28e829b0c162a1c0c04005827a04cc0be812b027e040403585a90032048c1ee83e1000a1b0c2858009005200fc1bc85550b02017c2e381db009202641ce81128037079400d403f803204f40d78569116d002609e812b0b520f9c00c4005826604f409585a9024600641f0809107ba0904018813f083e00145fd8c97182e00dc078800906e610e4673850f00c600fa004c13d083e00a467c8d1509a20e9418b867d0c8a045c031800919cd001609e812b0b52001400c8373005200261bc857a800b04f409585a90266048c00c83e107ba0904035803102fa04fc09d80c10202107c21c84350b6e2604287825b04ae171c22e8ecb001200146418be900c613dc01cc0f10023375c19f4009839a02540088b9b014a39b40b888050b5e3062002c1cd012201ac002805b00c62f5404a8011176a02947368171100a088a002c241007e2fcc27b833f0d0e1a2c6ae86570c92045c004800501e603d45f284d700720c641d180fd17fa10046ad869709c2161c1f58bf881fb2f942c9821f047605ec0e980bf02222e6207ac2d3071e03745ff403f806e03c408b86470c92190c2c6868b01fa12ac0b5833f186a00fc6744031825604fc099813d083e31ec6058bef01e2049409885a9003203d4656803100c6331408b84f70c921a2c19f40318262175c01840f5827a04ac09885a9003203d41bc83730bae01ca098c13d027e31ec0d28c54824b302c12082430b52315207ac13d027e31ec08080f506e60064566841d1866067c62a40f5806204ac09e813f18f604cc09d8101005232d4092806d007602e41e38cc10bbe332421580f5026206a462a4131862a107412d812306f500c609e8a91027e31ec547813b020204c401d8167005202e401883c71982054409a85df1991054606b8cca826b04ac01d806d026610ac07a8101011e142409e80e11bee3b4c30180991946158419c859d053607ea018c029007604ac09d8101027a10e421a81af0a0e114c22d8631085228dc0478031116d04c609e8101024a059c65a4125827a0f44014809e817302e405f80990315046e0078015011d01fe22d807e820f31ec1b08c9281cb030402c4073805215ea037c06f0a0601cc28d409f8782044a039c073027e04cc4ed407389be136c0378503003204f403986a1013e040409a812d155a23cc0b4856904da087204fc019083a136c26f8b3d11ea276c09e8101024e05a42b481ef03fa1f5a039c13d09ba03b404f406f827a01bc0728107095e276c0968073035d041e0728059005204f4074810701da03840bc81af08aa10cc09683fd061e08e42ee410781ca01bc02c81071c3e04f4074810101ca0164014843908663824096812b02f20fd42b485ab047608e473485270c620bcc12a81db0a0a024c1d289a6820f04f4074871d0052145c2a6825d025a04ac08f8391020e10cc704845f02f20fd42cf856903b608e42934107885e0ff411d8d21022a361a072c06f027a049c06fc1af014710e4280807381da1532037c059027a0484141801f035d016609e814901d203b402c806f00e6056c05181eb1d3214040908a2a814704f4281836b003228ac298407380b204f4074806f029203b4080813b024e042474c836b00320f0c23882bf014601cc24680e48147175441d407387de040c33a848d058a1b9a037c13d02fa01bc09381090602377202cc13d00b205f4099819680b301cc1f780a3029203b409e80e9020e037c0958058820f04f40968ddd0a1a28ac1418dcc81bf01cc273841107de028c081813d028e047c08d843101be00046c3804d05560534003846506860e7c0ed85a3030d037e1f7813d00e6104409840b5855e27b2039c3ef014604f4014815b02ba05dc09a813300e6071c6b680b513d901ce0ad813307de028c09e8125020e0d1406f8072824b056c09383ef014604f46ee850d026604d40bb815d00de03a40818015029a35d4190825d1bee0e7c0ed827d016a169c4f64115819a05346a240cb827a04ac1a6843480ff39fc03f40a3827a10d40958076811304543e24029827a032c09580290ade0d340d7402982a204f40658133024a05f407480a30182040409d8163071e0224014853b0a72138427280bf0476201405281ce8053035c0458529005204f4099817d04ba060c2d78e9b0342076c2908398834309f44be82d6830703b4045813d026605f40d083f500fe171c0c141a182fa18cc2d58388830717d42e9823b0b1e0dd45434089819604f4099812502fa028c0b1808b02a204ac074815902d206ac0c181db0a8e05cc2c7897d01120b3c543408981120b5a0c1c0c1020214ec0c181610fad060e29d813b027a03a406080cb026604940be80a3025605a40c184e504760b64070845702c6054429480290d4219c409183e1039a37d416b418389c2358a0bec3ef0345058e065812b027a058c25680e082c70544065812b027a00640768e190a990546065812b027a03a405181511bba05a421c856f0395054609e81251d82143428081c8824b032c095813d014614a402084e302a203842b7802900b20eec1998da30a82) (q (ReplayFast.packedGroup 6 0x16bc734852b0cf2139c0278d63038a0a44304403981c604040af80f7028a03b409e84a9046e030409d813702860504103800b02aa13747348307047600e4139863a807320143648337190d00de4b68adf03c62a3a019c11901c100ae5188154801700cc005802b06ba2e32019cd0119c20d7c5bd402b86b6002a00dc039005600cc1ae8cf7003600da01cc01b0056336c0c880378152026a019c01b00562ddc0c880a9172500ae02b80dd1a31006e00d802b006e02a40198cf6806f037401540338622043c5bf402b803600ac0da8d048057015c68c401b803600ac01b80331a1500de0158037003600e40298a311afa003458489cd075a0392015c03701c6006c6668503007e00aa01bc01b007200ac0298037199a140c01d803f9972055c087403b8aea334a01bc51f006e05bc007800d1aea0754257832b080605d201ccaf115321374262402b80362d8c6f88b848037006c5b1802b16fd00d6273854f065e003c00681d5080500c62868e8d006e35d4006816e805700ac0a78e690a2635b4101402b8062101c5c786c10bb600aa00dc035003500de0d88626806b144c01980350caa07a201ac2fd006633dc029843f037630f2018cd7700620d22019c13d028a055c6bb8031895e106200ec145027a0d3a00dc2fd0a26047402b8cb88023152c2ac836306ba32c2005cced05fa2dc2004cd8f0656065419684af014e01da002c1db06d21762000c13d020204ac000801b1d3210e421a807508ba117c1fa80050012002c00883e118b20e0c2d4898104b607342f08a5319d100460058005000204ac09e8101003600642d48c58801700240028001025604f4080801b1d320e1400580111cd2318c0dc8c208023107c09e813302560004080801b1d320e14002800900162f9c6038c6309e209dc008400b801204ac09e81010002006c21a83f508be117421c8e99070a01d40208133083e03e403585a91302096c0478025048207340488a53003a304c5fb8c3b00c603c4005401d803a17845fe401d89e200442f08c188023018c01c4009800a0004095813d0202006c74c8385027e04cc20f8009189a2fa46048c83192616a4078806309e20904008400b9bfa05ac01a800a80130014095813d027e00642d48c4c800b0404000801b027e04f400280091905006e020806d06da023a004c0410012023c034806d070a19e403e4009835a0e0a002c001025604fc09e83351d320e14002803318110016000812b027a0cd474c838509fa0194099841f000a002419f8e69035a067c61d4009848606243458649022e03c435f4005800204ac09e83351d320e1409f81a919250006095813f020204f4018800101ba002400e8037000a0d5c60e8243192615c42b58d43192a325c02e8bd0800b00dc09e813f02560014004801d00b6000401d8243141e283400d8c0c807700dc09e813f02560014004801d00b600045398a710036320a01bc01d0012000406e8031025604fc099813d083e0dcc03a83e1012200dc6068243190500de0b6806509fa0cfc34382b517d2302401b80f10b19007600080dd000a04f4634401b819e006a004c00101ba001409e8c69027a000406e812b0012307200dc07f1bed00260b6800101ba0014018813d026604fc080841f00c2007400c8bff003600ec4078d43001203143e2403b8ad6350c0ff8aa90fd50076030816d000200c4095813f026604f420f8373071601d41f0809100362fa40d68bf6803700dc2774001800a00c4095813f0266040409e841f0052000401f801b19ee31745fa8c0f05fe00ec268806113aa0c3402f401b807e00040148005006204ac099813d083e0074024801b17f6305c68a806109a20e9402f401b827a04cc0958031000a00a401f8049027e006c6048067079230341a68033835a304a00dc13d020204ec0998031000a00a401f801d0092006c03084f902da0e8c18683a501b628dc5fc8bdb012200dc07881f70b1a196c0c6401b883e04f4080813b026600c40028029007e022c00e804900c213e4042813f010200cc066863104be032c00d408189f207dc1e6818d0d2a0d92019c0610066036c5e28bdb09a2017a019c0330996135c26884cf17b630f468580d50d96395473b403380c2017c5cc8bc50066035418b81ed0cb1017e01b80f11c060c5a00ec03f005200140188133027a0074024cbe718ca00dc26883a5062e1a0431b8352803b0004095813f027a007464b8243182d007609e813f0256001402d8241007e0f740428001005200c4099817d0202017c1e680811af6034c0e8801d069a037a00ec13d003a00a42bb80d7009211d2040c0bd069a006a02fc06704862fa402f8c9480cf2f8c60a805f806e13441d2847f062d016e5828243048a306a01fc001000a00c409e8133025604fc080841f003212b46a180e100760d841aa805b00be019c01f80950146020204ac34d1cfe2b34266810680cf318c1a68c5880bf34341a68ce680b72f641a68bd4807f07dc1e681ff11c100ee62e8cf917ea303c17f8bd700c213e407881f70cbe045a000c001027a0014095813f020200fc698803b003500fe1a68569035d00ee014812b0276040409e80c3013e00ec51b80b9019a062c318824f08c632dc09a843480372f34004cbd1035a2f62000c13d0256040408d801d029a003c0748029000a04cc0be813f0276) (ReplayFast.packedGroup 5 0x14008836b001a0284186400d801a1eac3e3827b0fa900461d180f7032e34843628203075209d4017809701750016165834507ce024c00281970af60c7c18e8025022a070c05683f502fd00160498159019a0d141f380e906d615a40c5825f196e0e740ff83fd004a02dc3eb400382020f9c07b80e90182000c02c800502be056400f800d0a861f4c04487c6801b178c24680c880170ba43db400587ce03dc000800d07220d14002819b001603b4368400b87ce000c07b8001001a0e441a280050336002c0808029027600443688569002607fc3658e4f1b823952008c3e7000603dc000800d07220d14002819b0016145c28c81010052030417b86d10ad2004c04386cb1c9e1c74167802506361d7c1ff400587ce03dc000800d07220d14060800300b2145c28c8029003e00cc0b98455000a0664368400b87ce03dc000800d07220d14060800300b2145c28c80e90052004413c8027020a002c13e801f0066115400281990025002e1f3800a8023040407b83e7000200341c88345018200a4090819b0022011400940118126042c13f827710190036001851907ce030402c800101ee0ccc690800d04d20484005c19b0025000e00083e701ee01dc0cb8003028e0484216800b0036004402680b480370f9c03b8431032e139c0fa401187ce030402c8332801703dc1f3800100ee10b44f38197063e0c742d0825d0229000e07b83e7000201dc0cb80e90006116c22e845f07ea10ac2cf81f48007000407b83e7032e012c0938077068a279c0148003019a0c7412e8115004a03fc0a583b9073602c40cd89ec800703dc093843700020f9c0cb80c100b2012c03b8345066600b400d83e70052160406b800101ee065c06080591a42004403b8101036e000c4c88df71946024c1d4800a80370f9c039401189ce0f9c0748d628017002c5d6801100162ee2008c00b027e0704592400b827a051407b81010282015c09781430152004400e800b1d1a059400d400b8016008a00ec19d0055006e07b801d027a195411b8265015602ca005cd8f0015004605481430282040407b813d0022081c00d8a311d1a099a00dc0a900ae006c07b80e71a0e0d745ca401b81ee05140a180570152055473481bc8023050c01c801101c604f40a28a9b1c2203dc1a485af020204bc05481551cd214ac33c804f038a01c41c98cf31a120d745cb401181ee051409e803901c6063c16480ef0a7a054c046829305223b1400d83491c220804097814304c604f411b80f7028a0e4c07d86c90022075c19b8e69036500e6071815f01da05840a08143027a03dc08080c1095200e401d81530fad00ee07b814502aa))) (q (q (ReplayFast.packedGroup 4 0x340b080af0f8208243e3400d8016001c0808093001a003c24686e2801f04f4080800b000e02fc5df400d8f9612243ea400b81d6037402c4007827a040c1f780050006360400c81010552001c0c28175024e12bc21a8ddf027235d40188429052e0782003c3ef02060aa40a48d811b36139c00386a7001e078414b82990aca00d406c848303250016001813d000a0004021800a800b0004005813d000615d411980030202002c09d80e31afe10a42818571018200145ef81010ad6031c1b88d6d0aea2a4c068802106cd001600580c1027a000c09d8d7f1a4e001400c810d0512051a005c005000604f408080e900160004060806f0b5e20140f3400b827a00040cb4005827a05f4084810307de104c0018019000a14c418085890a0206fc2e94005820604f41f7841302fa000c00c800b000a00042f381bf006e11940938691196d002e0be8e99025200f2002c13d02fa042408183ef08260ecc00180191c3235d401b8197002a047c2f280e30272373c27a8df680070f9c001812d000203dc0ee8029000a2b8c07683e70b0215f428c86b4800b03041f3800300b209ac08080f701d204ec00282830c26188c1708805001a07c4005400d9066202402887ba800b03041f3813b01ee03a4080800304d604b400081dd0a9a0a2438e841d0052) (ReplayFast.packedGroup 2 0x3ac02c8e6900520792004c13d0006040400380e30052001409d800102b203ac02c80091cd2002a004c1590202011c5c88b090662395c00b40078276001400180070012058423e80c102021f5a004c0050006001c2a78d8f027a006419586a100120374147400b810601ea003c00b0182001c0a4810100f6)) (q (ReplayFast.packedGroup 1 0x609e8003000a001c06680e302b203ac000805500b239a4004800b008e0ec40568b090be6005c01280791569002e00480050006001c071813d02b2) (ReplayFast.packedGroup 0 0xc0008101046d000e0808485090e03043ea8161152d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22465 : (runProg 6 (evenMask 217) (s22465,get4 s22465 0) p22465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h47 h60 h64 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s22465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4829 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),Z6224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2159 u41 41) u44 44) u46 46),Z7285,(R (R (R Z2159 u41 41) u44 44) u46 46),(R (R (R Z2159 u41 41) u44 44) u46 46)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z172 76),(R Z5258 u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1440,Z6524,Z1440,Z1440⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z7696 u64 64),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3635⟩,⟨⟨(R u76 Z489 76),Z5593,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u80 Z1651 80),Z6674,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2603 113),(R Z7807 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4032 u8 8)⟩,⟨⟨(R Z930 u84 84),Z6022,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1858,(R Z6866 u44 44),Z1858,Z1858⟩,(R u120 (R Z2892 u88 88) 120),Z4556⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4863 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1323,Z6362,Z1323,Z1323⟩,⟨Z2209,(R Z7494 u44 44),Z2209,Z2209⟩,Z3317⟩,⟨⟨Z247,(R (R Z5287 u79 79) u103 103),Z247,Z247⟩,⟨(R u93 Z1492 93),Z6560,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2481 80),(R Z7722 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3719⟩,⟨⟨(R u76 Z548 76),Z5738,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1752,Z6721,Z1752,Z1752⟩,⟨(R u113 Z2713 113),Z7835,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4188⟩,⟨⟨(R u20 Z992 20),Z6066,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1920 u103 103),Z6956,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2979,Z4668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5068 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,⟨(R u76 Z2272 76),Z7554,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3390⟩,⟨⟨Z299,Z5438,Z299,Z299⟩,⟨(R u29 Z1508 29),(R Z6598 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z7748 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3833⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5846,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1791,Z6803,Z1791,Z1791⟩,(R u120 Z2776 120),Z4318⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6118,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1973,(R Z7026 u64 64),Z1973,Z1973⟩,Z3011,(R (R Z4770 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5214 u79 79) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1408,(R Z6446 u64 64),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z7611 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u80 Z384 80),(R Z5524 u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1557 29),(R Z6632 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),(R Z7775 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z3983 u8 8) u79 79)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5990,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1830,Z6842,Z1830,Z1830⟩,(R Z2839 u103 103),(R Z4392 u103 103)⟩,⟨⟨(R Z1142 u88 88),Z6164,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2068 120),(R Z7169 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3067 60),(R (R Z4805 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4836 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1203 24),Z6258,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2177,(R Z7346 u44 44),Z2177,Z2177⟩,(R Z3260 u111 111)⟩,⟨⟨Z180,(R Z5263 u79 79),Z180,Z180⟩,⟨(R (R Z1461 u84 84) u124 124),Z6536,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u47 (R u45 Z2396 45) 47),(R Z7704 u64 64),(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3645⟩,⟨⟨(R u76 Z501 76),(R Z5627 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6682,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7817 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4130⟩,⟨⟨Z936,Z6030,Z936,Z936⟩,⟨Z1862,Z6871,Z1862,Z1862⟩,(R u113 Z2921 113),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4876 u8 8) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1333,(R Z6376 u44 44),Z1333,Z1333⟩,⟨Z2225,(R Z7500 u64 64),Z2225,Z2225⟩,Z3323⟩,⟨⟨Z276,(R Z5293 u79 79),Z276,Z276⟩,⟨(R u93 Z1496 93),Z6570,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),(R Z7732 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3763⟩,⟨⟨(R u76 Z593 76),Z5754,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1757,(R Z6730 u64 64),Z1757,Z1757⟩,⟨Z2734,(R Z7848 u64 64),Z2734,Z2734⟩,(R Z4198 u79 79)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6078,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1940,Z6982,Z1940,Z1940⟩,Z2991,Z4732⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5107 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1380,Z6420,Z1380,Z1380⟩,⟨Z2279,(R Z7565 u64 64),Z2279,Z2279⟩,Z3427⟩,⟨⟨(R Z323 u8 8),(R Z5473 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1528 93),Z6606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R Z7752 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3861⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5956,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1812 u103 103),(R Z6811 u44 44),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2787,Z4336⟩,⟨⟨(R u93 Z1076 93),Z6130,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,Z7091,Z1983,Z1983⟩,Z3042,(R (R Z4775 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5230 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1412,Z6498,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R (R Z7617 u44 44) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩,⟨⟨Z392,Z5537,Z392,Z392⟩,⟨(R u29 Z1568 29),(R Z6648 u44 44),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),(R Z7779 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3996 u8 8)⟩,⟨⟨(R u80 (R Z827 u79 79) 80),Z5998,(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨Z1845,Z6848,Z1845,Z1845⟩,(R u120 Z2871 120),Z4416⟩,⟨⟨Z1146,Z6184,Z1146,Z1146⟩,⟨Z2074,(R Z7241 u44 44),Z2074,Z2074⟩,(R u109 (R u93 Z3147 93) 109),(R Z4812 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4844 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),Z6270,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z7374,Z2182,Z2182⟩,Z3293⟩,⟨⟨Z194,(R Z5270 u79 79),Z194,Z194⟩,⟨(R u93 Z1484 93),(R Z6544 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z7711 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3690⟩,⟨⟨Z524,Z5658,Z524,Z524⟩,⟨Z1712,Z6690,Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z7821 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4146⟩,⟨⟨Z980,Z6046,Z980,Z980⟩,⟨Z1866,Z6876,Z1866,Z1866⟩,Z2942,Z4604⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4884 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,Z6386,Z1352,Z1352⟩,⟨Z2235,(R Z7521 u64 64),Z2235,Z2235⟩,Z3351⟩,⟨⟨Z286,(R Z5306 u79 79),Z286,Z286⟩,⟨Z1500,Z6578,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z7739,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3810⟩,⟨⟨(R u76 Z600 76),Z5802,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1762,Z6754,Z1762,Z1762⟩,(R u120 Z2762 120),(R (R Z4223 u79 79) u103 103)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6086,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1957,Z6989,Z1957,Z1957⟩,(R Z2996 u124 124),(R Z4755 u8 8)⟩⟩,⟨⟨⟨Z88,Z5146,Z88,Z88⟩,⟨Z1395,Z6428,Z1395,Z1395⟩,⟨(R Z2289 u124 124),Z7583,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3458⟩,⟨⟨(R Z347 u79 79),Z5479,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1533 93),Z6614,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7758 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5966,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R Z1817 u103 103),(R Z6817 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2810 u56 56),Z4362⟩,⟨⟨(R u93 Z1088 93),Z6138,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2030,(R Z7121 u44 44),Z2030,Z2030⟩,(R Z3046 u124 124),(R (R Z4779 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5242 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u60 Z1417 60),(R Z6506 u44 44),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2361 109),Z7625,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨(R u1 Z408 1),Z5554,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),Z6656,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z7790 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4008 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R Z6855 u64 64),Z1850,Z1850⟩,(R u120 Z2878 120),Z4452⟩,⟨⟨(R u24 Z1155 24),Z6204,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),Z7257,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4817 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4852 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z6350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R Z7380 u44 44),Z2186,Z2186⟩,(R u120 Z3304 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z5277 u79 79) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1488 93),Z6552,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),(R Z7715 u44 44),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3708⟩,⟨⟨(R u76 Z541 76),Z5712,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1736,Z6704,Z1736,Z1736⟩,⟨(R u120 Z2666 120),(R (R Z7826 u44 44) u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4166⟩,⟨⟨(R Z985 u84 84),Z6058,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1870,(R Z6910 u44 44),Z1870,Z1870⟩,(R u60 Z2959 60),(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4897 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1356,(R Z6400 u64 64),Z1356,Z1356⟩,⟨(R Z2240 u111 111),(R Z7539 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3375⟩,⟨⟨Z294,Z5426,Z294,Z294⟩,⟨(R u29 Z1504 29),Z6588,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z7743,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3821⟩,⟨⟨(R u76 Z605 76),(R Z5823 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1786,Z6795,Z1786,Z1786⟩,(R u120 Z2772 120),(R Z4236 u79 79)⟩,⟨⟨(R u20 Z1004 20),Z6096,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1968,(R Z7016 u44 44),Z1968,Z1968⟩,(R u60 Z3002 60),(R Z4763 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5171 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1403,Z6436,Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z7598 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5489,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1552,Z6624,Z1552,Z1552⟩,⟨(R u113 Z2549 113),Z7770,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩,⟨⟨Z722,Z5978,Z722,Z722⟩,⟨Z1822,(R Z6838 u64 64),Z1822,Z1822⟩,(R u120 Z2820 120),Z4382⟩,⟨⟨(R u24 Z1111 24),Z6150,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2051 u56 56),(R Z7152 u44 44),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R Z3050 u124 124),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5250 u79 79) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1424 20),Z6514,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2381,Z7689,Z2381,Z2381⟩,Z3619⟩,⟨⟨Z466,Z5567,Z466,Z466⟩,⟨Z1606,Z6664,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z7799 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4018 u8 8) u103 103)⟩,⟨⟨(R u20 Z894 20),Z6014,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1854,Z6861,Z1854,Z1854⟩,(R u120 (R Z2888 u88 88) 120),Z4536⟩,⟨⟨Z1193,Z6212,Z1193,Z1193⟩,⟨Z2133,(R Z7273 u44 44),Z2133,Z2133⟩,Z3206,(R Z4824 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4830 u8 8) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1199 u88 88),Z6238,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,(R Z7291 u64 64),Z2170,Z2170⟩,Z3242⟩,⟨⟨Z174,(R (R Z5260 u79 79) u103 103),Z174,Z174⟩,⟨(R u76 Z1442 76),Z6528,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u47 (R u45 Z2393 45) 47),(R Z7698 u44 44),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3639⟩,⟨⟨(R u76 Z498 76),Z5603,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1654 u88 88),Z6676,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2604 113),Z7810,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4042 u8 8)⟩,⟨⟨(R Z931 u84 84),Z6024,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1859,(R (R Z6868 u44 44) u64 64),Z1859,Z1859⟩,Z2893,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4867 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1327,Z6366,Z1327,Z1327⟩,⟨(R (R Z2213 u41 41) u44 44),Z7495,(R (R Z2213 u41 41) u44 44),(R (R Z2213 u41 41) u44 44)⟩,Z3318⟩,⟨⟨Z255,(R (R Z5290 u79 79) u103 103),Z255,Z255⟩,⟨(R u93 Z1493 93),Z6564,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u111 111),Z7725,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3756⟩,⟨⟨Z554,Z5745,Z554,Z554⟩,⟨Z1753,Z6722,Z1753,Z1753⟩,⟨(R u113 Z2714 113),(R Z7841 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4194 u79 79)⟩,⟨⟨(R u20 Z993 20),Z6070,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1924,(R Z6958 u64 64),Z1924,Z1924⟩,Z2982,Z4676⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5072 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1368,Z6414,Z1368,Z1368⟩,⟨Z2273,(R Z7556 u64 64),Z2273,Z2273⟩,Z3413⟩,⟨⟨Z300,Z5459,Z300,Z300⟩,⟨(R u29 Z1509 29),(R Z6600 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z7749 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5852,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1799,(R Z6805 u64 64),Z1799,Z1799⟩,Z2778,Z4326⟩,⟨⟨(R u20 Z1009 20),Z6120,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1974,Z7029,Z1974,Z1974⟩,Z3037,(R (R Z4771 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5217 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1409,(R Z6448 u64 64),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z7612 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩,⟨⟨Z386,Z5526,Z386,Z386⟩,⟨(R u29 Z1564 29),(R Z6634 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),(R Z7776 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5992,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1831,Z6843,Z1831,Z1831⟩,(R u120 Z2867 120),Z4396⟩,⟨⟨(R Z1143 u88 88),(R Z6168 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2070 120),(R Z7181 u44 44),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4837 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z6260,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2179,(R Z7355 u44 44),Z2179,Z2179⟩,(R Z3261 u111 111)⟩,⟨⟨(R u76 Z182 76),(R Z5266 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1473 29),Z6538,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u47 (R u45 Z2397 45) 47),(R Z7705 u44 44),(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3647⟩,⟨⟨Z505,Z5633,Z505,Z505⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6684,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7818 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4134⟩,⟨⟨(R u20 Z941 20),Z6032,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1863,Z6872,Z1863,Z1863⟩,(R u113 Z2927 113),Z4596⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4877 u8 8) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1335,Z6378,Z1335,Z1335⟩,⟨Z2229,Z7514,Z2229,Z2229⟩,Z3333⟩,⟨⟨Z277,(R Z5297 u79 79),Z277,Z277⟩,⟨(R u93 Z1497 93),Z6572,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z7733,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3765⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5762 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1759,Z6734,Z1759,Z1759⟩,⟨Z2742,(R Z7852 u64 64),Z2742,Z2742⟩,(R Z4202 u79 79)⟩,⟨⟨(R u20 Z997 20),Z6080,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1943,Z6984,Z1943,Z1943⟩,(R Z2993 u124 124),(R (R Z4751 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5110,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1382,(R Z6422 u44 44),Z1382,Z1382⟩,⟨(R u76 Z2281 76),Z7578,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3452⟩,⟨⟨(R Z325 u8 8),Z5474,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1529 93),Z6608,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R (R Z7753 u44 44) u64 64),Z2522,Z2522⟩,Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5958,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1813 u103 103),Z6812,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2801,(R Z4338 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z6132,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,Z7096,Z1984,Z1984⟩,Z3043,(R (R (R Z4776 u8 8) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5236 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,Z6500,Z1413,Z1413⟩,⟨(R u109 Z2358 109),Z7618,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3574⟩,⟨⟨(R u80 Z394 80),Z5542,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1580 93),(R (R Z6650 u44 44) u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3998 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6000,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R Z6849 u44 44),Z1847,Z1847⟩,(R u120 Z2872 120),Z4418⟩,⟨⟨(R Z1147 u88 88),Z6192,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2075 120),Z7248,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4814 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4848 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),Z6274,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z7377 u44 44),Z2183,Z2183⟩,Z3294⟩,⟨⟨(R u1 Z195 1),(R Z5271 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),Z6546,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2472,(R Z7712 u44 44),Z2472,Z2472⟩,Z3691⟩,⟨⟨Z531,Z5675,Z531,Z531⟩,⟨Z1723,Z6692,Z1723,Z1723⟩,⟨Z2628,(R (R Z7822 u44 44) u64 64),Z2628,Z2628⟩,(R Z4160 u103 103)⟩,⟨⟨Z982,Z6048,Z982,Z982⟩,⟨Z1867,(R Z6877 u64 64),Z1867,Z1867⟩,Z2946,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4887 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨(R Z2236 u111 111),(R Z7524 u44 44),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3352⟩,⟨⟨Z287,(R Z5312 u79 79),Z287,Z287⟩,⟨(R u29 Z1501 29),Z6580,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z7740 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3811⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5809,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1763,Z6755,Z1763,Z1763⟩,(R u120 Z2763 120),(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6088,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1962,(R Z6994 u44 44),Z1962,Z1962⟩,Z2997,(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5148,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,Z6430,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z7587 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5480,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1534 93),Z6616,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R Z7762 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3876⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5968,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1818,Z6829,Z1818,Z1818⟩,(R u120 Z2815 120),Z4366⟩,⟨⟨Z1095,Z6140,Z1095,Z1095⟩,⟨Z2032,(R Z7127 u64 64),Z2032,Z2032⟩,(R Z3047 u124 124),(R (R Z4782 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5246 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1418 20),(R Z6508 u44 44),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),(R Z7629 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3614⟩,⟨⟨(R u1 Z420 1),(R Z5559 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1592 93),Z6658,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R Z7796 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4012 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6008,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1851,(R Z6856 u44 44),Z1851,Z1851⟩,(R u120 Z2880 120),Z4466⟩,⟨⟨(R u24 Z1158 24),(R Z6206 u44 44),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),(R Z7258 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z4818 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4857 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,Z6352,Z1307,Z1307⟩,⟨Z2187,(R Z7381 u44 44),Z2187,Z2187⟩,(R u120 Z3305 120)⟩,⟨⟨(R u65 Z233 65),(R Z5280 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),Z6554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,(R Z7716 u44 44),Z2478,Z2478⟩,Z3710⟩,⟨⟨(R u76 Z542 76),Z5720,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1749,(R Z6708 u64 64),Z1749,Z1749⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7830 u44 44),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4182⟩,⟨⟨(R Z986 u84 84),Z6060,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),(R Z6925 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2962 60),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4903 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1357,Z6406,Z1357,Z1357⟩,⟨(R Z2241 u111 111),(R Z7546 u44 44),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3382⟩,⟨⟨Z295,Z5433,Z295,Z295⟩,⟨(R u29 Z1505 29),Z6590,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z7745,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3823⟩,⟨⟨(R u76 Z606 76),(R Z5830 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1787,Z6798,Z1787,Z1787⟩,(R u120 Z2773 120),(R Z4250 u79 79)⟩,⟨⟨(R u20 Z1005 20),(R Z6100 u64 64),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1969,(R Z7017 u44 44),Z1969,Z1969⟩,(R u60 Z3005 60),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5178,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1404,Z6438,Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z7604 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z380,Z5501,Z380,Z380⟩,⟨(R u29 Z1554 29),(R Z6626 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z7771,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5980,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1824,Z6839,Z1824,Z1824⟩,(R u120 Z2822 120),Z4386⟩,⟨⟨Z1128,Z6154,Z1128,Z1128⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7153 u44 44),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u60 Z3054 60),(R Z4801 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z5253 u79 79),Z139,Z139⟩,⟨(R u60 Z1426 60),Z6516,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u47 (R u45 Z2383 45) 47),(R Z7690 u44 44),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3620⟩,⟨⟨Z478,Z5572,Z478,Z478⟩,⟨(R (R Z1629 u16 16) u64 64),Z6666,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),(R Z7800 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4019 u8 8) u103 103)⟩,⟨⟨Z908,Z6016,Z908,Z908⟩,⟨Z1855,(R Z6862 u64 64),Z1855,Z1855⟩,(R u120 (R Z2889 u88 88) 120),Z4546⟩,⟨⟨(R Z1195 u88 88),Z6214,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z7274 u44 44),Z2136,Z2136⟩,Z3207,(R Z4825 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4831 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,Z6244,Z1200,Z1200⟩,⟨Z2171,Z7318,Z2171,Z2171⟩,(R Z3258 u111 111)⟩,⟨⟨(R u76 Z176 76),(R Z5261 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1445 76),(R Z6532 u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u47 (R u45 Z2394 45) 47),Z7699,(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3642⟩,⟨⟨(R u76 Z499 76),Z5608,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6678,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7811 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4046 u8 8)⟩,⟨⟨(R Z932 u84 84),(R Z6026 u64 64),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1860,Z6869,Z1860,Z1860⟩,(R u49 Z2895 49),Z4572⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4868 u8 8) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,Z6368,Z1329,Z1329⟩,⟨Z2223,Z7496,Z2223,Z2223⟩,Z3319⟩,⟨⟨Z267,(R (R Z5291 u79 79) u103 103),Z267,Z267⟩,⟨(R u93 Z1494 93),(R Z6566 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z7729 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3759⟩,⟨⟨(R Z564 u79 79),Z5746,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1755,(R Z6724 u44 44),Z1755,Z1755⟩,⟨(R u113 Z2719 113),(R Z7842 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4196 u79 79)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z6072,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1936,Z6965,Z1936,Z1936⟩,Z2989,Z4708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5093,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z7558,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3422⟩,⟨⟨Z315,Z5464,Z315,Z315⟩,⟨(R u29 Z1510 29),(R Z6602 u44 44),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),(R Z7750 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3859⟩,⟨⟨(R u76 Z611 76),Z5855,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1800,Z6807,Z1800,Z1800⟩,Z2780,Z4333⟩,⟨⟨Z1042,Z6126,Z1042,Z1042⟩,⟨Z1975,(R Z7046 u44 44),Z1975,Z1975⟩,Z3038,(R (R Z4772 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5225 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,Z6494,Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7613 u44 44),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3566⟩,⟨⟨(R u80 Z388 80),Z5527,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1565 29),(R Z6636 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R Z7777 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5994,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1834,Z6846,Z1834,Z1834⟩,(R u120 Z2868 120),Z4401⟩,⟨⟨(R Z1144 u88 88),Z6180,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2072 120),(R Z7208 u44 44),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4808 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4838 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z6266 u44 44),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2180,(R Z7363 u44 44),Z2180,Z2180⟩,(R Z3263 u111 111)⟩,⟨⟨(R u76 Z185 76),(R Z5267 u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1477 29),Z6540,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u47 (R u45 Z2398 45) 47),Z7706,(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3649⟩,⟨⟨Z510,Z5638,Z510,Z510⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6686 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z7819 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4138⟩,⟨⟨Z962,Z6034,Z962,Z962⟩,⟨Z1864,(R Z6873 u64 64),Z1864,Z1864⟩,(R u113 Z2933 113),Z4600⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4878 u8 8) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1347,Z6382,Z1347,Z1347⟩,⟨Z2230,Z7516,Z2230,Z2230⟩,Z3337⟩,⟨⟨Z283,(R Z5298 u79 79),Z283,Z283⟩,⟨(R u93 Z1498 93),(R Z6574 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z7734 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3767⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5763 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1760,Z6735,Z1760,Z1760⟩,Z2754,(R Z4210 u79 79)⟩,⟨⟨(R u20 Z998 20),Z6082,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1951,(R Z6985 u44 44),Z1951,Z1951⟩,(R Z2994 u124 124),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5122,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z6424 u44 44),Z1388,Z1388⟩,⟨(R u76 Z2283 76),(R Z7581 u44 44),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3454⟩,⟨⟨Z329,Z5475,Z329,Z329⟩,⟨(R u93 Z1530 93),Z6610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7754,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1814 u103 103),Z6813,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2803,(R Z4340 u103 103)⟩,⟨⟨(R u93 Z1082 93),Z6134,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,(R Z7100 u44 44),Z1987,Z1987⟩,Z3044,(R (R Z4777 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5237 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1414,Z6502,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z7620,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3589⟩,⟨⟨(R u80 Z397 80),(R Z5543 u103 103),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1581 93),(R (R Z6652 u44 44) u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R Z7786 u64 64),Z2574,Z2574⟩,(R Z4002 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6002 u44 44),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1848,Z6850,Z1848,Z1848⟩,(R u120 Z2874 120),Z4426⟩,⟨⟨Z1148,Z6198,Z1148,Z1148⟩,⟨(R u120 Z2076 120),Z7249,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4815 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4849 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z6278,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R Z7378 u44 44),Z2184,Z2184⟩,(R u120 Z3298 120)⟩,⟨⟨(R u65 Z221 65),(R Z5272 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),Z6548,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2474 80),(R Z7713 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3696⟩,⟨⟨(R Z533 u12 12),(R Z5682 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1734,Z6696,Z1734,Z1734⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7823 u44 44),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z4162⟩,⟨⟨(R Z983 u84 84),Z6050,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1868,(R Z6882 u64 64),Z1868,Z1868⟩,(R u60 Z2947 60),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4888 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1354,Z6394,Z1354,Z1354⟩,⟨(R Z2237 u111 111),(R Z7532 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3353⟩,⟨⟨Z289,Z5422,Z289,Z289⟩,⟨(R u29 Z1502 29),Z6582,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R Z7741 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5810,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,(R u120 Z2764 120),(R Z4234 u79 79)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6090,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1963,(R Z7002 u44 44),Z1963,Z1963⟩,(R Z2998 u124 124),(R (R Z4760 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5160,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1400,Z6432,Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z7590 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z5482 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1535 93),Z6618,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z7767 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3878⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5974,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨Z1819,Z6833,Z1819,Z1819⟩,(R u120 Z2817 120),Z4368⟩,⟨⟨(R u24 Z1107 24),Z6146,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2035,(R Z7138 u44 44),Z2035,Z2035⟩,(R Z3048 u124 124),(R (R Z4783 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5247 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u60 Z1420 60),Z6510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2363 109),(R Z7631 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3615⟩,⟨⟨Z455,(R Z5560 u103 103),Z455,Z455⟩,⟨(R u93 Z1594 93),Z6660,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),(R Z7797 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4016 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6010,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1852,Z6857,Z1852,Z1852⟩,(R u120 Z2883 120),Z4496⟩,⟨⟨Z1161,(R Z6208 u44 44),Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R Z7265 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3195,(R Z4819 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4858 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1321,Z6358,Z1321,Z1321⟩,⟨Z2188,(R (R Z7382 u44 44) u64 64),Z2188,Z2188⟩,(R u120 Z3310 120)⟩,⟨⟨(R u65 Z239 65),(R Z5283 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1490 93),Z6556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2479 80),(R (R Z7717 u44 44) u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3713⟩,⟨⟨(R u76 Z546 76),(R Z5727 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1750,(R Z6712 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2682 49),(R (R Z7831 u44 44) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4184⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6062,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z1906 109),Z6946,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2965,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5062 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,Z6408,Z1358,Z1358⟩,⟨Z2269,(R Z7547 u44 44),Z2269,Z2269⟩,Z3384⟩,⟨⟨Z296,Z5434,Z296,Z296⟩,⟨(R u29 Z1506 29),Z6592,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),Z7746,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3824⟩,⟨⟨(R u76 Z607 76),(R Z5831 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1788,(R Z6799 u44 44),Z1788,Z1788⟩,(R u120 Z2774 120),Z4314⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6108,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1971,(R Z7019 u44 44),Z1971,Z1971⟩,(R u60 Z3006 60),(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5186,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1406,Z6440,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z7605 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨(R u80 Z381 80),Z5502,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1555 29),(R Z6628 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z7773,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3946⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z5986,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1825,Z6840,Z1825,Z1825⟩,Z2828,Z4388⟩,⟨⟨Z1139,Z6156,Z1139,Z1139⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7154 u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u60 Z3056 60),(R Z4802 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5256 u79 79),Z141,Z141⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6518,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u47 (R u45 Z2384 45) 47),Z7691,(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3632⟩,⟨⟨(R Z483 u12 12),Z5579,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u80 Z1644 80),Z6668,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2591 49),(R (R Z7802 u44 44) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z926,Z6018,Z926,Z926⟩,⟨Z1856,(R Z6863 u44 44),Z1856,Z1856⟩,(R u120 (R Z2890 u88 88) 120),Z4550⟩,⟨⟨(R Z1196 u88 88),Z6216,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R Z7275 u44 44),Z2156,Z2156⟩,Z3208,(R Z4826 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4833 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z6252,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2176,(R Z7325 u44 44),Z2176,Z2176⟩,Z3259⟩,⟨⟨(R u76 Z178 76),(R Z5262 u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u76 Z1451 76),Z6534,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u47 (R u45 Z2395 45) 47),Z7702,(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3644⟩,⟨⟨(R u76 Z500 76),Z5620,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6680,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7816 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4122 u79 79)⟩,⟨⟨(R Z933 u84 84),(R Z6028 u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1861,Z6870,Z1861,Z1861⟩,(R (R Z2916 u41 41) u61 61),(R Z4590 u103 103)⟩⟩,⟨⟨⟨Z35,(R Z4871 u8 8),Z35,Z35⟩,⟨Z1330,(R Z6374 u44 44),Z1330,Z1330⟩,⟨Z2224,Z7498,Z2224,Z2224⟩,Z3320⟩,⟨⟨(R Z270 u8 8),(R Z5292 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1495 93),(R Z6568 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R Z7731 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5753 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1756,Z6725,Z1756,Z1756⟩,⟨Z2731,Z7844,Z2731,Z2731⟩,(R Z4197 u79 79)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z6074 u44 44),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1937,(R Z6970 u64 64),Z1937,Z1937⟩,Z2990,Z4730⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5097,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1370,Z6418,Z1370,Z1370⟩,⟨(R u76 Z2277 76),Z7559,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3424⟩,⟨⟨Z320,(R Z5465 u103 103),Z320,Z320⟩,⟨(R u93 Z1527 93),(R Z6604 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R Z7751 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3860⟩,⟨⟨(R u76 Z615 76),Z5954,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1811,Z6808,Z1811,Z1811⟩,Z2785,Z4334⟩,⟨⟨(R u93 Z1070 93),Z6128,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,Z7082,Z1976,Z1976⟩,Z3041,(R (R Z4773 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5227 u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1411,Z6496,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R Z7614 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3569⟩,⟨⟨(R u80 Z390 80),Z5531,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1567 29),(R Z6644 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z7778 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3994 u8 8)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5996,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1837,(R Z6847 u64 64),Z1837,Z1837⟩,(R u120 Z2869 120),Z4414⟩,⟨⟨(R Z1145 u88 88),Z6182,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2073 120),(R Z7220 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4811 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4841 u8 8) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1255 29),(R Z6268 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2181,(R Z7370 u44 44),Z2181,Z2181⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z190 u84 84),(R (R Z5269 u79 79) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6542 u44 44),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2435,Z7707,Z2435,Z2435⟩,Z3689⟩,⟨⟨Z512,Z5645,Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6688 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7820 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4142⟩,⟨⟨Z979,Z6036,Z979,Z979⟩,⟨Z1865,Z6875,Z1865,Z1865⟩,(R u113 Z2934 113),Z4602⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4881 u8 8) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,Z6384,Z1348,Z1348⟩,⟨Z2231,Z7517,Z2231,Z2231⟩,Z3339⟩,⟨⟨Z285,(R Z5305 u79 79),Z285,Z285⟩,⟨(R u93 Z1499 93),(R Z6576 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z7735,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z5797,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1761,Z6742,Z1761,Z1761⟩,(R Z2757 u56 56),(R Z4220 u79 79)⟩,⟨⟨(R u20 Z999 20),Z6084,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1956,Z6987,Z1956,Z1956⟩,(R Z2995 u124 124),(R Z4754 u8 8)⟩⟩,⟨⟨⟨Z87,Z5143,Z87,Z87⟩,⟨Z1394,Z6426,Z1394,Z1394⟩,⟨(R u76 Z2286 76),Z7582,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3456⟩,⟨⟨Z332,Z5476,Z332,Z332⟩,⟨(R u93 Z1531 93),Z6612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z7757,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3874⟩,⟨⟨Z671,Z5962,Z671,Z671⟩,⟨Z1815,Z6815,Z1815,Z1815⟩,Z2807,Z4352⟩,⟨⟨(R u93 Z1083 93),Z6136,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R Z7106 u64 64),Z1996,Z1996⟩,Z3045,(R (R Z4778 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5239 u79 79) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1415 20),Z6504,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2360 109),(R Z7622 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩,⟨⟨(R Z402 u88 88),(R Z5551 u103 103),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1583 93),Z6654,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z7789,Z2575,Z2575⟩,(R Z4006 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6004 u44 44),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,Z6854,Z1849,Z1849⟩,(R u120 Z2877 120),Z4450⟩,⟨⟨(R u24 Z1154 24),Z6202,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),(R Z7250 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3158,(R Z4816 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4851 u8 8) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),Z6280,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z7379 u44 44),Z2185,Z2185⟩,(R u120 Z3299 120)⟩,⟨⟨(R u65 Z226 65),(R Z5275 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1487 93),Z6550,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),(R Z7714 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3707⟩,⟨⟨(R Z536 u12 12),Z5701,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1735,(R Z6700 u64 64),Z1735,Z1735⟩,⟨(R u120 Z2660 120),(R Z7825 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4164⟩,⟨⟨(R Z984 u84 84),Z6052,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1869,(R Z6883 u64 64),Z1869,Z1869⟩,(R u60 Z2958 60),(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4896 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R Z6398 u64 64),Z1355,Z1355⟩,⟨(R Z2238 u111 111),(R Z7538 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3373⟩,⟨⟨Z292,(R Z5423 u103 103),Z292,Z292⟩,⟨(R u29 Z1503 29),Z6584,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z7742,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3816⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5818 u103 103),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1770,Z6793,Z1770,Z1770⟩,(R u120 Z2771 120),(R Z4235 u79 79)⟩,⟨⟨(R u20 Z1003 20),Z6092,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1967,(R Z7009 u44 44),Z1967,Z1967⟩,Z2999,(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5167 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,Z6434,Z1401,Z1401⟩,⟨(R u109 Z2316 109),(R Z7596 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z5483 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1536 93),Z6620,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),(R Z7769 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3879⟩,⟨⟨(R u80 Z708 80),Z5976,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1821,Z6834,Z1821,Z1821⟩,(R u120 Z2818 120),Z4378⟩,⟨⟨(R u24 Z1108 24),Z6148,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2041,(R Z7145 u44 44),Z2041,Z2041⟩,(R Z3049 u124 124),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5248 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6512,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2365 109),Z7688,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3618⟩,⟨⟨Z459,(R Z5561 u103 103),Z459,Z459⟩,⟨(R Z1604 u79 79),Z6662,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2587 49),(R Z7798 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4017 u8 8) u103 103)⟩,⟨⟨Z883,Z6012,Z883,Z883⟩,⟨Z1853,Z6858,Z1853,Z1853⟩,(R u120 Z2887 120),Z4510⟩,⟨⟨Z1167,Z6210,Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z7272 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3205,(R Z4821 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4860 u8 8) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1322,Z6360,Z1322,Z1322⟩,⟨Z2189,Z7490,Z2189,Z2189⟩,(R Z3313 u124 124)⟩,⟨⟨Z244,(R (R Z5286 u79 79) u103 103),Z244,Z244⟩,⟨(R u93 Z1491 93),Z6558,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2480 80),Z7718,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3715⟩,⟨⟨(R u76 Z547 76),Z5733,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1751,Z6718,Z1751,Z1751⟩,⟨(R u113 Z2708 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4186⟩,⟨⟨(R u20 Z991 20),Z6064,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1917 109),(R Z6952 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2978,Z4656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5065 u79 79) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1359,Z6410,Z1359,Z1359⟩,⟨Z2270,Z7552,Z2270,Z2270⟩,Z3385⟩,⟨⟨Z297,Z5436,Z297,Z297⟩,⟨(R u29 Z1507 29),Z6596,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R Z7747 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5845,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1789,Z6801,Z1789,Z1789⟩,(R u120 Z2775 120),Z4316⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6114,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1972,(R (R Z7021 u44 44) u64 64),Z1972,Z1972⟩,(R u60 Z3009 60),(R (R Z4769 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5213 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1407,Z6444,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z7606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3503⟩,⟨⟨Z383,Z5516,Z383,Z383⟩,⟨(R u29 Z1556 29),(R Z6630 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z7774,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3982 u8 8) u79 79)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5988,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1828,(R Z6841 u44 44),Z1828,Z1828⟩,Z2831,(R Z4390 u103 103)⟩,⟨⟨Z1140,Z6160,Z1140,Z1140⟩,⟨Z2067,Z7165,Z2067,Z2067⟩,(R u60 Z3061 60),(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5257 u79 79),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6520,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u47 (R u45 Z2385 45) 47),Z7692,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3633⟩,⟨⟨(R u76 Z488 76),Z5580,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u80 Z1648 80),(R Z6672 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),Z7806,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4024 u8 8)⟩,⟨⟨Z927,Z6020,Z927,Z927⟩,⟨Z1857,(R Z6864 u44 44),Z1857,Z1857⟩,(R u120 (R Z2891 u88 88) 120),Z4553⟩,⟨⟨(R Z1197 u88 88),Z6218,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2157 u41 41) u44 44) u46 46),(R (R Z7277 u44 44) u64 64),(R (R (R Z2157 u41 41) u44 44) u46 46),(R (R (R Z2157 u41 41) u44 44) u46 46)⟩,Z3209,(R Z4827 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22465 ok22465)
