import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s12568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108857557303352) (lf 57349) (lf 57349)) (lf 2056371) (lf 15906676941) (lf 100065222443062)) (node (lf 86321394720901) (lf 48933703852103) (lf 9372058511608756486326) (lf 8265060173910305767468)) (node (lf 10671546511) (lf 14430134419) (lf 3260711) (lf 137998642249748)) (node (lf 3154436111) (lf 15101305041) (lf 9664315459) (lf 882780299661443080))) (node (node (node (lf 4630618117) (lf 1062957271447568452) (lf 4630618117) (lf 4630618117)) (lf 16980091037) (lf 17114718383) (lf 1144026465202847820)) (node (lf 783713206245908614) (lf 114912455614661) (lf 9445872513900345131228) (lf 8265006135112823734324)) (node (lf 1400995) (lf 9003002017000365523092) (lf 3547567) (lf 137999850209318)) (node (lf 12148170899) (lf 7047258181) (lf 1008913530995081268) (lf 7305577262904345001996))) (node (node (node (lf 4764917767) (lf 129749620686936) (lf 4764917767) (lf 4764917767)) (lf 565315) (lf 16309182643) (lf 1144000075715428380)) (node (lf 12147925139) (lf 59928551661581) (lf 2105597) (lf 8265105227498765598796)) (node (lf 10847144907794593103878) (lf 53332287332425) (lf 3514795) (lf 140750642962500)) (node (lf 134702859460773) (lf 7047274567) (lf 1144037463741677664) (lf 140746884317196))) (node (node (lf 1122437) (lf 8412670170696942895236) (lf 139104664330421) (lf 864777995108745246)) (node (lf 118209782210711) (lf 61028331806735) (lf 3293461) (lf 85221278679048)) (node (lf 1417261) (lf 14832803997) (lf 3482023) (lf 138002668781648)) (node (lf 855784546461073558) (lf 197919140266056) (lf 810742500590780460) (lf 82470352125974)))) (node (node (node (node (lf 1204357) (lf 891820484265033796) (lf 1204357) (lf 1204357)) (lf 4362575925) (lf 15906480301) (lf 900825488254632000)) (node (lf 7526974222789667537028) (lf 48933166964745) (lf 17181884660) (lf 8264952088618760306734)) (node (lf 1581215) (lf 64327403610133) (lf 3375413) (lf 1130512368188047382)) (node (lf 96218744414351) (lf 843877) (lf 123158389719136) (lf 891787498916200456))) (node (node (node (lf 9463472261) (lf 936857581124190278) (lf 9463472261) (lf 9463472261)) (lf 4362592287) (lf 16040960209) (lf 138548129792078)) (node (lf 114908697059469) (lf 114362699792580) (lf 9335178535360133824700) (lf 7896107283534492270646)) (node (lf 10773348923200854310916) (lf 48934106488855) (lf 3342661) (lf 16845045816)) (node (lf 16308920467) (lf 7315693605) (lf 1008918477656555596) (lf 8707610877302113878028))) (node (node (lf 13355786375) (lf 1663171) (lf 16980549875) (lf 8264916051025648255006)) (node (lf 14295670933) (lf 130305886871749) (lf 141304224555201) (lf 1144037459110920270)) (node (lf 15503581351) (lf 1810635) (lf 3211625) (lf 108862053744710)) (node (lf 1098981675319574676) (lf 7986798663) (lf 954848892573876252) (lf 78072305614862))) (node (node (lf 1138699) (lf 98531217785703672605851654) (lf 17114783987) (lf 918821190637289502)) (node (lf 10134659209) (lf 53331750395977) (lf 3440925) (lf 1130533257969762312)) (node (lf 3020201997) (lf 794703) (lf 3449251) (lf 138005219033176)) (node (lf 1107989974220062870) (lf 15906726091) (lf 1144008873016803372) (lf 891802892078989348)))) (node (node (node (node (lf 1597575) (lf 1153030369411907652) (lf 1597575) (lf 1597575)) (lf 4094074909) (lf 139104127393965) (lf 1144019868133081152)) (node (lf 7527046286980976582788) (lf 44535120437257) (lf 2072827) (lf 8264961095818015064110)) (node (lf 1581201) (lf 117112149942421) (lf 3359031) (lf 1130533258909286422)) (node (lf 131403384938639) (lf 1876163) (lf 86866653634590) (lf 936823496263729160))) (node (node (node (lf 13221601413) (lf 1071965570348023878) (lf 13221601413) (lf 13221601413)) (lf 12819292319) (lf 15973843152) (lf 1144030863249358932)) (node (lf 936828446616682632) (lf 114362699776136) (lf 1153061709118554302) (lf 1008911876090347584)) (node (lf 12148056197) (lf 118211661586583) (lf 3457357) (lf 891820488761327684)) (node (lf 64325255864341) (lf 15906676933) (lf 123151745400899) (lf 882782499758440460))) (node (node (lf 11208417415) (lf 42336097181701) (lf 134706483601589) (lf 7895990176750040891422)) (node (lf 10671546515) (lf 130306155323533) (lf 3318163) (lf 1130481580922486792)) (node (lf 1360036) (lf 2056403) (lf 3342697) (lf 1130533262130511942)) (node (lf 31339772698647) (lf 16040911047) (lf 783713206245113886) (lf 891794095985967124))) (node (node (lf 13624500363) (lf 1035937878814244998) (lf 17114783959) (lf 1008893184392675358)) (node (lf 1302683) (lf 15101206729) (lf 3178789) (lf 1130512367516958732)) (node (lf 130304812884133) (lf 1040471) (lf 3391869) (lf 138004682096744)) (node (lf 1564861) (lf 68726792233005) (lf 1008901983707070510) (lf 882796792335859750)))) (node (node (node (node (lf 7158066364012550996100) (lf 107759119564868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16980123837) (lf 17114718443) (lf 1008916277358231624)) (node (lf 96217938911367) (lf 57730333810761) (lf 2072701) (lf 1008901980485697582)) (node (lf 303139) (lf 1098999269653364932) (lf 3350935) (lf 137999849816102)) (node (lf 4362461229) (lf 8929278100447367282850) (lf 107213927071788) (lf 5534662810227242549260))) (node (node (node (lf 4764803079) (lf 1098987168515031110) (lf 4764803079) (lf 4764803079)) (lf 17114325151) (lf 16577896691) (lf 7379409283991684235292)) (node (lf 7748434236364146507923) (lf 1053954476615417994) (lf 2105599) (lf 1008916274136858696)) (node (lf 8412526040113556504708) (lf 135254360342678) (lf 3211609) (lf 107762542116932)) (node (lf 93091568025198314593337364) (lf 15369543845) (lf 1008922877850550356) (lf 891789699013197836))) (node (node (lf 1188989884648439812) (lf 125908377247941) (lf 16443547861) (lf 8264952079822667284510)) (node (lf 14429708439) (lf 8707854109071898132620) (lf 3211529) (lf 882790748243132424)) (node (lf 11745468587) (lf 15101305037) (lf 3211631) (lf 140750777180230)) (node (lf 93696104730989123407855654) (lf 15503777959) (lf 86871082909726) (lf 7305793441184017317910))) (node (node (lf 86321394720907) (lf 44535120453701) (lf 16577650871) (lf 9371954882630858309662)) (node (lf 156134677913612) (lf 14430150867) (lf 3309861) (lf 137998105378828)) (node (lf 1062944631225090188) (lf 1040415) (lf 3383707) (lf 1130537662727225452)) (node (lf 1564851) (lf 15906726061) (lf 98965710815284) (lf 91266445148198))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 108858631045176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 2056363) (lf 15906676909) (lf 954863186225037366)) (node (lf 95117487743109) (lf 57729796874311) (lf 17249001717) (lf 1008900880974069804)) (node (lf 855771350710796430) (lf 1744981) (lf 3309863) (lf 1130494776001740822)) (node (lf 7449468967) (lf 17248821469) (lf 13087408206) (lf 882780300735184904))) (node (node (node (lf 2483200005) (lf 1071964470836527172) (lf 2483200005) (lf 2483200005)) (lf 9298023808193998979228) (lf 140203773452463) (lf 116557896908878)) (node (lf 783713206178758790) (lf 110514274869385) (lf 9445872513900345131196) (lf 8265060178308352278580)) (node (lf 1466531) (lf 1098999269653250196) (lf 3178821) (lf 1130537658029604902)) (node (lf 16308936883) (lf 7047258149) (lf 1008916280780783688) (lf 8707601870102859120652))) (node (node (node (lf 4765048839) (lf 130849266532440) (lf 4765048839) (lf 4765048839)) (lf 581699) (lf 9224480056519836713138) (lf 9371954881531346681884)) (node (lf 14295408787) (lf 1495254455284244548) (lf 17249050849) (lf 9371954907919625748556)) (node (lf 10847144912192639614982) (lf 1549287205854937160) (lf 3539297) (lf 140754334285892)) (node (lf 134702322458773) (lf 7047274535) (lf 711654512695427100) (lf 140746884448268))) (node (node (lf 1187977) (lf 8412670172895966150788) (lf 9298262528114529304756) (lf 7896071241543333707806)) (node (lf 118209782145159) (lf 61028197523471) (lf 3277079) (lf 137997836812296)) (node (lf 3020251173) (lf 16980353229) (lf 3162487) (lf 10402725976)) (node (lf 1107989974220161190) (lf 197919140249672) (lf 900814493138354220) (lf 7305793448880598712356)))) (node (node (node (node (lf 1597573) (lf 891820485338775620) (lf 1597573) (lf 1597573)) (lf 4362575917) (lf 139104127590605) (lf 105562780581952)) (node (lf 7527046280383705464964) (lf 57729259986953) (lf 2015476) (lf 7379517380278345973806)) (node (lf 1843359) (lf 64327135043605) (lf 3391797) (lf 1130517865746268182)) (node (lf 131403384971431) (lf 106994141370981130044981282) (lf 954870333855924252) (lf 891787499989942280))) (node (node (node (lf 11074084997) (lf 1153035867104346182) (lf 11074084997) (lf 11074084997)) (lf 8523358271) (lf 17248936145) (lf 139647641436238)) (node (lf 114908697059465) (lf 936859236700815496) (lf 1153061709118619886) (lf 1008906378532208694)) (node (lf 10773348927598900822020) (lf 65426915254295) (lf 3162439) (lf 16845176888)) (node (lf 8929043885775664726162) (lf 7852564549) (lf 1008918479804039244) (lf 1153012773467504652))) (node (node (lf 10134610055) (lf 1728707) (lf 16443662549) (lf 6641611579735509680158)) (node (lf 117110136348821) (lf 112713566560397) (lf 2105569) (lf 9371954912317672259668)) (node (lf 15503646887) (lf 2056413) (lf 3228009) (lf 138001997561926)) (node (lf 1098977826827436180) (lf 7986798631) (lf 1008892088102420508) (lf 7305793440084505690132))) (node (node (lf 9597722763) (lf 98531217821732469624815622) (lf 16577880279) (lf 8265060166213724373022)) (node (lf 1237129) (lf 14027432137) (lf 3473693) (lf 1130534357481406472)) (node (lf 7315234853) (lf 1040481) (lf 3187075) (lf 17181139032)) (node (lf 35737953558581) (lf 16040943819) (lf 810743600102408238) (lf 891802893152731172)))) (node (node (node (node (lf 1204363) (lf 936856480538820676) (lf 1204363) (lf 1204363)) (lf 8389107765) (lf 9298226494919463764140) (lf 918844284810657864)) (node (lf 96216999387275) (lf 57730333745221) (lf 2089211) (lf 7822320302841473335342)) (node (lf 1843345) (lf 134705007206597) (lf 3408183) (lf 1130534358420930582)) (node (lf 855780147877691534) (lf 1892547) (lf 107212987547678) (lf 74773770731528))) (node (node (node (lf 11074183301) (lf 140750776631366) (lf 11074183301) (lf 11074183301)) (lf 17114325175) (lf 17181819088) (lf 1008923973939626070)) (node (lf 1543675923) (lf 15772262603) (lf 1148555360443678910) (lf 8265105220901695832128)) (node (lf 15369412773) (lf 135804116066455) (lf 3490125) (lf 1130512371275055172)) (node (lf 64324987297813) (lf 15906676901) (lf 139646433083459) (lf 8707745985290935238668))) (node (node (lf 13355901063) (lf 97926681115943860034904130) (lf 16980549861) (lf 8264925058224903012382)) (node (lf 12282159251) (lf 130306960629957) (lf 3514795) (lf 1130484879457419272)) (node (lf 11141415048) (lf 2056395) (lf 3195245) (lf 1130534361642156102)) (node (lf 65424767508519) (lf 16040911015) (lf 864777999537930270) (lf 891794097059708948))) (node (node (lf 7453250302387237781643) (lf 8486466154191170060422) (lf 17114783927) (lf 1144001175227056158)) (node (lf 1269907) (lf 14027399313) (lf 3195173) (lf 85221547114508)) (node (lf 130303739076749) (lf 712735) (lf 3416479) (lf 138005084799080)) (node (lf 1548467) (lf 13429720636300764741676) (lf 1144009972528431150) (lf 882796793409601574)))) (node (node (node (node (lf 1409359877) (lf 1062957271447437380) (lf 1409359877) (lf 1409359877)) (lf 12685058221) (lf 16040943791) (lf 1135017066924834888)) (node (lf 711647915559436422) (lf 48933703852041) (lf 208915598835772) (lf 8265096203806836424750)) (node (lf 319523) (lf 990909030104334484) (lf 3375425) (lf 1130511269750145062)) (node (lf 167130062766124) (lf 1876069) (lf 1008900885470511148) (lf 7305550241306580729868))) (node (node (node (lf 2617368583) (lf 140750776762438) (lf 2617368583) (lf 2617368583)) (lf 1581121) (lf 16443662547) (lf 7379472334386467536924)) (node (lf 1220629) (lf 1679437) (lf 17249067233) (lf 9298167929425630068808)) (node (lf 1368103) (lf 135254360244374) (lf 3277145) (lf 138001863344196)) (node (lf 99517816152213) (lf 1892455) (lf 1144030866671910996) (lf 8707754992490189996044))) (node (node (lf 145140366778374) (lf 8412670172896167502018) (lf 16443547829) (lf 9297969747952281223198)) (node (lf 14429642887) (lf 8707854107422429315212) (lf 3293449) (lf 1130511267736879112)) (node (lf 11611234443) (lf 16980386013) (lf 3244399) (lf 140754334302278)) (node (lf 100617327796375) (lf 197919140266084) (lf 963857191340261406) (lf 882787997316579350))) (node (node (lf 95117487743115) (lf 48933166964805) (lf 140204310421719) (lf 8264925065921484406828)) (node (lf 1279055281468375052) (lf 16309199059) (lf 3162407) (lf 1130485979371716622)) (node (lf 1062952877763674252) (lf 1843297) (lf 86871082819614) (lf 1152998479547695112)) (node (lf 1564843) (lf 139104127639725) (lf 954862086713409588) (lf 891820483057057848))))) (node (node (node (node (node (lf 1106053) (lf 6980042808) (lf 1106053) (lf 1106053)) (lf 2056347) (lf 16980484301) (lf 1008906381753581622)) (node (lf 112709673787525) (lf 44535120453641) (lf 17181884660) (lf 9298167914032467279916)) (node (lf 1302685) (lf 64327403610181) (lf 3326247) (lf 137998776074262)) (node (lf 7449468943) (lf 17248821457) (lf 116561319952468) (lf 1153029265873731592))) (node (node (node (lf 4630683653) (lf 140750642544708) (lf 4630683653) (lf 4630683653)) (lf 4362592311) (lf 1144045712696983726) (lf 117657408553038)) (node (lf 79724190736521) (lf 114912455614601) (lf 9445872513900345000124) (lf 9298167918430513791028)) (node (lf 1351717) (lf 1761367) (lf 3195205) (lf 1130538757541249062)) (node (lf 12282388627) (lf 7852630117) (lf 1144024269602144328) (lf 1153011673955860492))) (node (node (node (lf 9597689991) (lf 17180721240) (lf 9597689991) (lf 9597689991)) (lf 1614019) (lf 2007157) (lf 774706002561171486)) (node (lf 99516339626131) (lf 1495239061920055308) (lf 17249050849) (lf 1008923970718318670)) (node (lf 12282355879) (lf 1549291054346960968) (lf 3342691) (lf 936857584546742342)) (node (lf 846776247694688404) (lf 7449927751) (lf 900805697045331996) (lf 1153051256375050252))) (node (node (lf 13490069641) (lf 1630279) (lf 2023543) (lf 8265006123018195828766)) (node (lf 7896026205551422750854) (lf 1712209) (lf 3375389) (lf 85221278810120)) (node (lf 24741897609229) (lf 16980353181) (lf 3252619) (lf 16845176920)) (node (lf 1107989974220161174) (lf 7449976939) (lf 954857688666898476) (lf 882795692824231972)))) (node (node (node (node (lf 1138823) (lf 8707755023276515573828) (lf 1138823) (lf 1138823)) (lf 4362575901) (lf 139104127590573) (lf 954868683783176256)) (node (lf 7527046286980976582794) (lf 48933703852101) (lf 2097398) (lf 819750794927980590)) (node (lf 1286289) (lf 1531287650685190164) (lf 3424565) (lf 137998776336406)) (node (lf 105015105872015) (lf 1892581) (lf 1008913529384468508) (lf 1153030365385375752))) (node (node (node (lf 13221568645) (lf 108858631192646) (lf 13221568645) (lf 13221568645)) (lf 12953575607) (lf 17248919761) (lf 1008922874427998292)) (node (lf 14026940557) (lf 110514207752328) (lf 9445881521099734106302) (lf 9298167919530025418806)) (node (lf 12148121765) (lf 65426780905495) (lf 3293511) (lf 138004682096696)) (node (lf 1482805) (lf 6778560549) (lf 117653516173379) (lf 7305793435686459179020))) (node (node (lf 11208351879) (lf 1613893) (lf 16443662517) (lf 6715398556030482104350)) (node (lf 7822230220957683957892) (lf 130305886871693) (lf 3162371) (lf 9372081019704308629600)) (node (lf 8486322024707295297670) (lf 1810587) (lf 3260777) (lf 108862053875782)) (node (lf 1098981675319459988) (lf 6912794663) (lf 1144000076923781148) (lf 882786896731209748))) (node (node (lf 13624254603) (lf 1035945575462789314) (lf 16577880247) (lf 954849988058923038)) (node (lf 1220745) (lf 15101206733) (lf 3490077) (lf 1130537656016338952)) (node (lf 7315234829) (lf 794655) (lf 3219847) (lf 17181925464)) (node (lf 171528109367350) (lf 9224444023324234301610) (lf 900815592649981998) (lf 90166933520420)))) (node (node (node (node (lf 1597579) (lf 936856481612562500) (lf 1597579) (lf 1597579)) (lf 4094009373) (lf 1957999) (lf 109960827093064)) (node (lf 96216999387271) (lf 48933166948361) (lf 2056435) (lf 8265042160611307880494)) (node (lf 1843393) (lf 121510330671253) (lf 3277113) (lf 1130537656955863062)) (node (lf 1071961176664260774) (lf 1925315) (lf 1008893184392585246) (lf 140746615881736))) (node (node (node (lf 13221666949) (lf 1062958370959196230) (lf 13221666949) (lf 13221666949)) (lf 12819226783) (lf 17181802704) (lf 1135030261064368224)) (node (lf 10134659219) (lf 13758980235) (lf 17249067261) (lf 9298167925027583557696)) (node (lf 15369281669) (lf 135254360342726) (lf 3539277) (lf 936856485035114564)) (node (lf 93089501971846011145191444) (lf 16443547845) (lf 139651063988302) (lf 1153029266142167052))) (node (node (lf 13356032135) (lf 97926681079912863791333380) (lf 16980549845) (lf 9371729702649489375262)) (node (lf 14429642899) (lf 121509793800333) (lf 3547567) (lf 1130485978969063432)) (node (lf 1360008) (lf 1126020867216195738) (lf 3244397) (lf 1130537660177088582)) (node (lf 65424767508503) (lf 16577781959) (lf 900806796556959774) (lf 1153030366190682132))) (node (node (lf 1155085) (lf 1035945575395639430) (lf 16577781975) (lf 8265105202209998159902)) (node (lf 1269899) (lf 15101206673) (lf 3227941) (lf 137998105247756)) (node (lf 846771849111306380) (lf 1040463) (lf 3506557) (lf 138005219033192)) (node (lf 1548459) (lf 16980484331) (lf 864790094165835828) (lf 891803991590617126)))) (node (node (node (node (lf 4630585349) (lf 1071964470836396100) (lf 4630585349) (lf 4630585349)) (lf 16980091061) (lf 17114718439) (lf 112159850348620)) (node (lf 783705509597364358) (lf 57729796874249) (lf 208915598770236) (lf 8265105211006091182126)) (node (lf 1351843) (lf 1098999269653364884) (lf 3408193) (lf 1130512369261789222)) (node (lf 3691421747) (lf 7315726437) (lf 1008913530458210348) (lf 639588118806249484))) (node (node (node (lf 4764852231) (lf 114356189331536) (lf 4764852231) (lf 4764852231)) (lf 1441187619047702584) (lf 16443662515) (lf 8264925057125391384604)) (node (lf 46732801187861) (lf 59928820162629) (lf 17249067201) (lf 9371954905720602493000)) (node (lf 10846928735012479320070) (lf 48934106603593) (lf 3318163) (lf 107762542248004)) (node (lf 134702322573477) (lf 7449944167) (lf 1008923977362178134) (lf 1153030365653811212))) (node (node (lf 145140366778372) (lf 7822338331541218279556) (lf 16443416757) (lf 9297978755151535980574)) (node (lf 14429905047) (lf 61028331806791) (lf 3326217) (lf 1130512367248523272)) (node (lf 11745452171) (lf 14832804045) (lf 3285391) (lf 114359611883600)) (node (lf 105015642742935) (lf 1621353597059760200) (lf 1008893187614048286) (lf 891795195497594902))) (node (node (lf 112709673787531) (lf 57729259987013) (lf 135805995245751) (lf 8265006130714777223212)) (node (lf 14832345229) (lf 14295916691) (lf 3211559) (lf 137998239596558)) (node (lf 1062952877763625100) (lf 193520556769360) (lf 109962102702152) (lf 7305793433487435923464)) (node (lf 2056383) (lf 130307900154029) (lf 1008905282241953844) (lf 107758045659192))))) (node (node (node (node (node (lf 1138821) (lf 7674737355146901635140) (lf 1138821) (lf 1138821)) (lf 9224227824150015983770) (lf 16980484269) (lf 1144014370574942262)) (node (lf 6346382602072256233604) (lf 57730333745223) (lf 17181884660) (lf 9371954890327439704108)) (node (lf 1302673) (lf 48933972254741) (lf 3211569) (lf 1130511268676403222)) (node (lf 61026049777679) (lf 140752589652176) (lf 123154966773827) (lf 7674737322161552801800))) (node (node (node (lf 4630814725) (lf 936857580050448454) (lf 4630814725) (lf 4630814725)) (lf 4362592303) (lf 17248936173) (lf 123154966773838)) (node (lf 9731956877) (lf 114912455598217) (lf 9445872513899808129212) (lf 9371954894725486215220)) (node (lf 10773348927599370608674) (lf 65426915254343) (lf 3293509) (lf 138001997414456)) (node (lf 16308953267) (lf 7315693637) (lf 112163272900684) (lf 7305658327697637818380))) (node (node (lf 11208302727) (lf 1630403) (lf 68727329169461) (lf 7895981169550786134046)) (node (lf 12147925125) (lf 1495254455284244492) (lf 17249050817) (lf 1144031961552699470)) (node (lf 11745419399) (lf 1810643) (lf 3178857) (lf 1130517868967493702)) (node (lf 1098981675319574692) (lf 7449927719) (lf 85771571281948) (lf 882783598196326414))) (node (node (lf 1646729) (lf 43435608825863) (lf 13798700558169410289718) (lf 900806792127774750)) (node (lf 1237141) (lf 44535523156041) (lf 3391773) (lf 137997836943368)) (node (lf 59926403964941) (lf 794711) (lf 3277175) (lf 138004547862616)) (node (lf 1107986125593821334) (lf 16040960235) (lf 1008900884195442732) (lf 882795693897973796)))) (node (node (node (node (lf 1204359) (lf 8781541999571487998020) (lf 1204359) (lf 1204359)) (lf 4094074925) (lf 130307497500845) (lf 1008911879311720512)) (node (lf 7527046286980775231620) (lf 57729796874309) (lf 2097396) (lf 7896026214343152943150)) (node (lf 1843357) (lf 134704470319301) (lf 3506485) (lf 137998776467478)) (node (lf 131404458746023) (lf 1925349) (lf 900827138461597726) (lf 936823495189987336))) (node (node (node (lf 11074117765) (lf 1062958370959065158) (lf 11074117765) (lf 11074117765)) (lf 17114341567) (lf 17181819116) (lf 1135023663994601556)) (node (lf 14026940553) (lf 114362699792520) (lf 1153061709118619838) (lf 9371954895824997842998)) (node (lf 15369347237) (lf 135804116164807) (lf 3342663) (lf 138005219033144)) (node (lf 31339638464533) (lf 16443613413) (lf 117660831105102) (lf 882782498684698636))) (node (node (lf 13355835527) (lf 46734412161093) (lf 139104664576213) (lf 783713201815928862)) (node (lf 10256777044238822162438) (lf 130306155323589) (lf 3285391) (lf 1130480481410842632)) (node (lf 11208532105) (lf 1728715) (lf 3309929) (lf 138001997692998)) (node (lf 1499191) (lf 16577847527) (lf 774706006990356510) (lf 882786897804951572))) (node (node (lf 13624270987) (lf 963880284776317062) (lf 17114783975) (lf 963857187447881758)) (node (lf 10067542152) (lf 14027432081) (lf 3522845) (lf 140754333794312)) (node (lf 103915460010125) (lf 712783) (lf 3375485) (lf 138004547862632)) (node (lf 1414164371881738282) (lf 1941613) (lf 954858788178526254) (lf 7305793449980110340134)))) (node (node (node (node (lf 1597587) (lf 1153035866970128452) (lf 1597587) (lf 1597587)) (lf 8389107741) (lf 13503516619794991923246) (lf 954873081829687368)) (node (lf 96217938911371) (lf 57729259970569) (lf 2056427) (lf 8265060175009817395246)) (node (lf 1008911880251736208) (lf 134704470204565) (lf 3359035) (lf 1130538756467507222)) (node (lf 1071961176664260750) (lf 1990851) (lf 1008913529518686238) (lf 140746616012808))) (node (node (node (lf 13221798021) (lf 1071965570348154950) (lf 13221798021) (lf 13221798021)) (lf 17114325167) (lf 7986913395) (lf 1144037460319125600)) (node (lf 14161436819) (lf 15772246155) (lf 17249067261) (lf 9371954901322555981888)) (node (lf 99517413499013) (lf 118211594469526) (lf 3490133) (lf 1130517868833275972)) (node (lf 93091568025198314593337380) (lf 16443547813) (lf 963886881576763476) (lf 891789697939456012))) (node (node (lf 1122313) (lf 97926681115941660810297348) (lf 16980549813) (lf 7379508364282998194206)) (node (lf 10671546503) (lf 130305886822541) (lf 3178761) (lf 137997836550152)) (node (lf 1343624) (lf 15101305045) (lf 3309933) (lf 1130538759688732742)) (node (lf 65424633159703) (lf 16577781927) (lf 918821195066474526) (lf 81370840498196))) (node (node (lf 42334217805837) (lf 1646665) (lf 16577781943) (lf 9298167906335885885470)) (node (lf 156134677913620) (lf 1008921229187940496) (lf 3260709) (lf 85221547245580)) (node (lf 1062952877763674276) (lf 647199) (lf 3539325) (lf 17181925480)) (node (lf 1548443) (lf 15906726093) (lf 900818891184865332) (lf 891803992664358950)))) (node (node (node (node (lf 2483134469) (lf 140750642413636) (lf 2483134469) (lf 2483134469)) (lf 16980091053) (lf 16040911023) (lf 954875280852942924)) (node (lf 783713206245908618) (lf 57730333745161) (lf 139104664527037) (lf 9298167915131978907694)) (node (lf 1368227) (lf 1098995421161226388) (lf 3522881) (lf 137999850078246)) (node (lf 12282405043) (lf 7852597349) (lf 107214463942708) (lf 8707502790911056789516))) (node (node (node (lf 2617434119) (lf 140751447720016) (lf 2617434119) (lf 2617434119)) (lf 140750441922748) (lf 16577880275) (lf 1008892084881047580)) (node (lf 10182981059645083369476) (lf 44535388872717) (lf 17249067233) (lf 1008918473160114252)) (node (lf 10847144912193109418018) (lf 53332287348809) (lf 3408225) (lf 138001863475268)) (node (lf 103915996881045) (lf 7986815079) (lf 1135030264486920288) (lf 76972793987084))) (node (node (lf 1122439) (lf 8412634141899923931268) (lf 139104664461525) (lf 9371765731446508404766)) (node (lf 118209782145171) (lf 44535523106831) (lf 3277077) (lf 1130517864806744072)) (node (lf 15771984011) (lf 16980353237) (lf 3342703) (lf 138002668650576)) (node (lf 135801968320663) (lf 1621353597059760200) (lf 1144001176435408926) (lf 891795196571336726))) (node (node (lf 112710479093899) (lf 40136939708425) (lf 140204310323415) (lf 7527172396562072010796)) (node (lf 1302559) (lf 16309215443) (lf 3227943) (lf 1130512368053829652)) (node (lf 1433647) (lf 141302345474257) (lf 109964250185800) (lf 7674728314962298044424)) (node (lf 1466539) (lf 16980484325) (lf 1144013271063314484) (lf 107759119401016))))))
set_option maxRecDepth 524288 in
private def p12568 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec00c4533869e0b62161c533058513161ad84c4915f0ed412f40b985fa02e2262c4c51151071e09681c6915b0be419b48ab888a0722454c40710a9229e1ea826c912f07fc0bb420f841e01dc05e80fa911f03ec29884ea8aeb0f5445145338a6615d22b3c3cd0281153e145888c809701342b340138202012c00980e4814f01ac053809c809f013c28c42578616095a130c3b904c1007e1d1801e84e70ee401b826280b7016c139854f07c1098601b8260911b153c139805a90c70e8426dc4db07b921661de82dd111d213e1e3888c8af30c9442d416985060f7200fc01f02d204a22b5c025035e04aa0a1c03f03a2050a1c6c38d10c115a606a80b889630f34021818305ba12c22b3c1910a5f0f4c42f42bf8a5e0afa193c041064d109e21383868a4b0c5c13143df87a2216a0efc03f03bd0f2629283c887570d5c18d439f873e0f7a15fc021057d095e1d582568ac30ca4067408980da02221f1c3cd019d0f861f1838907c109be024826e8abb0ad4039452f909e14ba2a0c3c104d114f601d88588a5f0e841ee42bf857e21da282c48f08721232258c505096101e603c80188a0b14bc282814080ff047403f4187878a061a196c11f10c5090e121832c8a43010c44b44d182321342093c119024d04ae08c812a84a70904129413d823604f2135c24304d5050608d8140827f046c09f43c985260f22277c52109dd14de2a085368a671504299452d8a7a14b2298c5610a6114362b4850c8a2315e428844cd8aba159a001c56b099a000a44ec3d104d9220e01e889c83d3091c0f448818512220a0e6c2470399032e08e80ca85f7125417d44b180862202048c0f1012109d61248274894f124425340b981e602e2221c495088512ae24984aa895f124c25744a5892612c215cc249057104e608e813884bb091412e4263848a098a1f6c49707d9128e24884a48943124425141ab89221282091c1230355040e078810290e7085c24d425f848a097a12dc24504b50236249808c89bf015426f4869848a21a2425c36310950346068801882fb0a4c439417982f207d40be48a585462182451c04910c10f2601283c89143012428cc3d110c1141628c850490e70094439884f079121ee43d83de89f70ac443043c984820e8427d432784862282062c3150189095e12082568287046c0a141df82360f0c1934187823622740c383c8829b014408f81df0299137628c84dd00b52286194826a911b046c4464859878622522b6c04f10b515961d083bd07b9151602a88588a5714ac2b584d700b50e2e282838b0a321512067c03f019d157e1f284168aa715b42a9455b8aca156a051c16d074e0b0444940138026028a28bc4170a0a14642af41ef8af2145c0f7489f81660c1c01280be912b046c44a489d878a0b8c134489783a2225a191c47903cd0c7e18f834706450b5602182d48a7311e419d4261848a0982193c1d102850b5619382d500bb046c02e45258a4a0c1c2b685390689224e1f283f285ab224c29642cb85aa0b2c1aa432f865e0d5244dc4690731220e01c83268ac715ac2b1405d8796220a02dc05b0002017244cc01d1115225e08d83cd028522560c08140879314b44498140864f090c1e4832704d515462a88504912714f42814891873a0f7a447c3df04d221e42a3488d83060502445c24107560c1412b443d80aa10f243ac2f9067113ee183825684e3091427d41d783ae09c22a8c5190aa20f6a196c3c9065a09aa26dc54f00b209ce29e84da83d30f54024827283cf079c0fc81e8814b00a4052888889c7046443a427182360f0c01f814284db091c13640cf823602cc0e88143019e14042ae84e2839b013c13841cb839a07cc0e540cb877204e2062c31106a9021e035808680ff09141dc8139018a032c00c807f04c52226035808a910f047c0a6c3d702992216122835706b2098a17dc2fb0885220e0e9814291030f34134c24304d121fe121804304d521f608f83d3073121ee0508546887f0e6424a843f06a90956120825490f315ac2954129823204a221dc495087521de12083a1051e095221dc43b06a921d60d783a3004604aa439c3a105260f7a048c0d90205023611c84b0800f0234003809085d70bac21a487188be113c1cc44a989220d7c22a84a8894f0d8c253486f892212942538439075e0e6213ac3eb0571014e02982748667124c23484ae84eb091c19983d504e9138611b84b289a30e8c094431389a21382187c30f06260d52436c24701ba09d2259c493096514562ae851490d70f7c279854890d30ee401b825e8a4f14f429344f38ada13ca039c0f500e514ee2ae853a90cf01bc04d426f848e09ba430c24704e110f61238860837b06f41db843d08c5219600980e490c7124c0a683d307ae12ca430c3d904e1217e08f814c90bb0d7418d485b848e09d242cc24707b209d226fc11f07b2053225dc4bb097a12d435a44cf899e137c05f48578aba137a2aac5650aa9215624884a690a715b429248518a1a15a427444ad892612b2427c5250ada1522426c1590329134e26985748243048409182069097124410f84110951147e28f823c8ae71474273c57309cd2126096821b02e9142e2b9850a908f092412583548a3f13b428e44fb876a0982050c56b09f5027e04f800d0141135626a851e8ae30be418e44ed8ae615c2269c4d309d9) (ReplayFast.packedGroup 6 0x21a418482c50f6614d426d84ef003603ea13ac2ed05ea10ac00387c284db0a2c41f400d85ea0bb400382f1058e106c1e8851904da0034002827509361be437b87bf052a107c3d8449b852e0a7c3d786f50de6107e12e825f018a0ed61da890488371ee414f87b6858f1ed402b82f505da001c214842b05e20b942be857f0bc6184c2e282c707e2186c1ad8855093606ac0f881f5043a18242fb81990bda054c20d841f0326155c438804f0f4202f430b42c7858e14d427788988f6b0bd4176800708560bc421e87bd05e20bb417a842b0852001c3e1805702ae21a43e284db003a1ed241fc2890f7d09a613c82bd074e09a400082548e930f0c3a44403843a0d6c201427f84fe241c3c6482b907e20ac408828d1065241e4088295106509fe483879504fe207a483c27b05121e1241fc907103e09e441f490784ca0a04483487f8216027a293c3cd10fd0b0616080210a4e028a483c81704f620aa482c3570ae1240e20283af89821272106c21f075d068610681a0835303cc0d447818f020a3c3c94901842a03e229cc0dd0a71177e0068005011d131e19f83410b6d068626380f8818303040d044c386d60db42ef417b89ce159c03a821b02f607fc26148ff87b20e62018c2d7006123f60af83ec91f723a4479c78111e61e4a47cc36b0ad123de14b881291b3085446c48f5841a03e2474c8e9103209fc41648f384fa1e22474c28b052e20220d0c301034115a62f485f303321842042c085003106860d0856885f707e417d45d3917e104a1d8c827107a0a2c3c74031876200c22e8c5d30b9e06642e840cd844a0762007c00f000a0332461c44b118512761af88e882c702f40b180f682f3085c27384ed0ace127403a817890a30ecc09c43f387e61a921d7c40d08a61282116c35f063108661d78462826f0864116813687170674428411b82360e2c09f48ef88d623ba478c46b08ea0fe2477c47507ed10fe1ea843e91ab087c46a48dd825e0542428c21110a203da269c47110e905e61f78178836f06740db41a9892a06a410343f383d61ab2109c0f709a6084a11fc23f07e506c60d888dc823f047408f81508e8b0d7c3a24851817a2142476c4050355059e0b381ee88170d8c20548e582a223940aa440b8816114c0d548eb88aa123a474c4550355239e1bb868288e712e423941b1842e06c20b1c4e509d207bc286816291cb00ac45548e3805603ba469c459091d03de10880bd01ed08f6112823c8363139c27680f7036221ca428c8510371230e22c83988b53092c12283188643115c24742db86ba0b6c1a783208ae7087422b88c284630c041aa41e584620792223c5a90b560062119c233088d152e20e84ac898f15cc11e423f8aaa152a09bc4c7047d00a610d81370051167610b80f683770bfc235844d0b3905d60dd8206805300a40ba404782ae054402388868a5f011c297447388e6225a0f2c47901c20792025c23900952346260848e896704b40bc408d8982101c0f9404d811a1064469404b809a012c25944a7880a129a06bc10101dd034606b80d0865b116c247414d825a054204cc217029a03da04bc099012d05362698872809b0534196804d11a1012e025832d00a2040a04bc097003116760d184428b37166c2ce839889c311c427048e190b60aba46fc55509e900c60188262896708e425948dd89aa08f246dc421085d05de0968177038911de42c842e88db11b423b83989183019c096815690b3106c20f83988367008c0d943c9850621620b4c3c102d10afe14782be80ff0a4c1e44035806a01fa44ac03b1129226610a88c083e708740f94567842e03e21b2c0430acd08861b2822084af0a5444c4243804a095a020c0410485157e17183c5030a157a017c3b3005d14961da85249193091c464449b8432126a065c0370195108e11b84230292213246cc23d0ae62302261c21709ce13b407b84c310e50d661ac82ed070d235e21084b90119225e11c84ae83e7115c250417783fe07cc0968176838f086c0968897038d1226238848891ab1044253489b88de226a469c239011a12bc20e889a91a308e4081402f805e05cc09c487b85920b4c1aa4863875e14a2184c01d10c506ce18481b3017d149601a85248e9321ec0a0474588aa128a398c8d10e921d14146873091a3234439c82810e69234613d82790eb9233e0758338830f010c0c348cd804e0eb4094456b875a15aa2b2c88d0ac9232e1d08254919303cc07a811f00aa0062463c2170939231623883348e9b0ce413742cf8e9a0b3c13e82930e911d36398873d050e1ce2167c8c50e990a9e1d8802d054e0b3a462c27b0ec5230e25a84a29177184c2e280770bc5155e01988ba84d700e4135452987ce21f2167c2cf04bd137626e852889b700e41ce828b0782136a293c5570a4e0952431c29700720f0443148c180ee03e2200c0c901dd0fde1fb8401073122fe1d883af063108862608220917b125c1f5c3eb06a922ee0e188aa917305740cb48b787fe0fd41cc48b5869e0ce2459c3e9057122c6031815691570edc09c451188e21232284c471095d079e0a281e68993108411b84a4815302a40cb44c58a22142224dc35b0935130e05d88aa8937132442a416382c606d2223c473095d088611088548807130c22b84a287f3100c1fc83988427084c223849a8107087c262407b8106)) (q (ReplayFast.packedGroup 6 0x124c20a801310be073c0f6823b068a02b447c4013840607f40cb80a911110006027801b092e12541a8826500721b9c1e080410dc60f842a38879064e1b5400086db048a0ee408d887d0292052c1eb86eb066a220c00986d08003006c01c804f0dce0f04371817d0da600cc00086df00820f842a38879064e1b54028811d0dde10b437486e30dce0f041f0854710f20c9c36a817d0da602d436f8265049a0ab41d0849308561bac44182c10da21b3c03580190b4a132c1b585a28003013c00d80390dce0e8402083c102d20afc2a485470d9e214c43c805d0dd60164134800107661ba202cc3d3092e124c16f842503221b42000c3c1092e12442a0826900021ba402c88ca80bb006c01c86e7074205a42a388790a92214c1e082bf0d9e010424b849105ba0f2413480010dd20294465405982e604f2020c01b00721b9c14386e28073049c02e852b024e013c01c811b07ae1dd424b8495048a0ee443e8771029605241dd826b1106010419286fd00261c3a01cc039024e1cfc00e805909ae21e426c88530eca095c44087730eea120c3bb413d8576104a093c28b0a9e0f82074c88d073d029615d83b3014305cc209405d85121d92027c01b02a901161c2875e80770e741ed401b829e011413b804f01d601742ba820103fa078413b802b04061254249835100760cdc04f84810772097c1e7819501d2006c38e87090ea61d2c0e8818305321a3c3a382ed067e1a4200dc28705061c7c00d80a1014903a639482870e4d02960218521109e1c4a02ec0eb009e01140a780a5007609dc04f805d0e960984393871d0e121d5c19580cf0dfe0c5c24540a581d6011413b83510e99017614382830e3e1ca43b4801b00860174050c39d0aa1027e04f827d050e1cea04fc74b05261cca027c0eb029e1c84395870f009e1d3c1e680ed0eca1584380404f829e1c84022827701d6027c0c181810ee2013c37e409f8e421cac3878277013e013c3b883c701da1d9438080cf064a0cac0f48774813f1c84395870f03a208040fe81e104ee080c0c980a10ee2027c0768701014a0f1c067832503d102963b283510eee0e143488339067e1a3a050c4970926029204fc7610dfa1dc4170868c808b053c022809f01421cac39080e901d61c3a074c497092600fc0a181d1109e0eec09e82750ee1011604f80a1029e125c0fe849304020f842a4885301d6078407483c30a7a049c24a849306a21c1437d870d008a04fc38b81870e120cdc0218481109e0f3c3894187892e0d4c102834b023a091c1ea843f02360ecc1db87070e221c5407d870b054a073209fc70d06a211940e982d5067204fc384818307be1c4a093c03f0286075c0a0884f0e5a1cbc0bf812681d3053c075809f10f21c0c074803b0e3a0c9c38f40e981d6053c3818719040207f40f0809f07c2153429d856306a203a41ea87250e3e0ce419581d500ce1aa2074c187048e125c24a811d02360e6438d83b70e4603a439281d5086e119c195871e81d3125424980e90901061e1238497092a124c08e83bb077e046c1cc87250e360edc240872301d30c9438f8305068502961e88424813f151c291814f07c21cac39080a50e9e027c16a8764813f053c2a383e10e42148c052874f079a010c3ba81e30282140c2968527064a027c1e7811b01d21cfa04fc721079a010c0a085030a5a149c10181fd032a1dc40c384b10dfa1d84055809f02021c3c194876481d3148c24a81fd0926080424081e10eee120c3b9824301d21c020f1c775029e1c8424b849302fe060c3b88127879e109208dc497092a047412283b9073103ee1d28305057a094a052c14f0e42125c1018353040a07f41a58351023a091c07d873f02361dd421f839b07660edc097876506321dbc3b983051116094c01082bb057a1be43b080a5054a064c37e81810d25046e0a780fb0e7e090412387210e56125c24a81fd0926080408e84650796074c0f1812707320e6c1d983b70ede1dcc21b811b0ee209b413ac17f084909b639081d30796012409f8501099a15e4233411b83060f9408d41278e42074c10181fd07a206543b8818300ce1a2a07dc2470e421cac24b820306a6125410281fd0696080408e83b9054610fc1cc877503c60f440e981950ee2060c345403d91220e7c3bc403b87820f0c38e401b8ece0a9c3af400d85da0bd421580070f86003417a82ed000e006c215877a80370bd41768007085210ac17888a101f6006c01d803d04da1eec3d487b307820e84093426d800e00f41ce87bd0f560f04093c3dd0a8e02841b2817f10fd00f601d803c80af05ac094403b90d2054200dc0fb05e2228417a82ed000e10a4215801b007500f601e827d050e1eba01ec7ad05261eda00dc8a1003500ee17a82ed000e0bc4172803d0746049c1e1803b07ba1e7c2a4816b09e6015a093c3a30f521e9c0b583c110d6015a01ec2ed05e200f43d4879f0f4600ec43483a10f6500f61ce803d0f4e1e6c01dc03b024d00f61ce83c1007a0f742a3887901d61e741938798807b0e7401e87ab024f06043a440fb85e2228417a82ed000e10a4215814f00361ef43d283c1000e0b941d183dd0a9213cc02b816b0f89015e33f863b024e04a446682110046223c162401b8f820a1c3de400d8f6a0bd4176800708520bc4172800d04da09d402b80070bc6184c2e2821502a6) (q (ReplayFast.packedGroup 6 0x3b43ef87d300421fac0a787f7019e0f1c21588368037004c00540178016091c122801710220a4c41d4017848a09ec1438824802b002c19f832500b60914125801b00d603b4050831b0b7e0d8400b803a80270914009827b050e1ffa009c247048a200c14987fa8023091c122801110160a644034011850e0a0440a400b848a007c01e808b003e016c122800b002220643e48841074e004c2158843078a0f9417181850abe00e402285590ff20944279814f00ae1fb2009c8450023002c045801f048a09f43e3881b0022091400f827d00b6002c3e3808b1036004c3f287fd09ea138c07687cc80270f040a787f1112a13fc008c55b0abe013c40e400b8022016c055808b003e091400a80270576027400583c104fa206c1ce804f103a010c0a787e502d6004a021c39d078205fc3f880430aa20502027c42b103d002e00a801100b602ac04e801f00160f141e6884303221fe2005c08b002a004402d80ab004e027404d800b08562112005c245103221041d3817f046a0aec005805b003e210c0228267009e053c3fc884d028213f40828553010e028c3df404f90820e9c3f680ad009e2332022c84107ca00e420b87f90ab2053c2a980ad112500e61e28038804f009c13b805b0156091412382cf008a0bda04fc0af00b5022e2168845048a007c13e881e804f091c122809f0ec9007e12382451012016c05a87f5105a0a3c413814f0fd20eb4013800b002a02bc05d801f09a2015c3db8161011502ee123805b048a202405a87f51002053c3f4882d09ee215c27a8555051e209c1d68027106610ac21680eb01da20c441787dd0fa205ac44981af0166093c05f408b81160b4441740b5848e0914404805b105a0f0c1d0880101d61f742a881de815b1fb40b58840807b02b401e8812815b0a0c13c881880b70914123805b014b23a4144829f052a202a02dc0a5048e091402d80a984f60a1c3c140a188aa0282052c247048a23ca050c245049608b2035c4c70b7a0cf42dc405b8efa0146149878a808b0924125806a80770914125833f067a16341d5858a802f00ec00d801680670924125837f06a9006e0198247048a006c028873105ca0e1402d827b0eb1006e0198247048a006c1728385008a09ec3ad4051848e0924122824b00a220ac035c38106a900ce1238249048a092c01982e510560e0c00d873106a900e602181830a2e213a00bc245048e005c01c806b007602641468299101502661238245100e0a4c414406b80760914140827b050e2052027c8df112500e601c803b009e0a3c13c82471059013e01c80170076091c413803d84fa20f201cc017048a204c1238245101200ec14182451031005e00b8039015e162200bc03d0b3a13bc2bb8873088a005c01c85b90076091c122831f04fe039c45685bd09720dc42e0403d802e00e42dc803b048e0914125803d04fe120c19a85890b7a041c1b98596807b02ec122831e8073005c17282450072013c01e853f09ce13b42ce856710e6231c05d8075088a0fbc16d8584807b00ec1be833f06d600f42db806b0b75013e01c803b04ee0bda01cc10706d20db42c9401785ca00ec109801706820df429f84e709da231c1f7803901320bbc2d3859f1132013a04cc0390b05013e0bd859880730da400bc03904260b941ca83930722005c008800b072e00542c485a1015a0bbc223804f07de0fc4259859a809f0b0c463403985ca00ec127804f007214fc1be858905de16aa02dc75d070a1daa022c0450ed900ee02d803a80bb162401d805d048e091405782a880bb091c12282f3055500f6122824b10ba00f402e406b848e092c462405d86ba16a202dc247048a019c1564059848e092c1b3836906d616bc46285b4806701641c283810065016612288170e6e1cd4028c383108d00ee020803a809f139c276859d061621ca020c1130afd00f622280bb013100ee01d858f06da168a01dc1070afd00e61828307013100ce12287410e86211a010c82d035e008c41d80eb0fbe008418984f902560ea42168834804302cc011889f036602fc4058839060600b4138401d842e147c463401b803600743a582790ebd0076146827b0e8d006e399873705021cea009c3e5047e00ea000c04f002609dc21e80130002006c36e874f053e1d2a009c033000200743a780210e8e004c01c85650ea500e6215875a803b013c009811d00820edc019805b003a1dcc3b284dd111500ce01c8033002500e60098001009e04741dc80388043004c000804f023a00841db80398082016c3a74021809e006c01083d902360b941ec805509f5008601c83ef0042004c000803d0e9d00e601080130002013c08e803900a20ee402080e90ea9014601c8021002601441d9803d911a00f2028c0390042004c000804f092e124408e80410eaa1ccc1cf801d057e1524378885310ee0aec05087508083125c24a824711fd00e6000804f092e125408e874f0ede091c1ec80408043004c0008497092a04741dd811b004200e43a7876f048e01061d983988073016c0094021804200ce02d873e80430e2400e82bd09ba0952009c001009e006c24b8495023a1b9c36e824707b2046c1cc839b07660edc09781350dd21b5c37683e10a9a14ec28a854910a61b6c02a83d90dc603ec182888b0dbe094c01082bb0d9e00cc00986ea806710ac37740138dbe) (ReplayFast.packedGroup 6 0x13040f2409f86ea1a0a04ec1db01c219ec04f809d0d11027e086863d0d2207ec0f5819d04162264274850d06e61a7404f869b017a03ee0da8125116103860cc88e7020e192204fc0ab096e038408f80fb013e113c17d41fd80c605520fdc1070ca507de1bb86be83df066434b41ed83d606da070c2f901c10616173818483cf12e41194195902a20f414a8790814323ec05280a0822f02ac00b820d032a045a03dc433086a049c1ff805b090e112403d88e483cb115c0f983ff07ea016c24340ad815a127208bc449022d02b605683ff07ea016a0eac36706d21b1a0bec36903a903861af88bf02f9004e070801283c7170c03b85ce812b024c04a801883c30da41b58672837f173403b85e8823f12dc08f4175837e05d20cac4b5032903fe11480fe83bf12d426441dd8042050a09ec4b90279076e25b823281a3085406841c786d20db4330416b82d60eba0cfc2f3086905de0dd845b008905a615b88fc8043008408480e9098504b609680331091056e0ad807282b311f402240f985fe03e20a6c347039e15d419b40f988fa03e2095c4df110e0cea008c5050021047e055809f022f011420e84aa81c70a7c149877e812303640424029843605da010c37b01c6045c06c8021018200a4071837b0042045c095811f012223040104091804202440438483038d024601080e306f6045c06c833b087a0532014c159046a021404880c70052035a07fc22b044a197a010c1db06d2074c07185c70bf2008407f819f02d1008607183690bf2171c311821301ee18a4273851d0076180423c8020833f087c06c819e83b70da430541698bb218a4109862302d20dac31540db85f211c426984b909560cd406d851883af130446a400f90c2003c07740f381e608c20e9c36d06d21762071c16303a5037e07180df003107561b68668817714e421e80ba83a7041426141d186d218aa0e7c3470671073620783fd0089071622b884a82eb00040ba41b380e622d415b8164810b08d404241af85fe0ce20d3c34106f9067e43a84a9081a0fec0b2403b841200ea0cbc42109c1065610680808327108c21082370972236c256846900f1061e1eb8480828f051c02f8154830b093c162418386da0da43374129899610d2001c4f10252000a0c0c385103d05b61bb86c4823f047c24641438286176c085863306d21892035c06b032d052e2048434802b0d7c00a401f89ca15bc00f88c682870ddc312412982da04a40a183690b65027625a809c8287050c094836706d2052a0bdc12d1161050e0bd8143025105f617c835f092206ac42a845f03e207dc07d83eb094905ee1b6812882db0dac094409d892215cc0f9821d08ae0d1c1ff83f5013a02040fc84430956107402c416b815a0ffc1fa816588ea11ac02240ab883202aa094c1290b0e041c0b2416981b2134a0b2c1290b2a0ddc2d8408b891a022c1754163897214420a5c4b9047214242d6414386d216420a0c475091904fe23884b9112d04f620e8042826b1124035412f84ba096c002838c8253044c094412b833e0792094c129021615ea094c37702261602081c06501dd02160428102823f04b40234099823e026207dc11f01f5027e08f809e8093047c0244023823e008a013c11f004d002e08f800a812f047c04b408b823e022a043c11f010d021608f8084809b047c0264081823e020203cc11f00f101ae08f806a80bb047c02e405b823e016a02cc11f00b1015e08f8056809f047c0274045823e011200cc11f0031049e21983e7086900ae0aa802b02a104860ee81db040d02b622a84c10909026625a80ad013102fe26580be81370d7c04d40a9851202a2055c4b7015501b6166806c823b0a94450411b842a058a026c4b9009903ee04f84ae81f3069c22140e9845e12f428440d18a3614740f784e702ca2402067c4cb06b102fe17884328177037419140b586da0de41bb86c8815b11bc2348059075d02ae1fa84a503e207ec42a834907d9028e0f5838a80fb065c03e8192814302a43be409f88fe11ec022409d89460d3425781210101026e230857080930f3c42a83e7009102663a283af03e20ccc256841d00b101b61f4806d0571002e00588c2812f002c068408b801623ba043c00b11e102160058096809b002c02640818016226a03ec00b0a5101ee005886280f3002c1fc406b8016216202ec00b08ed016e005846c80b3002c45b405780160fda027c00b00f50126005886e808b002c1cc401980160062021c4710955010602488a4807b00b412e403b83d608f201cc191084900ce0ff81f50389009e005807d0109008e005808100f10086260848c802711e40f3400b80b2004c005401f842a05b407c401b880a088200bc21f080e128200ac21f1151002e005805c8027004c00580408027091c12282f105510046231848e8017002c00d80110016007c143801b002e016c1238245013e0b3c39f8033002610b4215882110460f14075801501da1f6c3e780b3019e1fcc0a787e702d60ea40d780230252162427b8341099d007e122801b048e1fec122801b048e202c00f801700b610b4215880d101e0e741de83db0a92008407684f30fde1f2c0a784e30fc50086122801b048e202c1e1805b01d600543ec80cf01da1f2a00fc01b0022002a00dc00b04f60a3404c801700160a4c13d805b04ee091c07580150036)))) (q (q (ReplayFast.packedGroup 6 0xa0c3c9411b80fa03a414c82810f1503a614e829b01d101f603e83b1053e0a24414408783d6067408d401b810e06bc03c40138026006a03fc01300fd04f600986048247004c2f8411f80261a7a08cc0130d59045e009862c820b004c35a40fb80261a9207bc0130bcd03c6009868481cb004c2e540e38026189a070c0130ced036e00986ba81b3004c36640d7802618da069c0130d79034600986b8819b004c30c40c1892a125c022409f820e044c00980c1013e004c1b78670818305b433a408d898a033203dc07b011a03040ca82911031030614e88f6816f004c30785e7033217c205ac01307e5008600980210bb9029600981990c1d02860098634813b004c2fe4091820a0244087809780261772048c10f010b004c01040258026183a010c3770c4d004e01280a50042004a032c05b091900ee16b855c804b04441b68013004a041c0c98084804b004c06984b9016a004c0bd8024803f007c247402581a6079c04e80d303ce041c04b8013020e02dc25c80c1004a14fc01d84ed0cb6195c4398179088a21a40fe84890a8a053c13f402586d202840be866701b60094336403b8a86135401d864d0cba089c068401f80ca007c292809081a7041c04240d1842214fc0d885428183043407180130326038c06882f300ca12e406082ae81a3038c08380130972018c0fe88b1016a10f4434827f06da18e2063c20903d9027e1b6809e816f130408b4033816e0392009c013022200ca012c2e9034d000e0128119000615aa009c01303a502e62608434815b034c0564033802600cc0e3409786d21982019c36d0066004c05c4033812e00ca05cc369017100ce1b68032818308cc07d40b9823e193a019c1e1002700cc009804d0972234a019c10701c100760df86208027041400e813f0025007608380a48027004c08480b9020e03042f7401381ae042408380c7017200cc2f286310bf6183400e80130c0500761158215033a00ec0f5851d01a2236400e850b036e187c317844506c6130447640d7820e050c05c810706e218c2063c0b9020e172205cc10701720dac08486108173041c05c80e3020e031c1b380130285031e1b58033018e139c28e80d70076181a06bc0330bfd031e07b85fe808700242ef8865011d00ce0d6803306ce010a060c5e503321832054c063080102961b38142812f12e4264403386da00cc0f08033032e0282048c2f3024502161b681e08067235c0198061012100ce01980848123024409e4085810a04f2019c45d00b200cc0ab823501e200040e081bd0386081c04b80ee8067113422d8235018e00ca048c0c1012100ce09880d7006601aa042c0d90182021406388e3039502861b3818280a323ec05080a50152014209ec36b03a904ce0a4815481d30a1441640bd868e14ca023c15d0ab9010e02380430222050a023c36d0086011c07481e0808702f40238043028604cc1b6819902f6191a099c36d0cc5010e023836d0085048e03282af091a014c077404383c212e4021411f8332191205ec0bd008e0db432540bd86da02f207dc4df03f902f602380bd06d6195205ec36d097202f4021c13d0912010c20c8176813b019404e84df02a902f61b38650808f041c05e8047021217d2072c441024500ae0a8802b10a102f605e81070212011c1b58610808f041c02340e386d60da432040e186d60742023c0470bd602f41b585f28097012c46e4047808e0d9c0ee40bd809a12e41964047808e06642f040478172013425c8473112e04cc02340b9847623e205ac2ef0295007e17982b0803b007c00e81670341027617982ae80f7023403d40098012001407240998446081a046c08d01c60652046c28d05320a6c3c1407d8f220ec4143878680f71e043c74077879e011200dc01b03ae044403b817b003501de03d837900ed01ee08386650cd6027432c40778036126403b807b0976045a03dc07702221ada03bc10700fa006c10f810d00f60714208884b11aa12a422284b50d9619e432180770d4d01ee00d84c1011a045c03d407d8036075c00d808d03b601ee353809d0d85006e00d805989820c8200dc4c100f6044400d867d00b21a0200dc4c1003601ec08886a100b21a8a00dc1070036240c04c80b502d6044403e83710d6501f602c866b06e61b0200dc1070982006c03dc40505de10d200dc01b022201ec1bc866480f70164335805903ed006e260811101720d8c00d84050356111403d80bd0c8601f435b40bd86c6130420281ab0892129c0f8840b015602042a5804480f702e417784c100f502e608880b503be02e433283770d6102e602c81ee816b044435b80590d85024e04988b8815b069406180b8813f0dcc0b6409d80b2101c2608015033e045c00b8445013a02d404f80ad06ea041c33840ad84121abc36586bd033a07ac05e824f0372143c29b830c813f041c05d867106de19d203bc0a300ed02762608117021a190c1ba863e80fb1abc05186ca80ef0ddc355405d83f207fc0d1807c80b301dc2608063116205540a4848f0a0a0edc02c805c812f057404b4077813a01dc260809f06421a2204fc6910cf6043431e820b033a07ac04f816b0d36083c05e84e90a1a03ea04fc69d06e607ea03bc07701c21a2203bc67b035a1304056869b021a18f403b820f09d614c403d82f30d32061434a409d813a066404f868681c3) (ReplayFast.packedGroup 6 0xbc4138035107900be01780471059005e1d580168107033c00b40218042005a040c181002d0036006801680fb0d5c00b407b8996005a03cc10b002d01de176801680c70e1c00b405d870a005a00ac2ad0029010e0218017802e0116031805d008901ce180833680af0be402b8079117e174c06083e9065d0006000815680e3009c007882480cb01943ca401f822a007a02dc05b0f7d01b6038806d0bad0156093805480e3042c00b406f80b61ee2036c3770c390176057805d05de01ac458886900290176057806b087a0552022c1fd116200ac0008048808700ac1c2805d00da010c022884480db1e3441d8027106501ae17982f1002d01963cb804b0f0901763ca879700821e3202dc05b0f5e00d43db405b8082012c3d64055891e1234219843900ed01463f687eb00661f9a007c295001d013e14b800e80970a4c0074047851e003a022c28b001d010e144800e80830a1c007403b8506003a01bc281001d00d613e800e806709ec007402f84f2003a013c29f001d009614c800e80470a34007400b88d606ba000c037077201541ec843d00820a84025800b09be008c058800104c60094056804e804b002c26f80cb077200dc000826307b2008c02a886d015100060008037119210f4150804b07b2010401180b100aa009c165830110b5008e1ec83b9006e2324000843d0542008c21880550096005c442800b09be00bc131802507d2011442d82b901f211f40388451116a014409c4025804a0d52017c88510b600bc02282b301e600640af803b02d100be07c847d087622d415a80de80470f641dc802f002e00dc442843d05420e1c0058022805f005c21e82a107ce04a2012c2f910b5008e25f84248017012c0008037087a0a841dc83d900820514019804700160f9c0118017110a109a011c3b9006e098c08380b1005e05cc02680a90192104c04d804280170ee401b8001087a0a840258033008e098c1ec8041001602c4017817300ba008c02682a107b20104058810704c60514021840080470a8405888c900aa01b4011808f012607c4062830f0391008e01180fd01e5002e00080371192012c019804707b2015400b800b02e6001c01a802510b5002e01b8001009600cc02383d900aa016c42d815d00e60fa41a780370772005c44282630016039c0d9400b80160c7202dc017077200dc44280011192012c019804704c6015400c82fd11660d52023c3d900aa0b5c16482d3008e019400c40338066013608680908067016c1dc843d009601340c7818b07b20154019806b0376216a019c18f031605140258001006e232402a83b9027205bc103803300de005c02781a900d501be464888502260b2c044835480b710f402582a107b201040588129002d01361508430809710f4150805b032210c41ec856d009609cc02d8189031a000401b88c907b2010402682d3059200041aa82ff039a032c0ba80ee80cb03cc42d405b80ca012c139805b081209cc06583d90376015a032c3d90ad9016e1dc843d009609cc02d806505420f642b684df07b2015405380bd05b20ce4159815880cb137c1ec856d08f2073a02dc4df07b20154436404d866221ea025c04b0622019400080370186232402a801900de0d52025c3d9008203bc000803711920f6403280550202016c026804a80b700dc21e83d900aa016c26f809501aa216a032c037087a0f6402a8357062a005c032809510b60354081406587b210f418a8357002e137c02dc10301ba15b2028c1710241012e025831c809b0be42b6404b90ce0c3a024c07b0562003a015c2af00fa003a00ac051001d004e127800f8026003c085804a8027044c007c0cd0026003c06940138972144404f400f86ea0342004c4990092005426081130216020c20180130a0a123c246845300b6003c0758009028605941fa842e80130c940c38009010d003e260849900920054246848f08a6016c475810f010614142018013001e061c015842e801f013424c8049002a0d6c26084030026059423a83f510aa07d41f6834f066e228c007405b8156020202cc1e30bad013624c8049002a004c05f404980920fd41ff84c100c9012600984c1085d004e02c84c1086a12640248015026e0ffc1fa805b080e004c2608487009a02da024c08509820d6c247849f00921232042c0b900b310a4110849900b2005417682f501060bc400688bb09821274468845304b601340f98085087a146408e8005010f22ac0a9408580a214bc472405991a2013409b81db00b20bd4041810b0ba20de42b440598026005a026c4530269012e2ea83770c2900c60198098804b00c4036830f1209008612f83b504b9007e08880178042007c01280170326012c0264025802e11cc010401f81ee008400b88d702460424052401781c6035a00ac0150142005c25c80d906f2038200bc015002e0284012805900c6051c0fe88b1026604c404282f3003e022c470408581b610f4247805108ba09c202cc105023e06640bd80f0804b005400b80a1023203ec08280b5033a07f4458848f02760494246844508ca02340634017802a04440504015802a004c08480970026021200ac013027a004c012809101ca13040098059013a021c00b8015088a028c08b4087802603dc2608225010e23ac08b40e386ea038a03ec07d023603a409f878881c3041c070413f8236)) (q (ReplayFast.packedGroup 4 0x6603d848d00a600544348156802f000c035800180020122009c07b005a004c138848e8027004c12c807b00a9004e016803d04be116403d848e801f004c00b8763001e1cf200bc027009e1ce2009c6e50dc2012c36c4011913a10ca006c06500e22114027881e801700bc0058025008d002e00580370046202a005c0851029001e02080810faa20ec03f88328007020c03380bb00be018407580ed009a01e400f80450042018c02e848d007600642ba8003091e123423a817700820034005801b000e016c019806e801b058c03a812d00b20de400e400b82d200a40064003891a15d419b8351069e002407a806908ea1194247800b02c6005c192801104320e3c1db8003027604ac217817f02ba063c01c803102b6058403a8041002600fc0cd850709e62334028804b006a1fa201fc06d01fe00fa036c0730bf5004e03680130b9100fe01f8073802601b201fc603033a07ac0ec851309ce23d201dc0eb0075000e02080730066012c40187df0fa61fdc3f580b3007e000a039c073100a1f843eb882d07c61fe2039c035106500ee180803b00e5020601a803310890106408808100822092031c06700f6018c075814c810b00cc4144047805e01040258806807715d4467401785f2005a000c02b00020552017c02f1026202401d8818805f) (q (ReplayFast.packedGroup 2 0x14009800b03d21232002c07b000600440154003802e01ec004800d00fa0be4001800506320054007844b08b212340b28475117a015c2174005802e01ec041800d000a00640a08860800b0014469825e803300340018083002e0064456400d8106005c006803d0086005c041812f001b005c001807b0019) (ReplayFast.packedGroup 1 0x601ac03380008007000c03d8005091a229c021400580f6001403b848f000e00b44574007800a000c137807b01da001a002c00300f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12568 : (runProg 6 (evenMask 217) (s12568,get4 s12568 0) p12568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h47 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u92 := (R u124 (R u84 (R u76 Z1459 76) 84) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s12568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7698 u92 92) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u93 Z1495 93),(R u120 Z2772 120),(R (R Z4841 u8 8) u103 103)⟩,⟨Z284,Z1823,Z3051,Z5476⟩,⟨(R u80 Z755 80),(R u109 Z2122 109),Z3503,(R Z6212 u116 116)⟩,⟨(R u24 Z1154 24),(R u80 Z2476 80),(R (R Z4019 u8 8) u103 103),(R Z6841 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7754 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1536 93),(R u120 Z2822 120),(R Z4875 u8 8)⟩,⟨(R Z351 u103 103),Z1845,Z3205,Z5603⟩,⟨(R u113 (R u65 Z875 65) 113),Z2187,Z3620,(R Z6428 u116 116)⟩,⟨(R u93 Z1286 93),(R u49 Z2525 49),Z4452,Z6908⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7818 u108 108) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2939 113),(R Z5171 u103 103)⟩,⟨(R u76 Z488 76),Z1943,(R u124 (R u120 Z3301 120) 124),Z5802⟩,⟨(R Z959 u20 20),Z2253,Z3763,(R Z6566 u64 64)⟩,⟨Z1351,(R u49 Z2578 49),Z4708,(R (R Z7021 u64 64) u108 108)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1762,Z2991,(R Z5260 u103 103)⟩,⟨Z557,Z1987,Z3418,(R Z6002 u108 108)⟩,⟨Z1095,(R u109 Z2362 109),Z3830,(R Z6608 u116 116)⟩,⟨(R Z1407 u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4800 u8 8),(R (R Z7377 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7734 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1501 29),(R u120 Z2776 120),(R Z4849 u8 8)⟩,⟨Z295,Z1827,(R u124 (R (R Z3101 u92 92) u108 108) 124),Z5516⟩,⟨(R u80 (R u76 Z809 76) 80),Z2152,Z3563,Z6260⟩,⟨Z1186,(R u49 Z2490 49),(R Z4032 u8 8),(R Z6849 u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7770 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1556 29),(R u120 Z2869 120),(R (R Z4881 u8 8) u103 103)⟩,⟨Z383,(R (R Z1865 u108 108) u116 116),Z3209,Z5666⟩,⟨(R Z906 u20 20),Z2198,Z3641,(R (R Z6508 u92 92) u108 108)⟩,⟨(R u93 Z1299 93),(R u49 Z2529 49),Z4602,Z6966⟩⟩,⟨⟨(R u65 Z118 65),(R u113 (R u65 Z1704 65) 113),(R u124 Z2973 124),Z5217⟩,⟨(R u76 Z501 76),Z1956,Z3306,(R Z5831 u103 103)⟩,⟨(R u84 Z969 84),(R u109 Z2315 109),Z3794,(R Z6574 u108 108)⟩,⟨(R Z1356 u92 92),(R u49 Z2589 49),(R Z4761 u8 8),(R (R Z7152 u108 108) u116 116)⟩⟩,⟨⟨Z194,Z1788,(R u124 Z3026 124),(R Z5277 u103 103)⟩,⟨(R u76 Z593 76),Z2041,Z3454,Z6012⟩,⟨(R u24 Z1107 24),(R u47 (R u45 Z2384 45) 47),Z3861,(R Z6648 u108 108)⟩,⟨(R Z1411 u92 92),(R u113 Z2713 113),(R Z4812 u8 8),(R Z7532 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7740 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1506 29),Z2780,(R Z4858 u8 8)⟩,⟨Z299,Z1831,(R u109 (R u93 Z3141 93) 109),Z5527⟩,⟨(R u80 (R u76 Z820 76) 80),Z2171,Z3572,Z6276⟩,⟨Z1193,(R u113 Z2509 113),(R Z4223 u103 103),(R Z6857 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7778 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1591 93),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z4888 u8 8)⟩,⟨(R Z402 u88 88),(R (R Z1870 u108 108) u116 116),(R Z3261 u111 111),(R Z5727 u103 103)⟩,⟨(R u84 Z923 84),Z2230,Z3675,Z6534⟩,⟨Z1323,(R u113 Z2554 113),(R Z4631 u103 103),(R Z6995 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),Z1725,Z2982,Z5229⟩,⟨(R u76 Z539 76),Z1966,Z3326,Z5960⟩,⟨(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R u109 Z2323 109),Z3800,Z6584⟩,⟨Z1368,(R u113 Z2613 113),(R Z4770 u8 8),(R Z7258 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1814 u103 103),(R u124 Z3031 124),(R Z5287 u103 103)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u120 Z2073 120),Z3488,Z6068⟩,⟨Z1139,(R u47 (R u45 Z2394 45) 47),Z3874,(R Z6660 u116 116)⟩,⟨(R u93 Z1484 93),Z2754,(R Z4821 u8 8),(R Z7590 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7748 u108 108) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1530 93),(R u120 Z2815 120),(R Z4863 u8 8)⟩,⟨Z343,Z1835,Z3158,(R Z5561 u103 103)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2183 u108 108),Z3613,(R Z6408 u92 92)⟩,⟨(R u24 Z1203 24),(R u113 Z2521 113),(R Z4340 u103 103),Z6885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7784 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1595 93),(R u113 Z2921 113),Z5063⟩,⟨Z455,(R Z1920 u103 103),(R u124 (R u120 Z3295 120) 124),(R Z5763 u103 103)⟩,⟨Z934,(R (R Z2238 u108 108) u111 111),Z3726,(R Z6542 u108 108)⟩,⟨Z1330,(R u113 Z2558 113),Z4656,(R Z7003 u116 116)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1755,(R u124 Z2986 124),Z5242⟩,⟨(R u76 Z545 76),Z1974,Z3352,Z5990⟩,⟨(R u93 Z1070 93),(R u109 Z2357 109),Z3820,(R Z6598 u64 64)⟩,⟨Z1382,(R u113 Z2617 113),(R (R Z4776 u8 8) u103 103),Z7353⟩⟩,⟨⟨Z275,Z1819,(R u124 Z3035 124),Z5306⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R u109 Z2110 109),Z3495,(R Z6080 u116 116)⟩,⟨(R Z1144 u88 88),(R u47 (R u45 Z2398 45) 47),Z3881,Z6680⟩,⟨(R u93 Z1489 93),(R u120 Z2764 120),(R (R Z4830 u8 8) u103 103),(R (R Z7612 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7699 u92 92) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1497 93),(R u120 Z2773 120),(R Z4842 u8 8)⟩,⟨Z285,Z1824,(R u124 Z3079 124),(R Z5483 u103 103)⟩,⟨(R Z776 u111 111),Z2136,Z3505,Z6244⟩,⟨(R u24 Z1155 24),(R u80 Z2477 80),(R (R Z4020 u8 8) u103 103),(R Z6842 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7755 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1552,Z2831,(R (R Z4876 u8 8) u103 103)⟩,⟨(R Z352 u103 103),Z1848,Z3206,Z5620⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2188 u108 108),Z3632,Z6440⟩,⟨(R u93 Z1287 93),(R u49 Z2526 49),Z4572,Z6954⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7819 u108 108) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1675 1) 49),Z2942,Z5186⟩,⟨(R u76 Z489 76),(R (R Z1945 u37 37) u46 46),(R u124 Z3302 124),Z5810⟩,⟨(R Z960 u20 20),(R (R Z2266 u12 12) u60 60),Z3764,(R Z6568 u64 64)⟩,⟨Z1353,(R u49 Z2579 49),(R Z4751 u8 8),(R (R Z7026 u64 64) u116 116)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1763,Z2997,Z5262⟩,⟨Z558,Z1996,Z3427,(R Z6004 u108 108)⟩,⟨(R u24 Z1096 24),(R u109 Z2363 109),Z3850,(R (R Z6630 u108 108) u116 116)⟩,⟨(R Z1408 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4803 u8 8),Z7522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7735 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1502 29),Z2777,(R (R Z4851 u8 8) u103 103)⟩,⟨Z296,Z1828,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),Z5522⟩,⟨(R u80 (R u76 Z810 76) 80),Z2156,Z3564,Z6264⟩,⟨Z1187,(R u49 Z2505 49),Z4164,(R Z6850 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7775 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1557 29),(R u120 Z2874 120),(R (R Z4882 u8 8) u103 103)⟩,⟨Z386,(R Z1866 u108 108),(R Z3258 u111 111),(R Z5682 u103 103)⟩,⟨(R Z907 u20 20),Z2199,Z3642,(R (R Z6512 u92 92) u116 116)⟩,⟨Z1304,(R u49 Z2530 49),Z4604,(R Z6970 u64 64)⟩⟩,⟨⟨(R u65 Z125 65),(R u113 (R u65 Z1705 65) 113),(R u124 Z2975 124),Z5222⟩,⟨Z504,Z1957,(R u124 (R u120 Z3307 120) 124),Z5846⟩,⟨(R u84 Z971 84),(R u109 Z2316 109),Z3795,(R Z6576 u108 108)⟩,⟨(R Z1357 u92 92),(R u49 Z2590 49),(R Z4763 u8 8),Z7248⟩⟩,⟨⟨(R u65 Z221 65),Z1789,(R u124 Z3028 124),Z5280⟩,⟨(R u80 (R u76 Z596 76) 80),(R u120 Z2068 120),Z3455,Z6016⟩,⟨(R u24 Z1108 24),(R u47 (R u45 Z2385 45) 47),Z3866,(R (R Z6650 u64 64) u108 108)⟩,⟨Z1414,(R u113 Z2719 113),(R Z4813 u8 8),(R Z7533 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7741 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1507 29),Z2785,(R Z4859 u8 8)⟩,⟨Z329,Z1832,(R u109 (R u93 Z3147 93) 109),Z5544⟩,⟨(R u80 (R u76 Z821 76) 80),Z2179,Z3574,Z6280⟩,⟨(R Z1195 u88 88),(R u113 Z2513 113),(R Z4224 u103 103),(R (R Z6863 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7781 u64 64) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1592 93),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z4889 u8 8)⟩,⟨(R u1 Z408 1),(R u109 Z1905 109),(R Z3263 u111 111),Z5738⟩,⟨(R u84 Z924 84),Z2235,Z3677,Z6536⟩,⟨Z1327,(R u113 Z2555 113),(R Z4647 u103 103),Z6996⟩⟩,⟨⟨(R u65 Z129 65),Z1733,(R u124 Z2983 124),Z5230⟩,⟨(R u76 Z541 76),Z1967,Z3337,Z5964⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R u109 Z2325 109),Z3811,Z6588⟩,⟨Z1369,(R u113 Z2614 113),(R Z4773 u8 8),(R Z7259 u116 116)⟩⟩,⟨⟨Z244,Z1815,(R u124 Z3032 124),(R Z5291 u103 103)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u120 Z2075 120),Z3489,(R Z6074 u108 108)⟩,⟨Z1140,(R u47 (R u45 Z2395 45) 47),Z3875,(R Z6664 u116 116)⟩,⟨(R u93 Z1485 93),(R Z2757 u56 56),(R Z4825 u8 8),(R Z7591 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7749 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1531 93),(R u120 Z2817 120),(R Z4866 u8 8)⟩,⟨(R Z348 u103 103),Z1836,(R (R (R Z3181 u46 46) u61 61) u64 64),Z5567⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2184 u108 108),Z3614,Z6412⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z2522,Z4350,Z6892⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7786 u64 64) u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1606,(R u113 Z2927 113),Z5092⟩,⟨Z459,Z1924,(R u124 Z3296 124),Z5781⟩,⟨Z936,(R (R Z2240 u108 108) u111 111),Z3729,(R Z6544 u108 108)⟩,⟨Z1341,Z2575,Z4672,Z7004⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z1759,(R u124 Z2987 124),Z5245⟩,⟨(R u76 Z547 76),Z1975,Z3357,Z5992⟩,⟨(R u93 Z1076 93),(R u109 Z2358 109),Z3821,(R Z6600 u64 64)⟩,⟨Z1400,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4778 u8 8),(R Z7356 u116 116)⟩⟩,⟨⟨Z276,Z1820,Z3037,Z5426⟩,⟨(R (R Z696 u13 13) u46 46),(R u109 Z2115 109),Z3498,Z6108⟩,⟨(R Z1145 u88 88),Z2435,(R Z3983 u8 8),(R Z6730 u64 64)⟩,⟨(R u93 Z1490 93),Z2769,(R Z4831 u8 8),(R Z7688 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7712 u92 92) u108 108) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1498 93),(R u120 Z2774 120),(R Z4844 u8 8)⟩,⟨Z286,Z1825,(R u124 (R (R Z3099 u108 108) u116 116) 124),Z5501⟩,⟨(R u80 (R u76 Z804 76) 80),Z2150,Z3506,(R Z6252 u92 92)⟩,⟨(R u24 Z1158 24),(R u80 Z2481 80),(R Z4024 u8 8),(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7758 u64 64) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1554 29),(R Z2839 u103 103),(R (R Z4877 u8 8) u103 103)⟩,⟨Z380,Z1851,Z3207,Z5645⟩,⟨Z883,Z2189,Z3633,Z6444⟩,⟨(R u93 Z1292 93),(R u49 Z2527 49),Z4588,(R Z6958 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7822 u64 64) u108 108) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2946,(R Z5214 u103 103)⟩,⟨Z491,(R (R Z1946 u37 37) u46 46),(R u120 Z3304 120),(R Z5823 u103 103)⟩,⟨(R u84 Z967 84),(R (R Z2268 u12 12) u60 60),Z3774,Z6570⟩,⟨(R Z1354 u92 92),(R u49 Z2587 49),(R Z4758 u8 8),(R Z7030 u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z1765,Z2999,Z5263⟩,⟨Z564,Z2030,Z3451,(R Z6006 u116 116)⟩,⟨Z1101,(R u109 Z2365 109),Z3854,(R (R Z6632 u108 108) u116 116)⟩,⟨(R Z1409 u92 92),(R u49 Z2682 49),(R Z4806 u8 8),(R Z7524 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7736,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1503 29),Z2778,(R Z4852 u8 8)⟩,⟨Z297,Z1829,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R Z5524 u103 103)⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R Z2161 u41 41) u46 46),Z3566,(R Z6268 u108 108)⟩,⟨Z1191,(R u113 Z2506 113),Z4172,(R Z6855 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7776 u108 108) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1580 93),(R u120 Z2880 120),(R Z4884 u8 8)⟩,⟨(R u80 Z394 80),(R (R Z1868 u108 108) u116 116),Z3259,Z5700⟩,⟨(R u84 Z920 84),Z2209,Z3649,(R Z6520 u92 92)⟩,⟨Z1307,(R u49 Z2532 49),(R Z4627 u103 103),Z6992⟩⟩,⟨⟨(R u65 Z126 65),Z1712,(R u124 Z2976 124),Z5223⟩,⟨Z510,Z1960,Z3317,Z5868⟩,⟨Z988,(R u109 Z2317 109),Z3797,(R Z6578 u116 116)⟩,⟨(R Z1359 u92 92),(R u49 Z2591 49),(R Z4767 u8 8),(R Z7250 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1812 u103 103),(R u124 Z3029 124),(R Z5285 u103 103)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u120 Z2070 120),Z3456,Z6020⟩,⟨(R u24 Z1111 24),(R u47 (R u45 Z2386 45) 47),Z3868,(R (R Z6652 u64 64) u108 108)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z2731,(R Z4816 u8 8),(R (R Z7546 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7742 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1508 29),Z2787,(R (R Z4860 u8 8) u103 103)⟩,⟨Z332,Z1833,(R u109 (R u93 Z3150 93) 109),Z5546⟩,⟨(R u80 (R u76 Z822 76) 80),Z2180,Z3585,Z6284⟩,⟨(R Z1196 u88 88),(R u113 Z2516 113),Z4235,(R (R Z6868 u64 64) u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7782 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1593 93),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z4896 u8 8)⟩,⟨(R u65 Z434 65),(R u109 Z1906 109),(R u124 Z3291 124),Z5745⟩,⟨(R u84 Z925 84),(R (R Z2236 u108 108) u111 111),Z3679,Z6538⟩,⟨Z1328,(R u113 Z2556 113),(R Z4648 u103 103),(R Z7000 u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z1735,(R u124 Z2984 124),Z5234⟩,⟨(R u76 Z542 76),Z1968,Z3339,Z5968⟩,⟨(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),(R (R u109 Z2328 109) u111 111),Z3813,Z6592⟩,⟨Z1370,(R u113 Z2615 113),(R Z4774 u8 8),(R Z7264 u64 64)⟩⟩,⟨⟨Z247,(R Z1817 u103 103),(R u124 Z3033 124),Z5298⟩,⟨(R u109 (R u93 Z664 93) 109),(R u120 Z2076 120),Z3491,(R Z6076 u108 108)⟩,⟨(R Z1142 u88 88),(R u47 (R u45 Z2396 45) 47),Z3878,(R Z6668 u116 116)⟩,⟨(R u93 Z1486 93),(R u120 Z2762 120),(R Z4827 u8 8),(R Z7598 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7750 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1533 93),(R u120 Z2818 120),(R (R Z4868 u8 8) u103 103)⟩,⟨(R Z349 u103 103),Z1837,(R (R (R Z3182 u46 46) u61 61) u64 64),Z5572⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2185 u108 108),Z3615,Z6416⟩,⟨(R u29 Z1255 29),(R u49 Z2523 49),Z4352,(R Z6894 u108 108)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7797 u108 108) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2928 113),Z5110⟩,⟨Z478,Z1936,(R u124 Z3297 124),Z5782⟩,⟨(R Z957 u20 20),Z2244,Z3756,(R Z6546 u116 116)⟩,⟨Z1342,(R u49 Z2576 49),Z4676,(R Z7008 u64 64)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z1760,(R u124 Z2988 124),Z5256⟩,⟨(R u76 Z548 76),Z1983,Z3359,Z5996⟩,⟨(R u93 Z1082 93),(R u109 Z2360 109),Z3823,(R Z6602 u108 108)⟩,⟨Z1403,(R (R Z2651 u20 20) u56 56),(R Z4779 u8 8),(R Z7363 u108 108)⟩⟩,⟨⟨Z277,Z1821,Z3041,Z5459⟩,⟨(R u80 Z712 80),(R u109 Z2116 109),Z3500,(R Z6148 u116 116)⟩,⟨(R Z1147 u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z4010 u8 8),Z6839⟩,⟨(R u93 Z1492 93),Z2770,(R Z4833 u8 8),(R (R Z7690 u92 92) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7733,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1499 93),(R u120 Z2775 120),(R Z4848 u8 8)⟩,⟨Z294,Z1826,(R u124 (R (R Z3100 u92 92) u116 116) 124),Z5502⟩,⟨(R u80 (R u76 Z808 76) 80),Z2151,Z3546,Z6256⟩,⟨Z1167,(R (R Z2482 u108 108) u111 111),(R Z4031 u8 8),Z6848⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7769 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1555 29),(R u120 Z2868 120),(R (R Z4878 u8 8) u103 103)⟩,⟨(R u80 Z381 80),Z1857,Z3208,Z5646⟩,⟨(R Z905 u20 20),Z2197,Z3639,(R Z6500 u92 92)⟩,⟨(R u93 Z1293 93),(R u49 Z2528 49),(R Z4592 u103 103),Z6962⟩⟩,⟨⟨(R u65 Z117 65),(R u113 (R u65 Z1701 65) 113),Z2965,Z5216⟩,⟨(R u76 Z499 76),(R (R Z1948 u37 37) u46 46),(R u120 Z3305 120),(R Z5827 u103 103)⟩,⟨(R u84 Z968 84),(R u109 Z2314 109),Z3793,Z6572⟩,⟨(R Z1355 u92 92),(R u49 Z2588 49),(R (R Z4760 u8 8) u103 103),(R Z7130 u108 108)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z1772,(R Z3023 u60 60),(R Z5269 u103 103)⟩,⟨(R u80 (R u76 Z592 76) 80),Z2031,Z3452,(R Z6008 u116 116)⟩,⟨Z1105,(R u47 (R u45 Z2383 45) 47),Z3855,(R Z6636 u108 108)⟩,⟨(R Z1410 u92 92),(R u113 Z2708 113),(R Z4808 u8 8),(R Z7525 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7737,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1505 29),Z2779,(R Z4854 u8 8)⟩,⟨Z298,Z1830,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),Z5526⟩,⟨(R u80 (R u76 Z816 76) 80),Z2170,Z3569,(R Z6272 u116 116)⟩,⟨Z1192,(R u113 Z2507 113),Z4216,(R Z6856 u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7777 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1583 93),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z4887 u8 8)⟩,⟨(R u80 Z397 80),(R (R Z1869 u108 108) u116 116),(R Z3260 u111 111),Z5701⟩,⟨(R u84 Z922 84),Z2229,Z3651,(R Z6528 u92 92)⟩,⟨Z1321,(R u113 Z2553 113),(R Z4628 u103 103),(R Z6994 u108 108)⟩⟩,⟨⟨(R u65 Z127 65),Z1723,Z2978,(R Z5227 u103 103)⟩,⟨(R Z536 u12 12),Z1962,Z3324,Z5956⟩,⟨(R u84 Z1018 84),(R u109 Z2322 109),Z3799,(R Z6580 u116 116)⟩,⟨Z1360,(R u113 Z2612 113),(R Z4769 u8 8),(R Z7251 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1813 u103 103),(R u124 Z3030 124),(R Z5286 u103 103)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u120 Z2072 120),Z3458,(R Z6028 u64 64)⟩,⟨Z1138,(R u47 (R u45 Z2393 45) 47),Z3873,(R Z6656 u116 116)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2734,(R Z4819 u8 8),Z7588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7747 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1510 29),(R Z2810 u56 56),(R Z4861 u8 8)⟩,⟨Z340,Z1834,(R u109 (R u93 Z3151 93) 109),Z5554⟩,⟨(R u80 Z827 80),Z2182,Z3589,Z6288⟩,⟨(R Z1198 u88 88),(R u113 Z2518 113),Z4236,(R (R Z6873 u64 64) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7783 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1594 93),(R u49 Z2895 49),(R Z4897 u8 8)⟩,⟨(R u65 Z452 65),(R u109 Z1917 109),(R u120 Z3292 120),Z5746⟩,⟨Z926,(R (R Z2237 u108 108) u111 111),Z3713,Z6540⟩,⟨Z1329,(R u113 Z2557 113),Z4652,(R Z7002 u108 108)⟩⟩,⟨⟨Z141,Z1736,(R u124 Z2985 124),Z5237⟩,⟨(R u76 Z543 76),Z1969,Z3351,(R Z5988 u92 92)⟩,⟨(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),(R u109 Z2356 109),Z3816,Z6596⟩,⟨Z1380,(R u113 Z2616 113),(R Z4775 u8 8),(R (R Z7272 u108 108) u116 116)⟩⟩,⟨⟨Z267,Z1818,(R u124 Z3034 124),Z5305⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z2078 u103 103),Z3493,(R Z6078 u116 116)⟩,⟨(R Z1143 u88 88),(R u47 (R u45 Z2397 45) 47),Z3879,(R (R Z6672 u64 64) u116 116)⟩,⟨(R u93 Z1487 93),(R u120 Z2763 120),(R Z4828 u8 8),(R Z7599 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7753 u64 64) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1535 93),(R u120 Z2820 120),(R Z4869 u8 8)⟩,⟨(R Z350 u103 103),Z1838,Z3202,Z5579⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2186 u108 108),Z3619,(R Z6424 u108 108)⟩,⟨(R u93 Z1281 93),(R u49 Z2524 49),(R Z4440 u103 103),Z6896⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7802 u64 64) u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1654 u88 88) u92 92),(R u113 Z2933 113),(R Z5167 u103 103)⟩,⟨(R Z483 u12 12),Z1937,(R u120 Z3298 120),(R Z5791 u103 103)⟩,⟨(R Z958 u20 20),Z2247,Z3759,(R Z6548 u116 116)⟩,⟨Z1350,(R u49 Z2577 49),Z4704,(R (R Z7016 u108 108) u116 116)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z1761,Z2989,Z5257⟩,⟨Z554,Z1984,Z3417,Z6000⟩,⟨(R u93 Z1088 93),(R u109 Z2361 109),Z3825,(R Z6604 u108 108)⟩,⟨Z1406,(R (R Z2652 u20 20) u60 60),(R Z4783 u8 8),(R Z7364 u116 116)⟩⟩,⟨⟨Z282,Z1822,Z3042,Z5464⟩,⟨Z724,(R u109 Z2121 109),Z3501,Z6200⟩,⟨Z1148,Z2475,(R Z4012 u8 8),Z6840⟩,⟨(R u93 Z1493 93),(R u120 Z2771 120),(R Z4837 u8 8),(R (R Z7691 u92 92) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12568 ok12568)
