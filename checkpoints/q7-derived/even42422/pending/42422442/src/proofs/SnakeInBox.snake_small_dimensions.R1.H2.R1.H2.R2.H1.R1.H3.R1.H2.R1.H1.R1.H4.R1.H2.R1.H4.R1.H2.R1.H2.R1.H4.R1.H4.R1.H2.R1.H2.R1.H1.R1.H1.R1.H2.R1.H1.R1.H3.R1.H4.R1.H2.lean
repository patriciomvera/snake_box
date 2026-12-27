import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s10493 : Store4 := (node (node (node (node (node (lf 90119) (lf 103367511432038939215151126) (lf 864785690750451728) (lf 1153051255569743880)) (node (lf 85837127663780156267462668) (lf 16443613413) (lf 7084333445201925619756) (lf 85837127663780156267462668)) (node (lf 26941189365801) (lf 7584210993) (lf 130852286480396) (lf 26941189365801)) (node (lf 12685058205) (lf 141304224555201) (lf 130852286480432) (lf 12685058205))) (node (node (lf 9887797121271134814221) (lf 1827027) (lf 15033171984) (lf 101158828245028)) (node (lf 794689) (lf 16040911047) (lf 138551351017536) (lf 794689)) (node (lf 1482805) (lf 1135041812513980628) (lf 127553751547924) (lf 1482805)) (node (lf 125358554317000) (lf 3309861) (lf 1071975468972752984) (lf 125358554317000))) (node (node (lf 3288473609) (lf 16980353237) (lf 10469621788) (lf 3288473609)) (node (lf 31339370061863) (lf 131957033566408) (lf 85222217662472) (lf 31339370061863)) (node (lf 828762948696850582) (lf 2072827) (lf 108862053597220) (lf 828762948696850582)) (node (lf 7047028745) (lf 3490135) (lf 118753161543688) (lf 7047028745))) (node (node (lf 466967) (lf 123709958095064) (lf 783720896249823272) (lf 466967)) (node (lf 128654538801323) (lf 9298240007368016167116) (lf 130852286480392) (lf 128654538801323)) (node (lf 1466539) (lf 141304358953199) (lf 891803996086911014) (lf 1466539)) (node (lf 6510207053) (lf 3383707) (lf 891813885987192840) (lf 6510207053)))) (node (node (node (lf 4764803079) (lf 135804116066455) (lf 11543085072) (lf 828740400520232974)) (node (lf 120958896808090) (lf 7449944167) (lf 1080958476085739564) (lf 120958896808090)) (node (lf 26941189333009) (lf 141303419363565) (lf 85221681004558) (lf 26941189333009)) (node (lf 16980091037) (lf 3211529) (lf 140754333728816) (lf 16980091037))) (node (node (lf 43433863667727) (lf 1728667) (lf 7084261378811794538524) (lf 828753594659766310)) (node (lf 10773348923201055662114) (lf 15503777959) (lf 131955086458956) (lf 10773348923201055662114)) (node (lf 64324987297813) (lf 1135041811574325428) (lf 85222217777174) (lf 64324987297813)) (node (lf 126458200129735) (lf 3178801) (lf 1153059508886437992) (lf 126458200129735))) (node (node (lf 3557007381) (lf 16980353181) (lf 123155772080156) (lf 3557007381)) (node (lf 57727112241161) (lf 16040943819) (lf 137999849668616) (lf 57727112241161)) (node (lf 3825655861) (lf 114852675792889672658288700) (lf 138004279394340) (lf 3825655861)) (node (lf 15638143177) (lf 3211625) (lf 1062931982679457800) (lf 15638143177))) (node (node (lf 729109) (lf 140752589652184) (lf 94563234840616) (lf 729109)) (node (lf 59926672416781) (lf 9298226494919463764140) (lf 85222217662476) (lf 59926672416781)) (node (lf 2056363) (lf 1153061709118554334) (lf 1130531060959739942) (lf 2056363)) (node (lf 7583948817) (lf 810733698323546128) (lf 1107986671322202120) (lf 7583948817)))) (node (node (node (lf 9740205152083120300038) (lf 123709622509781) (lf 12080021520) (lf 3221520404)) (node (lf 253981) (lf 7449927751) (lf 109963242962996) (lf 253981)) (node (lf 62125695672361) (lf 140753663525096) (lf 1071941932995690510) (lf 62125695672361)) (node (lf 12953551032) (lf 3195149) (lf 1130522267014070342) (lf 12953551032))) (node (node (lf 11678236815) (lf 6241820749) (lf 94568469331996) (lf 9445624779629170049080)) (node (lf 126456052433063) (lf 13282128667113555558440) (lf 17046683726) (lf 126456052433063)) (node (lf 134153036538034) (lf 140204310323415) (lf 1130538756467507222) (lf 134153036538034)) (node (lf 15436792007) (lf 3359031) (lf 1153059509825962102) (lf 15436792007))) (node (node (lf 5838921751) (lf 17114603743) (lf 86866653413406) (lf 5838921751)) (node (lf 31338833158153) (lf 139104396091627) (lf 138001057775624) (lf 31338833158153)) (node (lf 106115288719541) (lf 9445872513900345131228) (lf 138004682096676) (lf 106115288719541)) (node (lf 7315496973) (lf 3252619) (lf 101158828146696) (lf 7315496973))) (node (node (lf 729097) (lf 1990885) (lf 12080021544) (lf 729097)) (node (lf 15839109290) (lf 110620845065368920025317422) (lf 10402267148) (lf 15839109290)) (node (lf 4094009373) (lf 70927023743041) (lf 101165472088112) (lf 4094009373)) (node (lf 12396716463577138528272) (lf 10603446288) (lf 1062958370958917640) (lf 12396716463577138528272)))) (node (node (node (lf 42334217707533) (lf 1827037) (lf 13690830864) (lf 8707908120375079010326)) (node (lf 532509) (lf 16040927463) (lf 116561118134336) (lf 532509)) (node (lf 91882494649641645356941328) (lf 68727329169461) (lf 16844619796) (lf 91882494649641645356941328)) (node (lf 581699) (lf 3440925) (lf 1071965573368102982) (lf 581699))) (node (node (lf 1140957193) (lf 15101305045) (lf 105563585773596) (lf 8707908146763358076998)) (node (lf 26940786663461) (lf 1080992019110461640) (lf 139654889193596) (lf 26940786663461)) (node (lf 65424633159703) (lf 1112522164304265398) (lf 10402267172) (lf 65424633159703)) (node (lf 4899528713) (lf 3293511) (lf 129749619933192) (lf 4899528713))) (node (node (lf 188437) (lf 17114587295) (lf 109961766567966) (lf 188437)) (node (lf 57728186064937) (lf 132507057823949) (lf 127553751547912) (lf 57728186064937)) (node (lf 1548467) (lf 2089087) (lf 140754333728804) (lf 1548467)) (node (lf 7449731143) (lf 3375485) (lf 1044926379994693640) (lf 7449731143))) (node (node (lf 1286299) (lf 7315693605) (lf 13422362664) (lf 1286299)) (node (lf 61026184060967) (lf 1144046262788374758) (lf 127553751547916) (lf 61026184060967)) (node (lf 12953559213) (lf 141304359002305) (lf 118757658394672) (lf 12953559213)) (node (lf 16443449557) (lf 105557411561488) (lf 1153040260453302280) (lf 16443449557))))) (node (node (node (node (lf 1006706695) (lf 135804250415303) (lf 900814488306286608) (lf 101158828015628)) (node (lf 12617752730) (lf 1941733) (lf 7527082324569524437036) (lf 12617752730)) (node (lf 35737416622125) (lf 7584194609) (lf 135250333057036) (lf 35737416622125)) (node (lf 16980091061) (lf 141303419248833) (lf 138004682096688) (lf 16980091061))) (node (node (lf 25840603766799) (lf 1827019) (lf 16107044880) (lf 127550328537124)) (node (lf 303139) (lf 16040911015) (lf 139650862661696) (lf 303139)) (node (lf 31339638464533) (lf 1135041812513980596) (lf 129752774836244) (lf 31339638464533)) (node (lf 98531217785703672605851654) (lf 3162407) (lf 1153059507812696152) (lf 98531217785703672605851654))) (node (node (lf 139273) (lf 14832803997) (lf 1144000075715428380) (lf 139273)) (node (lf 26940786663433) (lf 7449976939) (lf 10402168840) (lf 26940786663433)) (node (lf 1107986675685277862) (lf 2089211) (lf 138001997414436) (lf 1107986675685277862)) (node (lf 57730333745161) (lf 3318163) (lf 127550328307720) (lf 57730333745161))) (node (node (lf 5972877321) (lf 1153045214564942040) (lf 864785690750451752) (lf 5972877321)) (node (lf 1417261) (lf 9298240007368016167084) (lf 138004682096648) (lf 1417261)) (node (lf 1466523) (lf 9445881521099734106334) (lf 1130512369261789222) (lf 1466523)) (node (lf 7583948877) (lf 3506559) (lf 972878680487821320) (lf 7583948877)))) (node (node (node (lf 4765048839) (lf 9076798001593970114710) (lf 864786790262095888) (lf 9002839848374808018958)) (node (lf 1302559) (lf 7986815079) (lf 11543363628) (lf 1302559)) (node (lf 35737416622097) (lf 141303419363561) (lf 891797947900542990) (lf 35737416622097)) (node (lf 8523341879) (lf 3227913) (lf 1130531062167699512) (lf 8523341879))) (node (node (lf 1294479) (lf 2056395) (lf 86871887822876) (lf 8560118003799113007142)) (node (lf 10773348927599102173218) (lf 1908841) (lf 138552156323916) (lf 10773348927599102173218)) (node (lf 103366442524850) (lf 69826975031351) (lf 85222217875478) (lf 103366442524850)) (node (lf 14362935495) (lf 3211569) (lf 1130534364192292972) (lf 14362935495))) (node (node (lf 5704687637) (lf 8523604055) (lf 131951865233436) (lf 5704687637)) (node (lf 31339370061861) (lf 9224444023324234301610) (lf 10402267144) (lf 31339370061861)) (node (lf 4362543157) (lf 114852675792889672121417788) (lf 129752774836260) (lf 4362543157)) (node (lf 127557845983430) (lf 3309929) (lf 1153003976569045000) (lf 127557845983430))) (node (node (lf 3825377289) (lf 843877) (lf 864786790262095912) (lf 3825377289)) (node (lf 59926403915789) (lf 9298240007367613317292) (lf 10402168844) (lf 59926403915789)) (node (lf 1126003272882405530) (lf 2105473) (lf 1130534359494672422) (lf 1126003272882405530)) (node (lf 7583932489) (lf 85767141687312) (lf 1153022668266995720) (lf 7583932489)))) (node (node (node (lf 1006739467) (lf 123709622509769) (lf 12214255632) (lf 972878680487821332)) (node (lf 253969) (lf 7449927719) (lf 109964048269376) (lf 253969)) (node (lf 35737416605713) (lf 16577896691) (lf 1130534357884059662) (lf 35737416605713)) (node (lf 140750441906360) (lf 3244301) (lf 1044943975603830854) (lf 140750441906360))) (node (node (lf 26939175854093) (lf 8389369941) (lf 7527082315773431414812) (lf 9445777902016500924472)) (node (lf 15436464295) (lf 13282160193960348811304) (lf 123159664394326) (lf 15436464295)) (node (lf 134153036562613) (lf 140204310323383) (lf 1153059503383511062) (lf 134153036562613)) (node (lf 1646665) (lf 3350935) (lf 101158827950088) (lf 1646665))) (node (node (lf 118209782210711) (lf 15101321375) (lf 95668115193886) (lf 118209782210711)) (node (lf 57728185999397) (lf 132507057873101) (lf 108862053597192) (lf 57728185999397)) (node (lf 12416630964) (lf 9445872513900345131196) (lf 138005084799012) (lf 12416630964)) (node (lf 15906480331) (lf 3449251) (lf 140746078584840) (lf 15906480331))) (node (node (lf 729145) (lf 1925351) (lf 12214255656) (lf 729145)) (node (lf 129754989961386) (lf 140203907735787) (lf 108862053597196) (lf 129754989961386)) (node (lf 8389107757) (lf 70926889525313) (lf 138001057775664) (lf 8389107757)) (node (lf 5839167571) (lf 94560953106448) (lf 1153030364848504840) (lf 5839167571)))) (node (node (node (lf 42334217805837) (lf 1810643) (lf 638992) (lf 828753594659684388)) (node (lf 794653) (lf 16577798375) (lf 117660629778496) (lf 794653)) (node (lf 3691421747) (lf 139104664576181) (lf 10402267156) (lf 3691421747)) (node (lf 1679561) (lf 3522845) (lf 1130534361642156102) (lf 1679561))) (node (node (lf 3288473613) (lf 15101305037) (lf 109961632350236) (lf 9445777909713082318918)) (node (lf 31338833174565) (lf 131957033582820) (lf 10401972232) (lf 31338833174565)) (node (lf 93696104730989123407855638) (lf 9372058511608756486326) (lf 16844718116) (lf 93696104730989123407855638)) (node (lf 57729259986953) (lf 3178833) (lf 140746078388232) (lf 57729259986953))) (node (node (lf 1543675913) (lf 141302345490649) (lf 10603839518) (lf 1543675913)) (node (lf 57727649128457) (lf 132507057823917) (lf 138004279394312) (lf 57727649128457)) (node (lf 1548459) (lf 70927023792239) (lf 91269867372582) (lf 1548459)) (node (lf 5302181903) (lf 3441021) (lf 1153012772662198280) (lf 5302181903))) (node (node (lf 1302683) (lf 7852564517) (lf 1144024264971190312) (lf 1302683)) (node (lf 61026184060943) (lf 1974385) (lf 138004279394316) (lf 61026184060943)) (node (lf 12953559197) (lf 141304358904033) (lf 127553751547952) (lf 12953559197)) (node (lf 1098999269854716114) (lf 327696) (lf 1062977062656868360) (lf 1098999269854716114))))) (node (node (node (node (lf 1543577607) (lf 119311441649815) (lf 918828887084204048) (lf 134148203610124)) (node (lf 14765236378) (lf 2007269) (lf 112161729380396) (lf 14765236378)) (node (lf 26941189365777) (lf 7584161841) (lf 698140415144149006) (lf 26941189365777)) (node (lf 12684992669) (lf 1157564759124345024) (lf 134150821412912) (lf 12684992669))) (node (node (lf 43432789811215) (lf 2056415) (lf 16912449552) (lf 1044936275599491108)) (node (lf 319523) (lf 16577781959) (lf 13422411848) (lf 319523)) (node (lf 64325255864357) (lf 1135041812513849524) (lf 138005084798996) (lf 64325255864357)) (node (lf 98531217821732469624815622) (lf 3309863) (lf 1130533264412213352) (lf 98531217821732469624815622))) (node (node (lf 3288473609) (lf 16980353229) (lf 116558702215196) (lf 3288473609)) (node (lf 57727649128487) (lf 16040960235) (lf 16844619784) (lf 57727649128487)) (node (lf 1107986125593821334) (lf 2056435) (lf 118757658394660) (lf 1107986125593821334)) (node (lf 14564270279) (lf 3514795) (lf 129749619998728) (lf 14564270279))) (node (node (lf 172041) (lf 140752589668572) (lf 900814488306286632) (lf 172041)) (node (lf 26941055082509) (lf 8855504637150434525356) (lf 135250333057032) (lf 26941055082509)) (node (lf 2056371) (lf 1153061709118619886) (lf 972868789379727398) (lf 2056371)) (node (lf 7583948873) (lf 85764591550480) (lf 1044936275599491080) (lf 7583948873)))) (node (node (node (lf 4899086345) (lf 5973401685) (lf 11677319184) (lf 1062931982679457812)) (node (lf 122056462254230) (lf 7047274567) (lf 11677581358) (lf 122056462254230)) (node (lf 35737416605737) (lf 141303419347177) (lf 972862741193359374) (lf 35737416605737)) (node (lf 8523341855) (lf 3293449) (lf 1130537659237564472) (lf 8523341855))) (node (node (lf 1425551) (lf 1663131) (lf 774704900767809564) (lf 9445777892120896274470)) (node (lf 88859811084653856798556166) (lf 13282160193960349040680) (lf 139651667968076) (lf 88859811084653856798556166)) (node (lf 1098981675520925874) (lf 140204310421719) (lf 1130504671606538262) (lf 1098981675520925874)) (node (lf 15436677319) (lf 3244337) (lf 1108016360619688046) (lf 15436677319))) (node (node (lf 46732801187861) (lf 8523603999) (lf 138548935098396) (lf 46732801187861)) (node (lf 26940786647049) (lf 68727060930605) (lf 16844718088) (lf 26940786647049)) (node (lf 3825639465) (lf 114852565098911132447113276) (lf 138004547862564) (lf 3825639465)) (node (lf 15705145547) (lf 3342697) (lf 91262015537160) (lf 15705145547))) (node (node (lf 5972860937) (lf 1892581) (lf 900815587817930792) (lf 5972860937)) (node (lf 12617883818) (lf 69826572574799) (lf 16844619788) (lf 12617883818)) (node (lf 4094074925) (lf 70927023841393) (lf 1107976778201088038) (lf 4094074925)) (node (lf 5167980561) (lf 10469212176) (lf 972886377069330440) (lf 5167980561)))) (node (node (node (lf 24740957921293) (lf 123709622493385) (lf 12885426192) (lf 1062958370958917652)) (node (lf 532511) (lf 7986798663) (lf 112163071557696) (lf 532511)) (node (lf 35737416572945) (lf 16577880243) (lf 1107970730014720014) (lf 35737416572945)) (node (lf 17181450428) (lf 3424537) (lf 1130531063107223622) (lf 17181450428))) (node (node (lf 1140957193) (lf 8389369933) (lf 98966515908636) (lf 8560262136579375169606)) (node (lf 15436529831) (lf 13282160193960214593576) (lf 138554572243056) (lf 15436529831)) (node (lf 1499191) (lf 140204310192311) (lf 91269867290660) (lf 1499191)) (node (lf 5973286983) (lf 3547567) (lf 108856348868616) (lf 5973286983))) (node (node (lf 12215107735) (lf 17114587351) (lf 98966650126366) (lf 12215107735)) (node (lf 57727112224777) (lf 132507057873069) (lf 138001997414408) (lf 57727112224777)) (node (lf 12886417590) (lf 9445872513900345000124) (lf 135250333057060) (lf 12886417590)) (node (lf 15906611405) (lf 3187075) (lf 91262686642184) (lf 15906611405))) (node (node (lf 10330573028832359645192) (lf 133056612319460) (lf 12885426216) (lf 10330573028832359645192)) (node (lf 15839232173) (lf 140203907735783) (lf 138001997414412) (lf 15839232173)) (node (lf 8389107741) (lf 141304359002353) (lf 108862053597232) (lf 8389107741)) (node (lf 102762974726248130400632852) (lf 95660598951952) (lf 1044953867785797640) (lf 102762974726248130400632852)))) (node (node (node (lf 9887652997286160605194) (lf 2056413) (lf 14227767312) (lf 1044926379994693668)) (node (lf 532497) (lf 15638257863) (lf 123158187999296) (lf 532497)) (node (lf 12282405043) (lf 139104664461493) (lf 138001057775636) (lf 12282405043)) (node (lf 15369674957) (lf 3195173) (lf 1153059506604736582) (lf 15369674957))) (node (node (lf 139277) (lf 16980386013) (lf 112160655638556) (lf 8707908156658962727000)) (node (lf 22542605918217) (lf 128108541542600) (lf 16844423176) (lf 22542605918217)) (node (lf 101717107859607) (lf 1024123) (lf 101165472088100) (lf 101717107859607)) (node (lf 7047159881) (lf 3244369) (lf 101158828015624) (lf 7047159881))) (node (node (lf 5972877333) (lf 141302345474265) (lf 116558836432926) (lf 5972877333)) (node (lf 57728185999369) (lf 139104396091597) (lf 129752774836232) (lf 57728185999369)) (node (lf 1548443) (lf 115457138711704186634616894) (lf 137999849750566) (lf 1548443)) (node (lf 61028197523471) (lf 3539325) (lf 101158828245000) (lf 61028197523471))) (node (node (lf 1286173) (lf 15906709733) (lf 16912449576) (lf 1286173)) (node (lf 131403384938639) (lf 7584211049) (lf 129752774836236) (lf 131403384938639)) (node (lf 16980123837) (lf 141304358772929) (lf 138004279394352) (lf 16980123837)) (node (lf 1761367) (lf 783720896249823248) (lf 1153049056546455560) (lf 1761367))))) (node (node (node (node (lf 2617319431) (lf 135804250415255) (lf 94563234840592) (lf 140746078683148)) (node (lf 120958896808090) (lf 1892455) (lf 963864884029276204) (lf 120958896808090)) (node (lf 35737416622121) (lf 132507192107241) (lf 85221680906254) (lf 35737416622121)) (node (lf 16980091053) (lf 3178761) (lf 135250333057072) (lf 16980091053))) (node (node (lf 43433863553039) (lf 1826971) (lf 17046683664) (lf 1153049056546455588)) (node (lf 10773132750418941878306) (lf 16577781927) (lf 1080976068271784012) (lf 10773132750418941878306)) (node (lf 64325255864341) (lf 1103514964915290292) (lf 140754333728788) (lf 64325255864341)) (node (lf 98531217821735768159698950) (lf 3326247) (lf 1130534363923857512) (lf 98531217821735768159698950))) (node (node (lf 401425) (lf 14832738461) (lf 117658213859356) (lf 401425)) (node (lf 57728185999399) (lf 15906726091) (lf 91269867290632) (lf 57728185999399)) (node (lf 1515577) (lf 2056427) (lf 127553751547940) (lf 1515577)) (node (lf 15638012103) (lf 3178857) (lf 140746078453768) (lf 15638012103))) (node (node (lf 466965) (lf 140752589668568) (lf 918828887084204072) (lf 466965)) (node (lf 59926672416805) (lf 9298240007368015970476) (lf 140754333728776) (lf 59926672416805)) (node (lf 1400987) (lf 1153061709118619870) (lf 1044926383417786406) (lf 1400987)) (node (lf 5302198289) (lf 774704900767711248) (lf 1098979471933243400) (lf 5302198289)))) (node (node (node (lf 4899282953) (lf 5973401673) (lf 918833285130780688) (lf 1153003976569045012)) (node (lf 122056462254222) (lf 7047274535) (lf 105565196386356) (lf 122056462254222)) (node (lf 26941055115281) (lf 140753663541484) (lf 1044920335231418382) (lf 26941055115281)) (node (lf 141300197728441) (lf 3326217) (lf 1130538758749208632) (lf 141300197728441))) (node (node (lf 11678236815) (lf 9224371956932425629850) (lf 918820090991149084) (lf 9076689898154307928120)) (node (lf 88859811120682653817520134) (lf 108807456308923179341512744) (lf 16912449614) (lf 88859811120682653817520134)) (node (lf 134152768102578) (lf 140204310421687) (lf 1044920335768289302) (lf 134152768102578)) (node (lf 126458200129735) (lf 3309873) (lf 1153059509691744372) (lf 126458200129735))) (node (node (lf 1237015) (lf 15101321431) (lf 783713199668396062) (lf 1237015)) (node (lf 57727649128485) (lf 68726792233005) (lf 101165472088072) (lf 57727649128485)) (node (lf 4362543145) (lf 141304224719085) (lf 130852286480420) (lf 4362543145)) (node (lf 1679437) (lf 3342703) (lf 3221520392) (lf 1679437))) (node (node (lf 466953) (lf 1925349) (lf 95662746484776) (lf 466953)) (node (lf 129754989961386) (lf 69826438094895) (lf 137999849668620) (lf 129754989961386)) (node (lf 8389107765) (lf 70927023841345) (lf 1153059504457252902) (lf 8389107765)) (node (lf 7583899665) (lf 86864103194640) (lf 1044943972181000200) (lf 7583899665)))) (node (node (node (lf 42333143965709) (lf 119311374647496) (lf 13422362640) (lf 1062977062656868372)) (node (lf 237585) (lf 6912794663) (lf 12885540928) (lf 237585)) (node (lf 91882494582086001678942224) (lf 9224480056519836713138) (lf 10402168852) (lf 91882494582086001678942224)) (node (lf 17181450424) (lf 3375389) (lf 1130533262130511942) (lf 17181450424))) (node (node (lf 26939175837705) (lf 6241755165) (lf 7527136358968959959068) (lf 9445705852119044259910)) (node (lf 126456052433063) (lf 132506789388489) (lf 139654083887216) (lf 126456052433063)) (node (lf 65424767508519) (lf 1144050111280365782) (lf 137999849668644) (lf 65424767508519)) (node (lf 7047028807) (lf 3162439) (lf 127550328242184) (lf 7047028807))) (node (node (lf 14362591383) (lf 14967038111) (lf 105563719991326) (lf 14362591383)) (node (lf 31339370061833) (lf 139104396091621) (lf 138003205521416) (lf 31339370061833)) (node (lf 12886417588) (lf 9445872513899808129212) (lf 140747891277860) (lf 12886417588)) (node (lf 129757137707210) (lf 3219847) (lf 828753594659684360) (lf 129757137707210))) (node (node (lf 237595) (lf 7047258149) (lf 109956397858856) (lf 237595)) (node (lf 1433647) (lf 140203907735727) (lf 118757658394636) (lf 1433647)) (node (lf 12953559221) (lf 141304359002337) (lf 138001997414448) (lf 12953559221)) (node (lf 14564368595) (lf 98959536488464) (lf 1062968266563715080) (lf 14564368595)))) (node (node (node (lf 9887797121270329483274) (lf 1810587) (lf 14362001424) (lf 1153012772662198308)) (node (lf 794641) (lf 15638257831) (lf 131954281152576) (lf 794641)) (node (lf 16308936883) (lf 139104664330421) (lf 108862053597204) (lf 16308936883)) (node (lf 1745101) (lf 3227941) (lf 1044953871208480856) (lf 1745101))) (node (node (lf 3288473613) (lf 15101304989) (lf 1080949679992717340) (lf 9445777919608686968920)) (node (lf 57727112241189) (lf 131957033582792) (lf 85221680726024) (lf 57727112241189)) (node (lf 135802102669479) (lf 1040507) (lf 138001057775652) (lf 135802102669479)) (node (lf 5973286921) (lf 3424597) (lf 108856348934152) (lf 5973286921))) (node (node (lf 188425) (lf 1153045214564942040) (lf 138549069316126) (lf 188425)) (node (lf 15772000427) (lf 139104396091565) (lf 138004547862536) (lf 15772000427)) (node (lf 2056381) (lf 115457138711704186097745982) (lf 1130504672680280102) (lf 2056381)) (node (lf 5302231113) (lf 3359103) (lf 129749620228104) (lf 5302231113))) (node (node (lf 1946329101) (lf 1908965) (lf 17046683688) (lf 1946329101)) (node (lf 130853629149350) (lf 62129856913457) (lf 138004547862540) (lf 130853629149350)) (node (lf 12685058221) (lf 141304224686305) (lf 129752774836272) (lf 12685058221)) (node (lf 65426780905495) (lf 810742494416699408) (lf 1071986461069115400) (lf 65426780905495))))))
set_option maxRecDepth 524288 in
private def p10493 : Prog := (q (q (ReplayFast.packedGroup 6 0x704265403980f6081402b4035806615ec075805d0af213c426580a9007200d2075c2770a7100e61c4864901d6161c01c85390a3602040908129064e161201cc6490a7200e404040eb82660f2c14582b08153002400380050aea156c292852a80bb0a0c00f403983f2146c09485848067007c13e85390996146c019811903920af428d84cb02ce01ec1438299053e0a742c0855b01fe15d4003805b0a5600e40fe8055026a0f1c1d283b9034e07741a4403980f6015a019c0d1017a15c42ad8513053e14ac1ea805d0af1007e01985390996046400f80d5017a15ec2ad827f03920f0a00fc0330afe13c408c853901d6132c054839f07420e4c09980f30af6074401c81c1003e000400840f3839213c42bf853901d6146c0ae816701e608b410f816303ae192c0e881f90b0a04c409484828233132c28d806d0af100ce08c84dd00ca148a009c0130066007a08cc15d02ce03cc08c84bb01d208b410f81d703a200fc202411986ee0114181815d02ce03cc03c82d909d609e4066839b073e0eb408c809907cd0e6e16c865309d50dde0e8822d043e075c01b80e902ba059c0798404852701ec07e803080d701ec035805b0a7a14a409e80548167130c19f80db01660a7c2a340fb81f600cc08b40a581f20a4c00381170746029216cc37705b213f21bbc0e501d2152a1afc07b00610d260188508867f0cfc05c80cd098d0cfe29a80c309850b6607384ea848310ac1f8809107d902ae120818301550b4e16982d904e90b261a382c9045d0c6e16b82d104e9095e18d831d04e9014e12b805301190b1e16381cc849b0dec0fac2f706d1063611e825106ee09920bec17d070206520b8c1f507b5029e0c6824d06bd01360b8804d06320e6c1ee80a685b705dc0ca42cf86fa196211ac23b0cb505b611c816c814f0b3c11a80a683eb0efc0fa42d5865e0ccc16d82d504e905be0b783190691092619f845884030924100437f830e0dfa130c23b04c1129e11181d687c70dec133437f847a0dfc1f1417982f2098a244c17903290f8e16f83c0867f024c20b426386fa0652118c32b067d05b61278262809b05b4118801b009a01da131c21104c5092612483e281bf03b406f82e0832305440c84089847e022221fc489094e006c21f43b5876a00dc1ce42b3860a0aca30ec037073a0e3a2c6c25106cd0e3e13b83b486bb0a340dd8277071d0a2613b828905fe0d741da4525840a07140cc4035806a00421c7c38f00210f3614983cc87c30a4401c81d9076d0f5e13f83d583920af21e8c3d501490f0e14f82bc876b0394329435d8c920f24157422184420982151c0fd016f0a8c05b41a581fa069215dc29904fa0c1c15d434d847a0d4214dc29b05790ad630d80c50c410ace15a826b05650cf62a08543045d0c7e18582be810b08fc04241af8c46030430e41a5854602ca0ccc2a9035d02b60cc81a481570d0418f40a7867a0d32051c0a3014d020605180aa80ef01dc04040a5814a02b219fc33f06b90d2619e8348834f06640d3434b867a0d2a1afc33f06bd0e6e1da839a87730f0c1dc43b187c20ec21dec3d107790e461eb8390852f0a5c00581db03450ea603c83a8879f084429243c78016195a054c27901510c5e1a2831686c70d0c1b1436786860d9a1b4c34306d1020e03c8082810b01e404242cb868e0b2a1aac34106a90d4e1a0835286a30d041a84209854a0822150c3430c9d054e03f83ec81eb054c0bb8154815f0a3c05283c7015d03c6078815b01e906b615081ac878f0f1c15842a7854e02c21e6c0a50b190d9609e8364816b0a9c05a42f9858a0be2020c04100210e3e1c783cd055d0ece1e6838e871b0e3408b83c3075d082610481ae874f00c407b811685e30bc41d383b3079d196e1bd865984a20992172c27d058a0c1c17243a9848602121d1c3a9074504fe13f82bc816b04fc05a4657814a0a5c0574513853e144a321c0f70061163607c80ac834b0a540ff81a482670f0c1c6412f82660564097452584720ca61278260864b087410c8366829f053c24742eb8472085413042e7865209c4192426f85d609bc173438584c209441c2826689ab0a34158449d850a0c8a1e6c3b3079902a605180eb015110e616282e8864f0c4c193442b8126025c2154269813e027424e426784d208641334429812e027421c4361813a024c04b842885f30d8417c43b780120eda0d1c19903450f563218386873b00441ce83d707110eb61e883ac878f190c1e343a987aa0ea21dbc199034600441db83d5070d0f4e0e081b709a9048e2c681230a490efe1e983be8cab0f541db4653814602a2328c29905710c7e18f83548c9f09641b4408d80f60232326c25106860df41b4435786820d541ab8313050209d21cac3d30729192e13f81a08a2704f405a443d8c8210f400c8430838f071c32345118a261444117464987ae0e72323c29d0359191615481ac848f01e412343df82f606521c9c3d107250f160be8194811301e4044432186260c821e0c34106ad0d9615480b484930f141e0418980f20622123c247011305ec0444185848e06120c4c24903110b061a18364805701ec01541898312022215fc2bf04da0b021ecc3df07b1190e1ea83a2811f01ec04743df87c20f7a0c8c1770321061603c8185011119063208485002e1022320c01500361062043c079010d) (q (ReplayFast.packedGroup 6 0x33405c80cf0bb103ee30d862101861742075c17701d5029e07d80a6822b0de41e2410f830e0b7c1a940eb82a2064a01dc5df007616e2005c1d905860a4400580f905e20f3200fc009003d0366064828f008a0c14087403781b603aa008c0c3006e001c1e88010818f031c2af80d90ab9031e06380c50ae501d61ca8074821b0d141a182a5021904461a283430221044e0de84d682230a941018336821f0abc1d98010821b080c19d410b826e04e42964109840a06aa083c2fd0b05020e0bd8082811b0234124410584a60232008c00701860042081c29d035101ae035831902e103ae064855c81c703ac07140878382021a075c0eb01ae036c2c5410185520b4a06ec2830341034e08080dd056a02fc06a80d281bb040406e80c701a5040608081030176034406941038c5602f42f24101835e189207ec103020a03f40808462820b1204235810f0815040e08381028203040408283f88207040c1fe810d07e9041e089810b022a1182081c103020e0fca07ec1090202100207dc3d9069500f601e80430b6503de0a4813a81e70b741a8405584960cac02a820d03e6014410040d38bae173406985d881d7038c26880d909b5038e266857301ba15f205ac5db0ba602fc2fe40b385ee0a82057c219094d02b60b0815b025902a608f831681470ccc051408f84e209b419c402d805a023a051c32f04e901760c0805c805709ec0154087819e0a22036c0d5015d01560c5805480d708cc0b7405d8486021a02ac24b046100e6129838304c900d612c83668067023c124403183a60754117402b82520202010c3ff0036103a00fc39d0ca5007605e8010802719041f6400583720f82001c1d109090006010802b000a078c0ef8033008a073c00180390026007c116816702ba089c10f822901da0b9402a8031067a166406680e5006a0eac1d783910c9204cc051801100020074024851e806308b4113821f045201ec00481d903b6153c28880cd01ca00c400880f70719015603584f2800b00ac01c800509e606e401980450042073c00f8003002609f40ae821f00aa0a1c14882950a02140c162830705f20d5c170405580da0eda002c02b0066011401081cf000600e4009801f02ce057403c80ed05ca001421f830103d6153c2cc80cd00120edc13583b4800b08b4113821f0452001419e80e5091500160e782e5044e0c341b480790372122c072801b0a9e155c02e844306b60cfc00280b50aa900ae01081cf0066000c01c8013003e059c0ae84bb09a600fc07684c305ca039427081d9080d008601084c30066008425d803909a6000c009801f02ce0574113822901ca03b401580cb067e133c28980b50982082c27281ff0576121c0ec84e0805700840ae816701da12ec01980e50072134c01584e103b211a2015c15d02ce03b4019801f000600e4009827d00a9008600f8033000600e4009827d045a089c10f8229008a00ac0d981b909e6147c19e80cd01ca008401a8599060e194201ac07b060203ec08b86430a1500861d583910c92008402480a2805700cc02280030072004c01584f3006a01b606684ea80d7076428040358012007c13e803302ce0574076801107160ef401a80550a0100ae015803300d603340ae816701da119c0cd846480d700cc00180390026007c116816702ba089c10f822901da0cf402e833f00d6145a02ec27d00d900d618081d903e100ae01980030072004c072802b070e195401a822d044e087c114833d0a7a002402e8513016a14a40568554806b00cc07280e3003e000c01c801304fa035c01a806d87c2153c02ac30700aa0b9202ec535052e04d202ac29903360ae201ac0e50a8100ae01980e5007200ac0048540805700cc0728045007200442a080330222039402280030072004c00f802b03e20eec32a81a305220aec2a7402b8066030c07281d903b614d42a780b301fa141a009c4f9006a13e426c8593008a151c02a80090372033400883890722004c015850e80ab00240dc807b0a8e03340728011076a0e2c13583ad076e076c0f183a70a1d00e60018039038e1364290805b0a5e1494036859e8073071c001803302ce057427c84d90ace00dc06180ed0a8e03941f9403581ca151a002c0cd01ae14f2001c005000606cc01a81b7035a134a01ac1c100050016001803300f6070425d84e109860bfc07280cf071e00fc1cf83ad01f6045c32184be800700cc02a80db00ba011400184f7060a03ac275827701e604cc1e582af050e0a2c0548034800700cc02a804500ba058c001803902320c1400240398066015402281630006017401c854482c7036c1468009076e18740ed81358056141a001c0db045a089c10f8229067a18741448007000616642b081a50a15046606d861d0512001c00185a10aca0a4c286403980f60714124400581b603941c7861d073e000c00283ad022e03dc01c835f0a0903ce0088005007213a2075c4eb09e602be004835c8153080c0d8405589760154019405d806601c425d80558986033c1c786490792130c06782b2806b036c28185550c3a0a2400380030b5a15b41498514806700d401980730ae100ce01a80330af601ec02e8055026a04f42ad80f3015203ac05780070995017602e803481e7070c26540a9817e14e202ec52b00c6132a01ac0330af600d426580d50a7100d6019857b006a) (ReplayFast.packedGroup 6 0x2f60e580bd00a1007600e805181b6014424940db882e020c04b843a81b309441be800680a3027420b403587d201442194021806a0082065c3ef012a0fe200bc01707d902d605a80830196025c22240cb81060c6404b844c816b032c05a809d0821032e0418435012e1042064c269013502f606480bd019617b202fc60d00be1712067c06500be183a066c5c700b2172a04cc423019a105200bc099002d03361b884268113025c04440cb819206dc2fa40c9817a06f40da85ee817b07040df80bc818f086c11040b382fe02ca062c131023a0552044c083011102de13f82830621029604c83ec80db0d8420a809507e10066128826700da099200bc0970829005600a842d003210ba00ac015002e119a044c0890891027e04f80a506e60dbc25b40a5893e0db4251409f896a12e41b884a081371084044c089014a026c04f824707d900a605b8028803f007c2134013887a004a061c1f9025d02f60dc8634806b005c00a8482803f0cac209401d801e1742008c159028900261ba801d03060a8400482f5006900261ba80090021007600f8375003a0c9419980bc817f08f41c082648147028c2c640b3823a04c201ac0b3006900761ba801f017e09b400e40bd865e028c18d80bc803b0bd400e402b876200aa059c33905420bcc059803500f60d0c1898315021e03840b540c1823205340a740a5814a027c20c40a5813e0292054c19501ea065a028c019002e10c2025c20d009500ae0c58051005500461ba801f030602fc12b821b06a60b5c18d8011015102fe0c1825706a902f60c1831d06a500a61f88029081902de05b848d004a114a013c02708a102e606f80f0816f009c011845a811b023422f40b5891e128418c8498815b02b407640a583c2106a050c41d084a0c64208408d88ba0c6422a4089813e028420a4087810e027420f4087810e107c04b8446810f021c044849a810f12cc04f841e810308ec01c401f85e6007a004c2f5001101ce1c1848880e30914079406f8182032c2e6406d8472085a035c06b016a187c064862680d308e410a825e805b094c01f802c805300a420d4067816e0a9c1b1406384260ca2030c47f08fa0dbc23a401f86ea007a022c0fb017203342eb40438092180a020c37b006900fe128824c806f03ec2ee80bd0c5100ce019806900e201cc2de40338066178c03385c0806701bc032861280570cac08d80f6803f0b441b4821904460f040ad82ca803b028c160400986620022008c331065a09d2005c25106fa0d9a004c25506c5001e11d8264800b09cc0e64003800600ac0028009000e0f4c084800b03821322005c3d3018e05940a0810d0016042c239400b8b1e01842984009805619141e9800780560aac00180e308f10016001834502be0d040b280050012000c0af8165025a001c2484009805600240de8645036e1642004c02b002200ac00180c708f1001e003853f0aa6049c28c400782460494094851c800b0a1409583228007000c015800504ee14ea002c033000600240058005003e00ac01b855d007e0f2c09980070a76010c00e403f851e041c157403380061332015c00b000615f200fc00b000615f4001801e800b00ac0d68004805715f429d855d017e11e2008c1c102250026001800b001208942be80110066007e0e084cc802308940d682a3000a04f404640098016000c0048583002215dc0ec84a48023002411283650119002632280058afa06dc2bb400380c6002c00480030022001400f8549007e131200fc02b0b4a136c2ca804504f203340dc801e800b0044031834706820a0c1718309008201b426d84fb0b2a169c066800480db0104015c3d3019e1192008c063068e0d04015828305c60bec184801100831524262854309da154406d80048023039427d84bd09ea011403640038012002c0088063045608740eb802b0006169426d84fb03a201142024003802200ac031803f000612f201fc1c1008a100a001c02b043a08ac0eb803f0806070400184de80570104015854c8083039c07284fe8023018c1a3834506820a0c17182e905f60c24080808102d203fc02080c50021010626485370ad6021c2774011851e029402084c50aa213b40e080f90021010613b80e5008212f2052c46508c2070407c84e28103152426d84fb0b4e15a408b804501ca0292031c16902be03b2020c1c101b1002e1a38345026a002a015c0e909d9002e0e3800900560afc17d830b061a002c02080630a6e030c26240638172033426440418aba14ec05e84cc801705a40af80ef01fe0d0c00581b908f611b423b846505de01042c1400b89921334271800b09bd01062a880e70b5500ae2b1854302d2057c15f857706160c3405c80ff0b3603bc2cb80f901ce1182004c0090b5200ac13f8559068e0d1413a829f0ade02e42c4402b88f200ac2ce81b909cd00262738063005616742c481bb0ab209dc26a81bb00120f2c099804080c7156406785888057156401580630b5202fc09b4063853a0d1c1a2811e805704442d1802b0b520a741eb402b80c616c42ac82770516149c015864907920ab41828588805715641a28341010200ac090849d0b5d044603884e680c7139c10485330222018c2d141378c8a15ba09ac29f023f09fc13a411988e2052c23a40d584a20d8a035c0b5017a0354316404b846607cc025806a822f))) (q (ReplayFast.packedGroup 6 0x2c1738003002602d40238604800b0044042800d00e6020409080050136000c00980470c0d003600380850851001e0428016800b001c06b8041001a01ec10380048017026c0cb8007021e002c002833501e9004602d809b07be0902007c457013a0fc2006c075001a003c06680e70bf9003e03a800d014217e2006c103020a045c03b804f0c9500260498094800f001c0048157001e00fc06b80d1002a0bd4183800d01a60044058400d805a00fc0178009000e030406b80d100d2003408d80fd0c12008c065400d805e030417380290019005606b80d106d1002600780d701a20024008c28301e5002600480d7001e005402082a105e6044c072808f0021002606b80d100d2003c00a8009008204ac00382d502aa02b200ac0d101ae0164003806c8023046402682e8800f035c068800f022a041c0038123016e10e2007c02d01ae0344007801100da01bc0e480768023035c068800f056e03cc054400f81ae0c42006c08d0c15000e0018426800b000410b400387da006c2124001833e03a40068001001e026c03c81f701be03a4000836b000603c41178011083203ac019803b03a200140d585b4800b004420c800101d203ac019803b03a203842db8005027d004600080e90752003c04d80510121003e074819f0055000600080df00fa02ec0418240800307dc0fc80e901be003c000834101560124038835502ae03040e9815d01f608bc01e80d101310006007819d000203ac074801102ae030400c80fb00c2027c00e80d2802300440aa80c28023003c0ce800103ee07e408e813101d2037c0ae80150022009406883690592028a008c0b90022038c2fe401581d603a40d5400f800203ac0fc80e9001e055c0aa80c5015602cc0c0800d0042014400c80270b76007c00a4021801a0fec00f801901b5007e03585fd0332004607080b8801f03a401580e90186000407581f900210036007800d07f5004606080fb00220064022401d81f6066400e800f00c203440fa80f300cd00762f080e10bc9004608d81890022034c007801d033203e42f385b302520082008c01107ee0f9420c81010085004600680150b650006075808703f203a406f82bf04fe0af414d8299053e00d400080110186030407d805f008a0d540ac803d0286007a008c0df02aa03140088057017601f2012c02501de036a000c0e9057e07e4038827f057a0a6414d8035053e000406180370182018407d400181d209fc15e8299057e000418781f903ee055c062805d02be00c405d806c80bf09fc0e3829b00bd0166037807c80770164071803a80b300ec02c80650c2900ee02c80bd0be200ec0578601063e17fc0ec85c50b72021403f40af86d6031c02780af00f9031e05e864b0b7217141d4803b02a502f602c80bd0be203842fd40bd819e038c31c407f80fe0faa02dc08500d9016602c80bd0c8e031c084861900b6185a063c0e70c7902f602c81c70bf501660678059019a17da02cc1ab040a016205cc63b019e17ca03ac07501ce03542f940758bf2038c31b4025804a125a019c033042e0004078807506d6000c0fb8126812303fc20c4033850600cc05e80c70122063c05c826e818f02f406e80df0222031c07b40bd861a02f406e810d035503b607680ef084504ae1408320824f0b1c1174049869a0122079c0f30091028e0518048806b00d402440d981b20122063c0c70091006600c8048817f02fc024408181020122039c073009104961308048805b00b4024406380c60122034c069009100fe01f804880830104024400b80160122003c0070091048e0bc8048824305f402440398072012208fc2cf0091046e1bf8048823308d4024411782da0122089c3e3009104461c28048821f098c024410d879e0122085c2eb0091041e3268048820b093c02440f184b60122075c211009103a610a804881cb084c02440df8472012206bc37b0091034612880488177094c024409b87060122048c38100910226133804880fb0994024407784be012203ac25d009101be11f8048809f08ec024404d831a0122022c0db00a2009a015c0e90056106201bc04501e2013401b4045808a035c037404d817603442ea40498112026a015c0df01d2108a00dc01b020e108c0ba809b0706106411b807d082601cc16d801308220124026807702da0e5c015841e8037006c04883f08037026c0838423070603ac0ba8419046e01f4129810500e6014c0cb804f0812107c0a3801b08220fec026804900d201dc072800f00ea0e62083c41903c6106a080c3f300360f92064c1e30845025604a8414810b021404180c881ff025c04e843681d303a402884a8818b03140ab40fb8bd6038c0678631038e18ca07cc5c301c216fa07bc34f03f5017e2f480e30c5d016602f806500b21722050c0cf0c7d009e0138494811b023404980a081e7028c179836881e3173c0328610809b109420c83ed083a0134204405183da0142077c1e700a103b60f2805081d307bc02840e7837e0142072c20f00a1038e0dc805081c306dc02840d5836a0142067c1c100a103360de8050815b05fc0564089811209a203dc0cf019900d61bd80d4804f12b41b784aa804b12c41b784ae8047008c013844e8047008c012846e801b00340284021804200d203cc07900f601b206fc1eb00a1036e212842706de1052007c00f00a1) (q (ReplayFast.packedGroup 3 0xc000844b03d21102000c41b000600040648418800302140528009082a036420d800507e2048421284270016014c20f800d0002107402581910821001600180050846109c176800d000e003c05f8185084a10241668173014e08cc000841c801f022c1204007800e109a006c005024900260048415009e047c213400b8006002c21140098006108c20a81210012002e1b684248013104c002804f0012018c085841f00aa1072004c41b000603b2003c003000a0d64211836d013202fc21240058176090404180090176003a001c0050006001a002c0850852000e002836b0022021403980810072048406f808905b6) (ReplayFast.packedGroup 0 0x300020014003849f03d2125a003c09d0001001600080970106))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10493 : (runProg 5 (evenMask 217) (s10493,get4 s10493 0) p10493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h66 h76 h80 h84 h88 h95 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u72 := (R (R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88) u104 104)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10493 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2212,(R Z4802 u72 72),(R Z6877 u68 68)⟩,⟨Z696,(R u113 Z2553 113),Z5420,Z696⟩,⟨Z1202,(R u40 Z2850 40),(R Z6086 u70 70),Z1202⟩,⟨(R u93 Z1532 93),Z3306,(R Z6478 u88 88),(R u93 Z1532 93)⟩⟩,⟨⟨(R Z273 u2 2),(R u109 Z2318 109),(R (R (R Z4895 u60 60) u72 72) u124 124),(R (R Z7501 u82 82) u88 88)⟩,⟨(R u16 (R u12 Z796 12) 16),(R u113 Z2613 113),(R (R Z5750 u60 60) u124 124),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1307,(R Z2993 u124 124),(R Z6210 u74 74),Z1307⟩,⟨(R u98 (R Z1759 u97 97) 98),Z3495,Z6638,(R u98 (R Z1759 u97 97) 98)⟩⟩,⟨⟨(R u16 Z370 16),(R u109 Z2361 109),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u16 Z370 16)⟩,⟨Z994,(R (R Z2680 u84 84) u124 124),(R Z5966 u68 68),Z994⟩,⟨(R Z1407 u95 95),(R u109 (R u93 Z3141 93) 109),(R Z6366 u82 82),(R Z1407 u95 95)⟩,⟨(R u40 Z1837 40),Z3722,(R (R Z6757 u68 68) u74 74),(R u40 Z1837 40)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z2483 u80 80) u104 104),(R Z5313 u84 84),(R u16 (R u12 Z571 12) 16)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2781,(R Z6014 u68 68),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u93 Z1493 93),Z3242,Z6414,(R u93 Z1493 93)⟩,⟨(R u40 Z2032 40),Z3881,(R Z6830 u68 68),(R u40 Z2032 40)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2235,(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z7107 u88 88)⟩,⟨(R (R Z721 u70 70) u80 80),(R u49 Z2576 49),(R Z5484 u103 103),(R (R Z721 u70 70) u80 80)⟩,⟨Z1207,Z2868,(R Z6122 u88 88),Z1207⟩,⟨(R u93 Z1536 93),Z3352,(R Z6492 u88 88),(R u93 Z1536 93)⟩⟩,⟨⟨Z320,(R u109 Z2324 109),Z5062,(R Z7567 u88 88)⟩,⟨(R Z906 u2 2),(R u113 Z2617 113),(R (R Z5811 u60 60) u124 124),(R Z906 u2 2)⟩,⟨Z1327,(R Z2998 u124 124),(R Z6238 u82 82),Z1327⟩,⟨(R (R Z1812 u97 97) u103 103),Z3545,Z6672,(R (R Z1812 u97 97) u103 103)⟩⟩,⟨⟨(R u12 Z471 12),(R u109 Z2365 109),(R (R Z5184 u60 60) u124 124),(R u12 Z471 12)⟩,⟨Z999,(R u113 Z2719 113),(R Z5980 u68 68),Z999⟩,⟨(R u12 Z1416 12),Z3181,(R Z6380 u82 82),(R u12 Z1416 12)⟩,⟨(R u98 Z1858 98),Z3794,(R Z6774 u68 68),(R u98 Z1858 98)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z2487 u80 80) u104 104),(R (R Z5319 u84 84) u103 103),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1111,Z2785,(R Z6038 u70 70),Z1111⟩,⟨(R u93 Z1497 93),(R Z3261 u95 95),Z6428,(R u93 Z1497 93)⟩,⟨(R u40 Z2040 40),(R Z4755 u72 72),(R Z6837 u68 68),(R u40 Z2040 40)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z2269,(R (R (R Z4835 u60 60) u72 72) u124 124),(R (R (R Z7203 u74 74) u82 82) u88 88)⟩,⟨(R u16 (R u12 Z778 12) 16),(R u49 Z2587 49),(R (R Z5614 u60 60) u124 124),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1214,(R (R Z2892 u88 88) u104 104),Z6154,Z1214⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),Z3373,Z6576,(R (R (R Z1653 u80 80) u88 88) u95 95)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R u45 Z2334 45),(R (R Z5099 u60 60) u124 124),Z7704⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2652 u60 60),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1358 u74 74) u82 82),Z3042,Z6288,(R (R Z1358 u74 74) u82 82)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3572,Z6712,(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R u109 Z2411 109),(R (R Z5200 u84 84) u103 103),(R u12 Z522 12)⟩,⟨Z1003,Z2762,(R Z5988 u68 68),Z1003⟩,⟨Z1440,Z3205,(R Z6388 u82 82),Z1440⟩,⟨(R u40 Z1940 40),Z3854,(R (R Z6795 u68 68) u82 82),(R u40 Z1940 40)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R u113 Z2508 113),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u16 (R u12 Z583 12) 16)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),Z2810,(R (R Z6054 u70 70) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨(R u29 Z1508 29),Z3273,(R Z6450 u88 88),(R u29 Z1508 29)⟩,⟨(R u40 Z2053 40),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z6851 u68 68),(R u40 Z2053 40)⟩⟩⟩,⟨⟨⟨Z263,(R u109 Z2313 109),(R (R (R Z4873 u60 60) u72 72) u124 124),Z7383⟩,⟨(R u16 (R u12 Z789 12) 16),(R u113 Z2602 113),(R (R Z5735 u60 60) u124 124),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1227,Z2965,(R (R Z6180 u74 74) u82 82),Z1227⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3454,Z6586,(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u40 Z366 40),(R u109 Z2356 109),(R (R Z5145 u60 60) u124 124),Z7782⟩,⟨Z990,(R Z2675 u124 124),(R (R Z5872 u60 60) u124 124),Z990⟩,⟨Z1380,(R Z3049 u124 124),(R (R Z6354 u82 82) u88 88),Z1380⟩,⟨(R u40 Z1825 40),Z3649,(R (R Z6726 u68 68) u70 70),(R u40 Z1825 40)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R u109 Z2424 109),(R (R Z5274 u60 60) u124 124),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1007,Z2772,(R Z6006 u68 68),Z1007⟩,⟨(R u93 Z1485 93),Z3211,(R Z6400 u82 82),(R u93 Z1485 93)⟩,⟨(R u40 Z1983 40),Z3873,(R Z6812 u68 68),(R u40 Z1983 40)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R u49 Z2529 49),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1155,(R Z2834 u103 103),(R Z6078 u70 70),Z1155⟩,⟨(R u93 Z1528 93),Z3294,(R Z6466 u88 88),(R u93 Z1528 93)⟩,⟨(R u98 Z2176 98),(R (R Z4788 u72 72) u84 84),(R Z6868 u68 68),(R u98 Z2176 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z2223,(R Z4803 u72 72),(R (R Z6906 u70 70) u74 74)⟩,⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R u113 (R u98 Z2554 98) 113),Z5434,(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1203,(R u40 Z2856 40),(R Z6094 u70 70),Z1203⟩,⟨(R u93 Z1533 93),Z3310,(R Z6480 u88 88),(R u93 Z1533 93)⟩⟩,⟨⟨Z308,(R u109 Z2319 109),(R (R (R Z4898 u60 60) u72 72) u124 124),(R (R Z7506 u82 82) u88 88)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2614 113),(R (R Z5751 u60 60) u124 124),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1321,(R Z2994 u124 124),(R Z6214 u74 74),Z1321⟩,⟨Z1788,Z3498,Z6652,Z1788⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R u109 Z2362 109),(R Z5171 u103 103),(R u40 (R u16 Z371 16) 40)⟩,⟨Z995,(R u49 Z2682 49),(R (R Z5974 u68 68) u82 82),Z995⟩,⟨(R Z1408 u95 95),(R u109 (R u93 Z3147 93) 109),(R Z6368 u82 82),(R Z1408 u95 95)⟩,⟨Z1838,Z3756,(R (R Z6758 u68 68) u74 74),Z1838⟩⟩,⟨⟨(R u12 Z574 12),(R Z2484 u80 80),(R Z5316 u84 84),(R u12 Z574 12)⟩,⟨Z1095,Z2782,(R Z6016 u68 68),Z1095⟩,⟨(R u93 Z1494 93),Z3258,Z6416,(R u93 Z1494 93)⟩,⟨(R u40 Z2033 40),Z3885,(R Z6832 u68 68),(R u40 Z2033 40)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2241,(R Z4815 u72 72),Z7125⟩,⟨Z724,(R u49 Z2577 49),(R (R (R Z5485 u60 60) u103 103) u124 124),Z724⟩,⟨Z1209,Z2871,Z6134,Z1209⟩,⟨(R u29 Z1566 29),Z3353,Z6512,(R u29 Z1566 29)⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R u109 Z2325 109),(R (R Z5070 u60 60) u124 124),Z7582⟩,⟨(R Z907 u2 2),Z2628,(R (R Z5814 u60 60) u124 124),(R Z907 u2 2)⟩,⟨(R (R Z1354 u74 74) u82 82),Z3018,(R Z6246 u88 88),(R (R Z1354 u74 74) u82 82)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3546,Z6676,(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u12 Z475 12),(R u45 Z2394 45),(R (R Z5187 u60 60) u124 124),(R u12 Z475 12)⟩,⟨Z1000,Z2731,(R (R Z5982 u68 68) u88 88),Z1000⟩,⟨(R u12 Z1425 12),Z3182,(R Z6382 u82 82),(R u12 Z1425 12)⟩,⟨(R (R Z1869 u68 68) u104 104),Z3799,(R Z6778 u68 68),(R (R Z1869 u68 68) u104 104)⟩⟩,⟨⟨(R u12 Z579 12),(R u49 Z2490 49),(R Z5329 u84 84),(R u12 Z579 12)⟩,⟨Z1114,Z2786,(R (R Z6046 u70 70) u82 82),Z1114⟩,⟨(R (R u93 Z1499 93) u95 95),Z3264,Z6436,(R (R u93 Z1499 93) u95 95)⟩,⟨(R u40 Z2042 40),(R (R Z4760 u72 72) u103 103),(R Z6838 u68 68),(R u40 Z2042 40)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2273,(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z7241 u74 74)⟩,⟨(R u16 (R u12 Z782 12) 16),(R u49 Z2588 49),(R (R Z5714 u60 60) u124 124),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1215,(R u113 Z2921 113),Z6156,Z1215⟩,⟨(R (R Z1654 u88 88) u95 95),Z3375,Z6578,(R (R Z1654 u88 88) u95 95)⟩⟩,⟨⟨Z356,(R u45 Z2335 45),Z5118,Z7722⟩,⟨(R (R (R Z985 u67 67) u81 81) u84 84),(R Z2653 u60 60),(R (R Z5854 u60 60) u124 124),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1359 u74 74) u82 82),Z3043,Z6292,(R (R Z1359 u74 74) u82 82)⟩,⟨Z1818,Z3613,(R (R Z6720 u68 68) u70 70),Z1818⟩⟩,⟨⟨Z557,(R u109 Z2412 109),(R (R Z5232 u60 60) u124 124),Z557⟩,⟨Z1004,Z2763,(R Z5994 u68 68),Z1004⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z3206,(R Z6392 u82 82),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u98 Z1956 98),Z3861,(R (R Z6805 u68 68) u82 82),(R u98 Z1956 98)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R u113 Z2511 113),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u16 (R u12 Z584 12) 16)⟩,⟨(R (R Z1145 u70 70) u88 88),Z2815,(R Z6066 u70 70),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u29 Z1509 29),Z3279,(R Z6452 u88 88),(R u29 Z1509 29)⟩,⟨(R u45 Z2084 45),(R (R Z4784 u72 72) u84 84),(R Z6855 u68 68),(R u45 Z2084 45)⟩⟩⟩,⟨⟨⟨Z267,(R u109 Z2314 109),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R Z7490 u82 82)⟩,⟨(R u16 (R u12 Z790 12) 16),(R u113 Z2603 113),(R (R Z5740 u60 60) u124 124),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1255 29),Z2979,(R (R Z6186 u74 74) u88 88),(R u29 Z1255 29)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3458,Z6588,(R u98 (R u66 Z1751 66) 98)⟩⟩,⟨⟨(R u16 Z367 16),(R u109 Z2357 109),(R (R Z5154 u60 60) u124 124),Z7786⟩,⟨Z991,(R (R Z2676 u84 84) u124 124),(R (R Z5954 u68 68) u70 70),Z991⟩,⟨Z1383,Z3051,(R (R Z6356 u82 82) u88 88),Z1383⟩,⟨Z1828,Z3689,(R (R Z6730 u68 68) u70 70),Z1828⟩⟩,⟨⟨(R u12 Z567 12),Z2467,(R (R (R Z5289 u60 60) u103 103) u124 124),(R u12 Z567 12)⟩,⟨Z1008,Z2773,(R Z6008 u68 68),Z1008⟩,⟨(R u93 Z1486 93),Z3216,(R Z6402 u88 88),(R u93 Z1486 93)⟩,⟨(R u40 Z1984 40),Z3876,(R Z6817 u68 68),(R u40 Z1984 40)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R u49 Z2531 49),(R Z5381 u84 84),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1158,Z2840,(R Z6080 u70 70),Z1158⟩,⟨(R u93 Z1529 93),Z3298,(R Z6470 u88 88),(R u93 Z1529 93)⟩,⟨(R Z2185 u74 74),(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),(R Z6869 u68 68),(R Z2185 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z2224,(R Z4804 u72 72),(R (R Z6979 u70 70) u88 88)⟩,⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R u113 (R u98 Z2556 98) 113),(R (R Z5478 u60 60) u124 124),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨Z1204,(R u40 Z2859 40),Z6106,Z1204⟩,⟨(R u93 Z1534 93),(R Z3312 u124 124),(R Z6482 u88 88),(R u93 Z1534 93)⟩⟩,⟨⟨Z309,(R u109 Z2320 109),(R (R (R Z4901 u60 60) u72 72) u124 124),(R Z7516 u82 82)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2615 113),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1322,(R Z2995 u124 124),(R Z6224 u74 74),Z1322⟩,⟨Z1789,Z3505,Z6656,Z1789⟩⟩,⟨⟨(R u40 Z372 40),(R u109 Z2363 109),(R (R Z5175 u60 60) u124 124),(R u40 Z372 40)⟩,⟨Z996,(R u113 Z2708 113),(R (R Z5976 u68 68) u82 82),Z996⟩,⟨(R Z1412 u95 95),(R u109 (R u93 Z3150 93) 109),(R Z6374 u82 82),(R Z1412 u95 95)⟩,⟨(R u98 Z1846 98),Z3763,(R (R Z6759 u68 68) u74 74),(R u98 Z1846 98)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z2485 u80 80) u104 104),(R Z5317 u84 84),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1107,Z2783,(R Z6022 u68 68),Z1107⟩,⟨(R u93 Z1495 93),(R Z3259 u95 95),Z6422,(R u93 Z1495 93)⟩,⟨(R u40 Z2036 40),(R (R Z4752 u72 72) u84 84),(R Z6833 u68 68),(R u40 Z2036 40)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R u12 Z2246 12),(R (R (R Z4823 u60 60) u72 72) u124 124),(R Z7183 u74 74)⟩,⟨(R (R Z773 u80 80) u95 95),(R u49 Z2578 49),(R (R (R Z5563 u60 60) u103 103) u124 124),(R (R Z773 u80 80) u95 95)⟩,⟨Z1212,Z2877,Z6142,Z1212⟩,⟨(R u29 Z1569 29),Z3357,Z6524,(R u29 Z1569 29)⟩⟩,⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R u109 Z2326 109),(R Z5073 u84 84),Z7622⟩,⟨Z959,(R Z2650 u60 60),(R (R Z5815 u60 60) u124 124),Z959⟩,⟨(R Z1355 u82 82),Z3037,Z6252,(R Z1355 u82 82)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3547,Z6694,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z478,(R u45 Z2398 45),(R (R Z5190 u60 60) u124 124),Z478⟩,⟨Z1001,Z2749,(R (R Z5984 u68 68) u88 88),Z1001⟩,⟨(R u12 Z1427 12),Z3183,(R Z6384 u82 82),(R u12 Z1427 12)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3800,(R (R Z6793 u68 68) u82 82),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R u12 Z580 12),(R u113 Z2506 113),(R Z5330 u84 84),(R u12 Z580 12)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),Z2795,(R (R Z6048 u70 70) u82 82),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨(R u29 Z1505 29),Z3266,Z6442,(R u29 Z1505 29)⟩,⟨(R u40 Z2043 40),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z6849 u68 68),(R u40 Z2043 40)⟩⟩⟩,⟨⟨⟨Z261,Z2279,(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z7260 u74 74)⟩,⟨(R u16 (R u12 Z783 12) 16),(R u49 Z2589 49),(R (R Z5722 u60 60) u124 124),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1218,(R u113 Z2934 113),Z6162,Z1218⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z3434,Z6580,(R (R (R Z1656 u80 80) u88 88) u95 95)⟩⟩,⟨⟨(R u16 Z364 16),(R u45 Z2337 45),(R (R Z5124 u60 60) u124 124),Z7776⟩,⟨(R (R (R Z986 u67 67) u81 81) u84 84),(R Z2654 u60 60),(R (R Z5869 u60 60) u124 124),(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨Z1360,Z3044,(R Z6350 u82 82),Z1360⟩,⟨(R u40 Z1823 40),Z3620,(R (R Z6722 u68 68) u70 70),(R u40 Z1823 40)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u109 Z2420 109),(R (R Z5244 u60 60) u124 124),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨Z1005,Z2764,(R Z5996 u68 68),Z1005⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z3207,(R Z6394 u82 82),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u98 Z1967 98),Z3866,(R (R Z6806 u68 68) u88 88),(R u98 Z1967 98)⟩⟩,⟨⟨(R u12 Z589 12),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u12 Z589 12)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z2818,(R Z6068 u70 70),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨(R u29 Z1510 29),Z3292,(R Z6458 u88 88),(R u29 Z1510 29)⟩,⟨Z2159,(R (R Z4785 u72 72) u84 84),(R Z6863 u68 68),Z2159⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R u109 Z2316 109),(R (R (R Z4886 u60 60) u72 72) u124 124),(R Z7495 u82 82)⟩,⟨(R u16 (R u12 Z794 12) 16),(R u113 Z2604 113),(R (R Z5744 u60 60) u124 124),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1281 93),Z2990,(R Z6192 u74 74),(R u93 Z1281 93)⟩,⟨(R u98 Z1755 98),Z3489,Z6600,(R u98 Z1755 98)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R u109 Z2358 109),(R (R Z5162 u60 60) u124 124),Z7818⟩,⟨Z992,(R (R Z2678 u84 84) u124 124),(R (R Z5956 u68 68) u70 70),Z992⟩,⟨Z1394,(R u45 (R u29 Z3115 29) 45),(R Z6358 u82 82),Z1394⟩,⟨(R u40 Z1835 40),Z3691,(R (R Z6753 u68 68) u74 74),(R u40 Z1835 40)⟩⟩,⟨⟨(R u12 Z569 12),Z2473,(R (R Z5295 u60 60) u124 124),(R u12 Z569 12)⟩,⟨Z1009,Z2774,(R Z6010 u68 68),Z1009⟩,⟨(R u93 Z1487 93),Z3234,(R Z6404 u88 88),(R u93 Z1487 93)⟩,⟨Z1996,Z3879,(R (R Z6818 u68 68) u88 88),Z1996⟩⟩,⟨⟨Z671,(R u113 Z2549 113),(R (R (R Z5415 u60 60) u84 84) u124 124),Z671⟩,⟨Z1193,(R u40 Z2846 40),(R Z6082 u70 70),Z1193⟩,⟨(R u93 Z1530 93),Z3300,(R Z6472 u88 88),(R u93 Z1530 93)⟩,⟨Z2189,(R Z4799 u72 72),(R Z6873 u68 68),Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z2225,(R (R Z4805 u72 72) u103 103),(R (R Z6981 u70 70) u88 88)⟩,⟨(R (R Z720 u74 74) u80 80),Z2575,(R Z5482 u103 103),(R (R Z720 u74 74) u80 80)⟩,⟨Z1206,Z2867,(R Z6114 u82 82),Z1206⟩,⟨(R u93 Z1535 93),Z3351,(R Z6486 u88 88),(R u93 Z1535 93)⟩⟩,⟨⟨Z310,(R u109 Z2321 109),(R (R (R Z4902 u60 60) u72 72) u124 124),(R Z7556 u82 82)⟩,⟨(R Z904 u2 2),(R u113 Z2616 113),(R Z5792 u103 103),(R Z904 u2 2)⟩,⟨Z1323,(R Z2996 u124 124),(R Z6232 u74 74),Z1323⟩,⟨Z1791,Z3506,Z6660,Z1791⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R u109 Z2364 109),(R (R Z5180 u60 60) u124 124),(R u40 (R u16 Z373 16) 40)⟩,⟨Z998,(R u113 Z2713 113),(R Z5978 u68 68),Z998⟩,⟨Z1413,(R u109 (R u93 Z3151 93) 109),(R Z6378 u82 82),Z1413⟩,⟨(R u98 Z1847 98),Z3793,(R (R Z6763 u68 68) u74 74),(R u98 Z1847 98)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z2486 u80 80) u104 104),(R Z5318 u84 84),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1108,Z2784,(R Z6028 u68 68),Z1108⟩,⟨(R u93 Z1496 93),(R Z3260 u95 95),Z6426,(R u93 Z1496 93)⟩,⟨(R u40 Z2037 40),(R Z4753 u72 72),(R Z6836 u68 68),(R u40 Z2037 40)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R u12 Z2251 12),(R Z4829 u72 72),(R Z7187 u74 74)⟩,⟨(R (R Z774 u80 80) u95 95),(R u49 Z2579 49),(R (R Z5605 u60 60) u124 124),(R (R Z774 u80 80) u95 95)⟩,⟨Z1213,(R (R Z2890 u88 88) u104 104),Z6146,Z1213⟩,⟨Z1645,Z3359,Z6528,Z1645⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u109 Z2328 109),(R Z5079 u84 84),Z7703⟩,⟨Z960,Z2651,(R (R (R Z5835 u60 60) u103 103) u124 124),Z960⟩,⟨(R (R Z1357 u74 74) u82 82),Z3038,Z6270,(R (R Z1357 u74 74) u82 82)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3550,Z6708,(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z512,(R u109 Z2409 109),(R Z5194 u84 84),Z512⟩,⟨Z1002,Z2754,(R Z5986 u68 68),Z1002⟩,⟨(R u12 Z1430 12),Z3195,(R Z6386 u82 82),(R u12 Z1430 12)⟩,⟨Z1924,Z3825,(R (R (R Z6794 u68 68) u82 82) u88 88),Z1924⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R u113 Z2507 113),(R (R Z5332 u84 84) u103 103),(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R Z1143 u82 82) u88 88),Z2807,(R Z6052 u70 70),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u29 Z1507 29),Z3268,Z6448,(R u29 Z1507 29)⟩,⟨(R u40 Z2049 40),(R (R Z4768 u72 72) u84 84),(R Z6850 u68 68),(R u40 Z2049 40)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z2292 u76 76) u124 124),(R (R (R Z4865 u60 60) u72 72) u124 124),(R Z7278 u74 74)⟩,⟨(R u16 (R u12 Z788 12) 16),(R u49 Z2591 49),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1224,Z2942,(R (R Z6178 u74 74) u82 82),Z1224⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z3451,Z6584,(R (R (R Z1657 u80 80) u88 88) u95 95)⟩⟩,⟨⟨Z365,(R u45 Z2338 45),Z5139,Z7781⟩,⟨(R (R Z988 u67 67) u81 81),Z2666,(R (R Z5870 u60 60) u124 124),(R (R Z988 u67 67) u81 81)⟩,⟨Z1369,(R Z3046 u124 124),(R Z6352 u82 82),Z1369⟩,⟨(R u40 Z1824 40),Z3642,(R (R Z6725 u68 68) u70 70),(R u40 Z1824 40)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u109 Z2421 109),(R (R Z5265 u60 60) u124 124),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨Z1006,Z2771,(R Z6004 u68 68),Z1006⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z3208,(R Z6398 u82 82),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z1974 u70 70) u104 104),Z3868,(R Z6807 u68 68),(R (R Z1974 u70 70) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R u49 Z2526 49),(R (R Z5374 u84 84) u103 103),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1148,Z2822,(R Z6074 u70 70),Z1148⟩,⟨(R u93 Z1527 93),Z3293,(R Z6460 u88 88),(R u93 Z1527 93)⟩,⟨(R u98 Z2164 98),(R (R Z4786 u72 72) u84 84),(R Z6864 u68 68),(R u98 Z2164 98)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R u109 Z2317 109),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z7500 u82 82)⟩,⟨(R u16 (R u12 Z795 12) 16),(R u113 Z2605 113),(R (R Z5747 u60 60) u124 124),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1287 93),Z2991,(R Z6198 u74 74),(R u93 Z1287 93)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z3491,Z6630,(R u98 (R u66 Z1756 66) 98)⟩⟩,⟨⟨(R u40 Z369 40),(R u109 Z2359 109),(R Z5168 u103 103),Z7822⟩,⟨Z993,(R (R Z2679 u84 84) u124 124),(R Z5958 u68 68),Z993⟩,⟨Z1395,(R u45 (R u29 Z3121 29) 45),(R Z6360 u82 82),Z1395⟩,⟨(R u40 Z1836 40),Z3710,(R (R Z6755 u68 68) u74 74),(R u40 Z1836 40)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z2482 u104 104),(R (R Z5310 u60 60) u124 124),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1077 93),Z2775,(R Z6012 u68 68),(R u93 Z1077 93)⟩,⟨(R u93 Z1488 93),Z3235,Z6408,(R u93 Z1488 93)⟩,⟨(R u40 Z2031 40),Z3880,(R (R Z6824 u68 68) u88 88),(R u40 Z2031 40)⟩⟩,⟨⟨(R u16 Z682 16),(R u113 (R u98 Z2551 98) 113),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u16 Z682 16)⟩,⟨(R (R Z1196 u88 88) u95 95),Z2847,(R Z6084 u70 70),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u93 Z1531 93),Z3304,(R Z6474 u88 88),(R u93 Z1531 93)⟩,⟨Z2209,(R Z4800 u72 72),(R Z6874 u68 68),Z2209⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10493 ok10493)
