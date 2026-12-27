import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1121531563521802424) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 918841538044854318) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8855446061760190873654) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 135250937036836) (lf 7315726437) (lf 7315726437))) (node (node (lf 40133315338247) (lf 3227941) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702322458773) (lf 1135006070465789968) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 7969732104954111623176) (lf 6510223437) (lf 6510223437)) (node (lf 132506789159081) (lf 118760544075846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780456) (lf 117659824472116) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002018649834406036) (lf 78074720927756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374702) (lf 118760409858116) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99517413499013) (lf 131948912074768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 7084333443002902364200) (lf 1630403) (lf 1630403)) (node (lf 761931) (lf 8707836058382994440206) (lf 761931) (lf 761931)) (lf 9150688575524852891828))) (node (node (node (lf 1204363) (lf 210015244697710) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 954875284275494988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 8855446071655795523656) (lf 630859) (lf 630859)) (node (lf 16443547845) (lf 130852890460196) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3522863) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 1117024657037197328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 108860778528776) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 135254426697816) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3342691) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 114358605185036) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 8707908146763358076998) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 127004935774343) (lf 12080144436) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 9298167911833444024360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369933) (lf 114359142055956) (lf 8389369933) (lf 8389369933)) (lf 136905775538391))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 11274616848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323595) (lf 9150593984532266614870) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257831) (lf 8560181054193896308774) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3408193) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 138549740404776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 7969876220142187741192) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 7969885253729721565240) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117659959222406) (lf 3342711) (lf 117659959222406) (lf 117659959222406)) (node (lf 2072765) (lf 139651399532616) (lf 2072765) (lf 2072765)) (node (lf 9076798001593970114710) (lf 7674593210272011567118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 129756331606096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 57727112241161) (lf 14362001475) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 1585320401323098192) (lf 129752439291926) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9372063017957968363702))) (node (node (node (lf 2617434119) (lf 3522833) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 900812289282998288) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 8559928836122088685576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487591464) (lf 127555697705016) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11678113930) (lf 3490125) (lf 11678113930) (lf 11678113930)) (node (lf 66524816023593) (lf 100067235512366) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632852) (lf 9002947931467330224136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574827) (lf 130854232637496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 319523) (lf 3441023) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 136353804124246) (lf 17114325175) (lf 17114325175)) (node (lf 119311441764553) (lf 9002839848374808018958) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576213) (lf 130857453863016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1044936279962468516) (lf 17046683715) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 7379562419573154644020) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 9076734915458884042774) (lf 1892581) (lf 1892581)) (lf 13872496543863466164312)))) (node (node (node (node (lf 548871) (lf 2072701) (lf 548871) (lf 548871)) (node (lf 11068532857727317475340) (lf 1144021519413788718) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 9150666024534118629430) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 107763145932836) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9002839869819446395028) (lf 1144014369366392848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 9002749773083725561864) (lf 7583965257) (lf 7583965257)) (node (lf 8855486620552901755048) (lf 135253218738246) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 945853788350218387) (lf 3539291) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 129755526299716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8412490009117514285188) (lf 138551552344080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 8264952085320225423400) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810643) (lf 127552879132686) (lf 1810643) (lf 1810643)) (lf 69827109511283))) (node (node (node (lf 1597587) (lf 140204310388959) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 1135019269370642508) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 108862791794726) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 94569274638376) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 129751499767816) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930637) (lf 1900648) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691175955) (lf 3244397) (lf 3691175955) (lf 3691175955)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 81373390077966) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506990739664) (lf 134153707094086) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 127005875298439) (lf 12214362166) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 1843421) (lf 130851816718356) (lf 1843421) (lf 1843421)) (lf 140204444672183))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 12214255632) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 9372026971011221946454) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 8781587019075087368230) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3522881) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 9002893888271801679880) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 108863999754296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1810573) (lf 3187075) (lf 1810573) (lf 1810573)) (node (lf 532543) (lf 131955086458956) (lf 532543) (lf 532543)) (node (lf 66526426882133) (lf 107761669537806) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306044981) (lf 135253889826896) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 57728185999369) (lf 16107462768) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 9150539919346505515054) (lf 40136939708425) (lf 40136939708425)) (node (lf 193520556769360) (lf 7305739397988488773654) (lf 193520556769360) (lf 193520556769360)) (lf 9372058511608756486326))) (node (node (node (lf 10134560903) (lf 3293461) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593222676) (lf 1116985074618007568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449747527) (lf 8707529810309797806088) (lf 7449747527) (lf 7449747527)) (node (lf 132506789404841) (lf 135252279214136) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898505) (lf 3539279) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107974313) (lf 116559910174766) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470319301) (lf 8707836055084459556872) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584210991) (lf 7674737355146901635140) (lf 7584210991) (lf 7584210991))) (node (node (lf 1368227) (lf 286736) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 136354475212896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136903762043081) (lf 7969885230639977381902) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028053) (lf 130857722298476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1044936279962452104) (lf 878300894658461736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 9298059832039456702516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 135249997512726) (lf 1876131) (lf 1876131)) (lf 136905775554793)))) (node (node (node (node (lf 1138821) (lf 1711436585126035516) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 900825483422752832) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 108862657576996) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3326251) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772796967) (lf 1080976068271767568) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965201) (lf 7305658325498614562824) (lf 7583965201) (lf 7583965201)) (node (lf 7449976939) (lf 129756331606096) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678052057092) (lf 3440993) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1414164371881738282) (lf 112162400469046) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 65426915254295) (lf 114358605185036) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171728) (lf 7969930297422576746566) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30239724216359) (lf 11275624488) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 7527172394363048755240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728715) (lf 82473304375316) (lf 1728715) (lf 1728715)) (lf 69826975260759))) (node (node (node (lf 1409359877) (lf 140204243140798) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1144030866671910996) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 9298276018015710412876) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 129753513033766) (lf 7449927751) (lf 7449927751))) (node (node (lf 909820592747806859) (lf 3211577) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101717107859607) (lf 105564391079976) (lf 101717107859607) (lf 101717107859607)) (node (lf 131955422757064) (lf 1114120) (lf 131955422757064) (lf 131955422757064)) (node (lf 110016382146554406048989228) (lf 1949806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838921751) (lf 3482023) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 139650862661696) (lf 12953559213) (lf 12953559213)) (node (lf 135804653068487) (lf 8781325797102559870990) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 8781623070961850581072) (lf 16443662547) (lf 16443662547))) (node (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 9371846803936382615596) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353229) (lf 9076536757075279380502) (lf 16980353229) (lf 16980353229)) (lf 140204310421719))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 14227767312) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301325) (lf 9372063014101892137072) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 8707908129171172032550) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3260741) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 116559775957036) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135158341) (lf 7969885227341442498568) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 8560262128882793775160) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 157234323701774) (lf 3416479) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 53332287332425) (lf 127552879132686) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434676557187077582389332) (lf 127557845188696) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 101716168335497) (lf 16644333688) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 8855446057362144362542) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101305041) (lf 7674728322658879438870) (lf 15101305041) (lf 15101305041)) (lf 66528440393785))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 810742494416699408) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698319) (lf 7674521149379438624776) (lf 7449698319) (lf 7449698319)) (node (lf 136905372803301) (lf 118760409858116) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023080250851336) (lf 3359063) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136901614297257) (lf 136351119769646) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704738771141) (lf 9076842994153359736840) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 7969930296323065118788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29140078370853) (lf 107213658325008) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 138554572243056) (lf 175926223011896) (lf 175926223011896)) (node (lf 136904298930377) (lf 108861181181966) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641074869) (lf 135256305746036) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3154468875) (lf 1135014319756378152) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 9298122882434240004148) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 136905775456441)))) (node (node (node (node (lf 1138823) (lf 139104597278908) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 1080973874818842696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 9371909865326282195008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 118758262374436) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3457325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424633258007) (lf 1135023662652096528) (lf 65424633258007) (lf 65424633258007)) (node (lf 62128917192781) (lf 8781397851398063046664) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 1704016) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925139) (lf 3539297) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 12618104419557713788998) (lf 1146892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507192107217) (lf 9076734941847163109446) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100617059377319) (lf 11677319203) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 7822338313941447966760) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321741) (lf 118757188632596) (lf 6510321741) (lf 6510321741)) (lf 113039213253971786519461942))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9298239993616737894484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 8560118003799113007142) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270128132100) (lf 3506491) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 117659019165736) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 7674728341350577111096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100065692762246) (lf 3309941) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548469) (lf 123158724870216) (lf 1548469) (lf 1548469)) (node (lf 8191327264458147414166) (lf 90169483231246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 9076843033735778336848) (lf 16309182643) (lf 16309182643))) (node (node (lf 22542605918217) (lf 13690830915) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9298113870836938735660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114603743) (lf 107762206408726) (lf 17114603743) (lf 17114603743)) (lf 140204310323383))) (node (node (node (lf 2617319431) (lf 3375377) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 16643981328) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 76974940848136) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500509225) (lf 107764488110136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385039) (lf 3293511) (lf 385039) (lf 385039)) (node (lf 66524279136297) (lf 136350985551916) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327403610133) (lf 108860778528776) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368015970476) (lf 9003056044246666379320) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 157234323701774) (lf 3539325) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 12691900407449987498068) (lf 1163278) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187076642734132) (lf 134154915053656) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 128105521160357) (lf 16912769148) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 9372062977818008420398) (lf 57729796874309) (lf 57729796874309)) (node (lf 942181) (lf 108861718052886) (lf 942181) (lf 942181)) (lf 66528306077785))) (node (node (node (lf 13356032135) (lf 3490079) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 1144009971319816208) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754050588686) (lf 6125057697579801018376) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 136904835899561) (lf 134153572876356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570224147) (lf 3178841) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184553) (lf 105565196386356) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510330671253) (lf 129751499767816) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773485231) (lf 9076734940747651481668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88255274414894044026257412) (lf 107214597963792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 1117012018962530504) (lf 8781587005880947834894) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 134705544077493)) (node (node (lf 15772000427) (lf 1116999921515298860) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 8265006136212335362102) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 107763145932836) (lf 1990851) (lf 1990851)) (lf 136905641107641))))) (node (node (node (node (node (lf 155653) (lf 9187586568371679461560) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 954870335063883822) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1343524) (lf 7852597349) (lf 7852597349))) (node (node (lf 22541129293829) (lf 3260709) (lf 22541129293829) (lf 22541129293829)) (node (lf 6936804533563976614036) (lf 918834384642424848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965261) (lf 8560027915313891016712) (lf 7583965261) (lf 7583965261)) (node (lf 136904835670185) (lf 127556637229126) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120764072) (lf 123157382692916) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9002984002601856041108) (lf 81373255860236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341934) (lf 8707908145663846449220) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 125906229502117) (lf 131954482479120) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 8855220874082240544808) (lf 1663171) (lf 1663171)) (node (lf 680011) (lf 9002983963562884136974) (lf 680011) (lf 680011)) (lf 9298262528114529304756))) (node (node (node (lf 1335435) (lf 210015244697662) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 1080976073842098252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996939) (lf 9298113888429124780108) (lf 5167996939) (lf 5167996939)) (node (lf 16443547813) (lf 134151425392676) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3375413) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1135043453861691408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 114358336749576) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930667) (lf 1769560) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295670933) (lf 3178857) (lf 14295670933) (lf 14295670933)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748119) (lf 8707836057283482812428) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 127556637229126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100617059360903) (lf 13087703092) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305045) (lf 8707836061681529323540) (lf 15101305045) (lf 15101305045)) (lf 136905775538359))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 11543085072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 9298167937122211463254) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 108862791794726) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 3440961) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 139649252048936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 8560172030501967134728) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 8560181064089500958776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220749) (lf 3424633) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 8560036925811680657422) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 9076870055333542608976) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31338833158153) (lf 14362894422) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 8264961095818015064110) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401323098192) (lf 134150485868566) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9372063017957968232630))) (node (node (node (lf 4764917767) (lf 3391763) (lf 4764917767) (lf 4764917767)) (node (lf 93089501971846011145191444) (lf 918826688060915728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 8707502788712033533960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205353373736) (lf 129754720993336) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11678113926) (lf 3539277) (lf 11678113926) (lf 11678113926)) (node (lf 11511308765289750364200) (lf 105564793733166) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 102762974726248130400518164) (lf 9076734907762302648328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826572574823) (lf 9076897063737167347768) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 352291) (lf 3473791) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 136903762043093) (lf 101164599672846) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664576181) (lf 9076897090125446414440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1044928033423917192) (lf 17047249022) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 8265006135112823734324) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 114359276273686) (lf 1925349) (lf 1925349)) (lf 13872496543863466033208)))) (node (node (node (node (lf 286739) (lf 1711436585663037532) (lf 286739) (lf 286739)) (node (lf 11068532865973856059404) (lf 918833290969448500) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 9372026953419035902006) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 7969885242734605287460) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3260711) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 918844280247222288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436416017) (lf 90169080578056) (lf 5436416017) (lf 5436416017)) (node (lf 9150634525732254580904) (lf 1622086) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 139650057355316) (lf 516147) (lf 516147)) (node (lf 48934106587207) (lf 91268860657676) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856946257) (lf 130855037943876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8412526037914533249156) (lf 139646432993296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 7379517376979811090472) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 69827109511255))) (node (node (node (lf 7158066364012550996100) (lf 140204310388927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 1144026468625399884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 114360350015526) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091751) (lf 95668786282536) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 130851011411976) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727060930605) (lf 130857722298476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838659603) (lf 3285391) (lf 5838659603) (lf 5838659603)) (node (lf 8389107765) (lf 131954281152576) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 82472901722126) (lf 119311441649815) (lf 119311441649815)) (node (lf 1990771) (lf 135253218738246) (lf 1990771) (lf 1990771))) (node (node (lf 6715398561535624495238) (lf 13087719478) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5839069255) (lf 7896071249239915102252) (lf 5839069255) (lf 5839069255)) (node (lf 14832804045) (lf 135249863294996) (lf 14832804045) (lf 14832804045)) (lf 136905775440087))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 12885426192) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 9298240000213807661152) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309182611) (lf 9076680864566774104072) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590605) (lf 8560226100085774745656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1810621) (lf 3219847) (lf 1810621) (lf 1810621)) (node (lf 8523358271) (lf 136353133035596) (lf 8523358271) (lf 8523358271)) (node (lf 53332287348809) (lf 108861181181966) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305913909) (lf 8707908156658962727000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101716168335525) (lf 16107044931) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 9298113871936450363438) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321433) (lf 7969822184643240591382) (lf 15101321433) (lf 15101321433)) (lf 2039929))) (node (node (node (lf 11208302727) (lf 3162391) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740197) (lf 1134999473395925008) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436399631) (lf 81372987424776) (lf 5436399631) (lf 5436399631)) (node (lf 136904835915977) (lf 1507384) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361882121) (lf 3293523) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297269) (lf 117659421818926) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112149942421) (lf 118756383326216) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735147) (lf 7969885260326791331908) (lf 8523735147) (lf 8523735147))) (node (node (lf 1400995) (lf 1335312) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 138553498501216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709622493385) (lf 8560181040999756775438) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028021) (lf 134156257230956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400875) (lf 878301994170105896) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9371846808334429126708) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 91270471270436) (lf 1925351) (lf 1925351)) (lf 136905775554777)))) (node (node (node (node (lf 1204357) (lf 14020088509751603462204) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 1144021520621748288) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 9298059838636526469184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 114360215797796) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3375405) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772698647) (lf 1117004865827602448) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960523) (lf 130855843250256) (lf 7449960523) (lf 7449960523))) (node (node (lf 1243039680132456466) (lf 3473761) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 47834326425623) (lf 118756651761676) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662138960) (lf 8560226107782356140102) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88859811084653856798556166) (lf 13087604776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 7822320299542938452008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 122060556353738) (lf 91269397528596) (lf 122060556353738) (lf 122060556353738)) (lf 69826975162455))) (node (node (node (lf 2483101701) (lf 140203706269886) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 1117024662070427760) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8265105231896812109908) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 130853024677926) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 109962437656616) (lf 135802102669479) (lf 135802102669479)) (node (lf 131956429430988) (lf 7231952413996934955016) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091627) (lf 1998964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044238822162438) (lf 3539313) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581245) (lf 112163608428616) (lf 1581245) (lf 1581245)) (node (lf 122609976533143) (lf 9076473702282449567758) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 9076770976141740277840) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322024707295297670) (lf 13423108168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 7822338316140471222316) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810637) (lf 90170020102166) (lf 1810637) (lf 1810637)) (lf 140204310421687))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 14362001424) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 9372081028500401651824) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243913) (lf 127554489745446) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 139279) (lf 3293509) (lf 139279) (lf 139279)) (node (lf 66524279136309) (lf 117659287601196) (lf 66524279136309) (lf 66524279136309)) (node (lf 46734814781461) (lf 8560181037701221892104) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368016167116) (lf 9002983986652628320312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 19193315342) (lf 3441021) (lf 19193315342) (lf 19193315342)) (node (lf 516143) (lf 123159530176596) (lf 516143) (lf 516143)) (node (lf 66526963769429) (lf 129751902421006) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389300) (lf 129756868477016) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 128105521160359) (lf 16643981379) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 9150593962542034059310) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272273) (lf 8560172038198548529174) (lf 15101272273) (lf 15101272273)) (lf 66528440295513))) (node (node (node (lf 13355835527) (lf 3408159) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 900814488306286608) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449665551) (lf 8559964864919107715080) (lf 7449665551) (lf 7449665551)) (node (lf 132506789388489) (lf 127556503011396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023080250834952) (lf 3424599) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106115288703145) (lf 138550143057966) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735783) (lf 8560226106682844512324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24741763391493) (lf 107213926793232) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575609) (lf 139654083887216) (lf 12953575609) (lf 12953575609)) (node (lf 9150593986187843240136) (lf 7969930266636251168782) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 139104664461525)) (node (node (lf 90068884478223274941366282) (lf 1144021519011135528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013063) (lf 9150593965840568942644) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 8707610890496253411364) (lf 1990891) (lf 1990891)) (lf 136905775325369)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 1117002671837872200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 9150593972437638709312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 8707908128071660404772) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3408175) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638307581975) (lf 1117010363385823248) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395921) (lf 91268592222216) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943819) (lf 127557845188696) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3162467) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 136351656640566) (lf 1564843) (lf 1564843)) (node (lf 12618104419557713788950) (lf 7674674273965792755724) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507192074449) (lf 114362497499206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96218610196615) (lf 11678277678) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 7896125290236420390952) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389402717) (lf 1212436) (lf 8389402717) (lf 8389402717)) (lf 113038991888536552793096246))) (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 1144050657881211000) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 9372026969911710318676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 101166210285606) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3522875) (lf 11610988683) (lf 11610988683)) (node (lf 135801968418967) (lf 123156577386536) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167571) (lf 101164197019656) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 8560172056890246201400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117657878806662) (lf 3211639) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980091061) (lf 131954818023496) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571222) (lf 8560027918612425900046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019665060905138) (lf 127557308317776) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 57727112241189) (lf 13691805772) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9298122878036193493036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114587351) (lf 108861718052886) (lf 17114587351) (lf 17114587351)) (lf 140204310192311))) (node (node (node (lf 4764803079) (lf 3408145) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 16912449552) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 6051171642093026263048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487820872) (lf 108863999754296) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95667109314694) (lf 3375437) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953542185) (lf 138550008840236) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327135043605) (lf 7969930263337716285448) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298226494919463764140) (lf 9076843020541638803512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1843393) (lf 3359103) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 12691900403601495457864) (lf 7305739393590442262542) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028083) (lf 135254426697816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 128104447385737) (lf 16912449603) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 7379517383576880857140) (lf 44535120437257) (lf 44535120437257)) (node (lf 827427) (lf 7969930271034297679894) (lf 827427) (lf 827427)) (lf 66528306077753))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 954862082686615568) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504262754050555918) (lf 90169080578056) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 128108474212521) (lf 135253084520516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10109185075051545919507) (lf 3211609) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 864792845495992488) (lf 109963242962996) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 114362363281476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99517413531813) (lf 109964249595920) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 6715389554328785485864) (lf 614467) (lf 614467)) (node (lf 1117015867454570696) (lf 9002947934765865107470) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9298276040563618513108)) (node (node (lf 11745452171) (lf 1144021519279570988) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 9150449851752004452406) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990819) (lf 118758262374436) (lf 1990819) (lf 1990819)) (lf 136904835801273))))) (node (node (node (node (node (lf 155655) (lf 1121531562716496056) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 1116999921649516590) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 9298167919530025418806) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 8560118002699601379364) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133315338245) (lf 3309861) (lf 40133315338245) (lf 40133315338245)) (node (lf 9002857885867424759972) (lf 954863182198259728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448785) (lf 8707601867903835865096) (lf 5436448785) (lf 5436448785)) (node (lf 9150666052579048063176) (lf 129755660517446) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161207443) (lf 3440987) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 131953475846196) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 82472767504396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983726) (lf 9076843027138708570180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641602578041397330052) (lf 136352529055760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9371729708147047514152) (lf 1728707) (lf 1728707)) (node (lf 190221686292554) (lf 9076770939857856561166) (lf 190221686292554) (lf 190221686292554)) (lf 9298276040562678857908))) (node (node (node (lf 1597579) (lf 210015244632126) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1117004868713644108) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 8265105227498765598796) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 101166210285606) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3391797) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 1144050653250650128) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192721) (lf 118756383326216) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792478797) (lf 129757942218856) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087049461892) (lf 3211625) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881991) (lf 118756651761676) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990160) (lf 129755660517446) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 127005875364007) (lf 12214255651) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305037) (lf 118757188632596) (lf 15101305037) (lf 15101305037)) (lf 140204444672231))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664227982) (lf 11677319184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 9150666042126304673878) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 8560226090190170095654) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 3473729) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 95669054717996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 8707745983091911983112) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091597) (lf 8781541992974418231352) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1810581) (lf 3449251) (lf 1810581) (lf 1810581)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 53332287348821) (lf 91268994875406) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867093) (lf 130855843250256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57728185999397) (lf 15033172035) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 9150503890549486485550) (lf 48933166964805) (lf 48933166964805)) (node (lf 193520556802136) (lf 135249997512726) (lf 193520556802136) (lf 193520556802136)) (lf 9150697582724241866934))) (node (node (node (lf 4765048839) (lf 3195157) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 954855485616750608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 78074452492296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803303) (lf 130854232637496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242388008) (lf 109962840309806) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 119311307530437) (lf 114358336749576) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523751535) (lf 134152767569976) (lf 8523751535) (lf 8523751535))) (node (node (lf 417827) (lf 3506559) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 107761669537806) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 134155988795496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8560118005452542083208) (lf 878296496611885096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852041) (lf 7527172400960118521908) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 8707836062781040951318) (lf 1990885) (lf 1990885)) (lf 113643491687329514818043960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711436585663037500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 1135007172595253302) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013001) (lf 9298276005921082507318) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 8560181053094384680996) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300038) (lf 3309863) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9002857885867424645268) (lf 1080973869248479248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7584096337) (lf 91268592222216) (lf 7584096337) (lf 7584096337)) (node (lf 9150666052579047833768) (lf 118761215164496) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46732801122323) (lf 3375457) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 65426915254343) (lf 101164465455116) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913489) (lf 134153572876356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8412526040113556504708) (lf 139651063988240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 9297978760649094119464) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827027) (lf 134149948997646) (lf 1827027) (lf 1827027)) (lf 69827109511223))) (node (node (node (lf 1089541) (lf 140204243271902) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 1008922877850550356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 8855446073854818779212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 118758396592166) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3522871) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091735) (lf 98967321215016) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 134149546344456) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722466349) (lf 1933420) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691175943) (lf 3375473) (lf 3691175943) (lf 3691175943)) (node (lf 8389107757) (lf 136352327729216) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 7305586271203111387150) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 8560262142076933308496) (lf 7986913395) (lf 7986913395))) (node (node (lf 8486322024707362447522) (lf 12886237248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980353237) (lf 7305649325995941199894) (lf 16980353237) (lf 16980353237)) (lf 136905775440055))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 13422362640) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 9372026976508780085344) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 8707836071577133973542) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973579) (lf 3178821) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 107761266884616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 8781587028970692018232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14832279693) (lf 3375485) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 138552156323916) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769431) (lf 114358739402766) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329300533) (lf 9003056061838852423768) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 92919941079177) (lf 16107724912) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321425) (lf 9002839852772854530070) (lf 15101321425) (lf 15101321425)) (lf 66528440393833))) (node (node (node (lf 13355786375) (lf 3277079) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 1144006672784883728) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449747471) (lf 82472499068936) (lf 7449747471) (lf 7449747471)) (node (lf 136904835915945) (lf 108864805060676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10035389073414974177288) (lf 3391829) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288719529) (lf 123156980039726) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704470319253) (lf 8707908112678497615880) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523735087) (lf 8560181070686570725444) (lf 8523735087) (lf 8523735087))) (node (node (lf 1466531) (lf 548880) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 139653010145376) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930389) (lf 8781541969884674048014) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641205973) (lf 135255768875116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154485291) (lf 918841537642201128) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 8265096207105371308084) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 136905775554745)))) (node (node (node (node (lf 1335429) (lf 139104597410012) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 918844288233209928) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 9371846814931498893376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 8707836070477622345764) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368171745412) (lf 3391789) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424767508519) (lf 1135019264605519888) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843418185) (lf 8560036922513145774088) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040960235) (lf 134154378182736) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3490145) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 117659958689846) (lf 1548467) (lf 1548467)) (node (lf 65426781003799) (lf 134149814779916) (lf 65426781003799) (lf 65426781003799)) (node (lf 1657386792527921232) (lf 8707800060372300988486) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88859811120682653817520134) (lf 11544059948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 9298059825442386935848) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 108861583835156) (lf 1810525) (lf 1810525)) (lf 69826975162423))) (node (node (node (lf 4630585349) (lf 1148553160883421374) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 135251071254566) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740152582155) (lf 3391803) (lf 24740152582155) (lf 24740152582155)) (node (lf 135802102669463) (lf 112161460944936) (lf 135802102669463) (lf 135802102669463)) (node (lf 131956429430984) (lf 7305739390291907379208) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057873101) (lf 2015350) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 3195253) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 116561655005256) (lf 16980123837) (lf 16980123837)) (node (lf 135804116066455) (lf 82472901722126) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 118761215164496) (lf 16577880275) (lf 16577880275))) (node (node (lf 1384489) (lf 13422362691) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 2072797) (lf 91269531746326) (lf 2072797) (lf 2072797)) (lf 135805995245751))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 15033171984) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629957) (lf 76974940848136) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 129753513033766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154255887) (lf 3162439) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 123156845821996) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610181) (lf 8707754990291166740488) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167084) (lf 9076770962947600744504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 19193643030) (lf 3473789) (lf 19193643030) (lf 19193643030)) (node (lf 8523341871) (lf 131955623329876) (lf 8523341871) (lf 8523341871)) (node (lf 66526426865737) (lf 134149948997646) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582258228) (lf 130856380121176) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 128104447402121) (lf 16644595832) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9371954891426951331886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 107762206408726) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 66528440295481))) (node (node (node (lf 11208417415) (lf 3440927) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 1080959575597105168) (lf 103916265447589) (lf 103916265447589)) (node (lf 1504262754050588742) (lf 8707538817509052563464) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 132506789388457) (lf 129755526299716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 139649654702126) (lf 136902151184565) (lf 136902151184565)) (node (lf 134704738771093) (lf 8781713103371979554824) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058031) (lf 8707800059272789360708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88255274378863047984037892) (lf 95662008287248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 138555109113976) (lf 106115624304824) (lf 106115624304824)) (node (lf 1008925627905638600) (lf 8560226076996030562318) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 139104664461493)) (node (node (lf 11745468587) (lf 900827139401121836) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 9298167918430513791028) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 136905641238745)))) (node (node (node (node (lf 1335431) (lf 1139544861982818492) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1135017070347386952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 127554355527716) (lf 15906676933) (lf 15906676933))) (node (node (lf 109962438189190) (lf 3457327) (lf 109962438189190) (lf 109962438189190)) (node (lf 65424633159703) (lf 1080987063388209168) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418129) (lf 101164197019656) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943787) (lf 129756868477016) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 3195235) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 138550679928886) (lf 1466539) (lf 1466539)) (node (lf 12618104419557713690646) (lf 101164465455116) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 132507057856721) (lf 8560262136579375169606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005338443943) (lf 13087653934) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 8855446054063609479208) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820749) (lf 108861583835156) (lf 6241820749) (lf 6241820749)) (lf 113039213253971785714155574))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 1144052854756982908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 9372081013107238862932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 3350935) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322663) (lf 131952670539816) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704933395) (lf 7305793433487435923464) (lf 5704933395) (lf 5704933395)) (node (lf 130307900154029) (lf 107764488110136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117659959222418) (lf 3252619) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548461) (lf 136352864600136) (lf 1548461) (lf 1548461)) (node (lf 9076770979996205891734) (lf 90169483231246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157))) (node (node (lf 31338833174537) (lf 14227767363) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139653010940118) (lf 114359276273686) (lf 139653010940118) (lf 139653010940118)) (lf 135805189939383))) (node (node (node (lf 1543626759) (lf 3457297) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 17046683664) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 6124958618387998687240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807751488355205487820840) (lf 114361557975096) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9597698182) (lf 3391821) (lf 9597698182) (lf 9597698182)) (node (lf 66524816023605) (lf 139649520484396) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007367613317292) (lf 127555697705016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1835200) (lf 3383707) (lf 1835200) (lf 1835200)) (node (lf 17114341567) (lf 123159664394326) (lf 17114341567) (lf 17114341567)) (node (lf 12691900407449987481672) (lf 7674674275065304383502) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905641320661) (lf 129757942218856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 128105521160329) (lf 16913031292) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 942183) (lf 8560226081394077073430) (lf 942183) (lf 942183)) (lf 66528305946681))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 1080962874132037648) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 6789140484234552836104) (lf 1712209) (lf 1712209)) (node (lf 136905372803273) (lf 1605700) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780468) (lf 112162266251316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9003002018649834406084) (lf 134149546344456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374758) (lf 8560262135479863541828) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95119098552453) (lf 112155286855696) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 7379472340983537303592) (lf 680003) (lf 680003)) (node (lf 1117015867454554312) (lf 114358739402766) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 9298276040563618513076)) (node (node (lf 15772016811) (lf 864786790463569966) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 8855401025763917086774) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1121531563521933528))))) (node (node (node (node (node (lf 286727) (lf 1121530463204868280) (lf 286727) (lf 286727)) (node (lf 11068532865973856059428) (lf 1135014320159031342) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 9371954895824997842998) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 101166076067876) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759956) (lf 1116992771199516688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 8781388844198808289288) (lf 6510223433) (lf 6510223433)) (node (lf 9150666052579048063144) (lf 134153707094086) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161436819) (lf 3490139) (lf 14161436819) (lf 14161436819)) (node (lf 499763) (lf 136351522422836) (lf 499763) (lf 499763)) (node (lf 9003002018649834291348) (lf 90169349013516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 127556503011396) (lf 1974385) (lf 1974385))) (node (node (lf 8412526040113757855906) (lf 138546787147792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 7379508369780556333096) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 118756785979406) (lf 1827037) (lf 1827037)) (lf 2023543))) (node (node (node (lf 1335443) (lf 1720444884563640382) (lf 1335443) (lf 1335443)) (node (lf 61026049810447) (lf 1117004870861127756) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 9150548943038434689100) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 107763280150566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3424565) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 1144052852273938448) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 127552476479496) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792478765) (lf 130857453863016) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 117660629778496) (lf 8389140541) (lf 8389140541)) (node (lf 122610110881943) (lf 127552744914956) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124957392) (lf 130855172161606) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 127005338427527) (lf 12215148598) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 8264961094718503436332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980386013) (lf 127553281785876) (lf 16980386013) (lf 16980386013)) (lf 140204444672215))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 12080021520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 9298239994716249522262) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 8707800042780114944038) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758734477) (lf 3506497) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 98967589650476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 8781532959386884407304) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091565) (lf 9076689898154307928120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1548429) (lf 3539321) (lf 1548429) (lf 1548429)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 48934106603593) (lf 101164599672846) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867061) (lf 134154378182736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 57727112224777) (lf 15033983072) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9298077843139431333934) (lf 57729259987013) (lf 57729259987013)) (node (lf 193520556802128) (lf 1228822) (lf 193520556802128) (lf 193520556802128)) (lf 9372063017957162926262))) (node (node (node (lf 9597689991) (lf 3277077) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 1080956277062172688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436432455) (lf 81372987424776) (lf 5436432455) (lf 5436432455)) (node (lf 132506789404873) (lf 134152767569976) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898509) (lf 3457359) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719541) (lf 112161863598126) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530389) (lf 8560262102494514708488) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574767) (lf 135252279214136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 131956428636256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904298930391) (lf 7674737325460087685134) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 135255500439656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1044936279962468488) (lf 878297596123529256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 7822320306140008218676) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 118757322850326) (lf 1876163) (lf 1876163)) (lf 13872496542763149099064)))) (node (node (node (node (lf 1106053) (lf 1711436585662906428) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 900825483422728227) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 7527172407557188288576) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 9076689887159191650340) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083120300036) (lf 3326247) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1499191) (lf 954875276826345488) (lf 1499191) (lf 1499191)) (node (lf 6510223377) (lf 6789149491433807593480) (lf 6510223377) (lf 6510223377)) (node (lf 9150666052578913616040) (lf 127557308317776) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243022085866012676) (lf 3408225) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 417835) (lf 109963377180726) (lf 417835) (lf 417835)) (node (lf 48934106488855) (lf 107761535320076) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 135253084520516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368103) (lf 11274616867) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827019) (lf 135249460641806) (lf 1827019) (lf 1827019)) (lf 66528440148023))) (node (node (node (lf 872488965) (lf 140204243271870) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1135023667417153620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 9298167931624653324364) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 127554489745446) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3178809) (lf 13624270987) (lf 13624270987)) (node (lf 135802505339063) (lf 100066832859176) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734856) (lf 135249057988616) (lf 123159329734856) (lf 123159329734856)) (node (lf 68726792233005) (lf 135255903092846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838659591) (lf 3457393) (lf 5838659591) (lf 5838659591)) (node (lf 12953559221) (lf 138551351017536) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 7969669057857863204878) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 8707836094666878156880) (lf 16577896691) (lf 16577896691))) (node (node (lf 8486285992611741450374) (lf 12885450816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9298059827641410191404) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810645) (lf 7969732112650693017622) (lf 1810645) (lf 1810645)) (lf 136905775308983))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 13690830864) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 9298276029010826690656) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 118758396592166) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973575) (lf 3195205) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 114361557975096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120958896734348) (lf 3391869) (lf 120958896734348) (lf 120958896734348)) (node (lf 516151) (lf 139651667968076) (lf 516151) (lf 516151)) (node (lf 66526426882121) (lf 118756785979406) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329169461) (lf 9076843038133824847960) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 128104447402149) (lf 16643981347) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9298122879135705120814) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 9076626829067826954262) (lf 15101305049) (lf 15101305049)) (lf 66528440393817))) (node (node (node (lf 10134610055) (lf 3326231) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 783720896249823248) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449698375) (lf 7231799291609604079624) (lf 7449698375) (lf 7449698375)) (node (lf 128108608430249) (lf 114362363281476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023080250851340) (lf 3424597) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510599237781) (lf 9003056017858387312648) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735787) (lf 108864805060676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1351717) (lf 1597456) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 136355548954736) (lf 175926223028280) (lf 175926223028280)) (node (lf 136903762026697) (lf 9076689875064563744782) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641205941) (lf 134156391448686) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3020251147) (lf 1080971124227833896) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 8265105214304626065460) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 7305658340891777351716) (lf 1892547) (lf 1892547)) (lf 136905775456473)))) (node (node (node (node (lf 1597573) (lf 139104597409980) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 954873085252239432) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 7896125303430559924288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 9076770951952484466724) (lf 15638241477) (lf 15638241477))) (node (node (lf 109960357789828) (lf 3440941) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508503) (lf 1117009263874179088) (lf 65424767508503) (lf 65424767508503)) (node (lf 44535388905489) (lf 8707610875103090622472) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726091) (lf 135253889826896) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039680132456452) (lf 3514795) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1548459) (lf 123157516910646) (lf 1548459) (lf 1548459)) (node (lf 65426780905495) (lf 135249326424076) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 8781587036667273412678) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88859811120685952352403462) (lf 13087637548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 9371846801737359360040) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321749) (lf 114359142055956) (lf 6510321749) (lf 6510321749)) (lf 69826975031351))) (node (node (node (lf 2483134469) (lf 3162371) (lf 2483134469) (lf 2483134469)) (node (lf 105015105872015) (lf 1135043456478969976) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 9298167936022699835476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 1359910) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3473723) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 116559507521576) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 7674674271766769500168) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057873069) (lf 7305793459875714990136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782145159) (lf 3277173) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 6125057700878335901710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 8707908152260916215888) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 9150539918246993887276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321431) (lf 101165136543766) (lf 15101321431) (lf 15101321431)) (lf 140204310323415))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 16107044880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 8707493781512778776584) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 134151559610406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 122891) (lf 3211591) (lf 122891) (lf 122891)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972254741) (lf 8781541966586139164680) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855504637150434525356) (lf 118759604551736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 19193643022) (lf 3506557) (lf 19193643022) (lf 19193643022)) (node (lf 1040447) (lf 136353669906516) (lf 1040447) (lf 1040447)) (node (lf 66526963769417) (lf 135249460641806) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434528969722038816768052) (lf 9076897081329353392216) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101716168319113) (lf 16912449571) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 9150666020136072118318) (lf 48933703852101) (lf 48933703852101)) (node (lf 843877) (lf 7674737329858134196246) (lf 843877) (lf 843877)) (lf 66528440164409))) (node (node (node (lf 13355901063) (lf 3473695) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1116988373152940048) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504246260973486094) (lf 82472499068936) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 136904835899593) (lf 130855037943876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 100067638165556) (lf 136901614280873) (lf 136901614280873)) (node (lf 134705007206597) (lf 9003074032256896827400) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735727) (lf 9002947964452679057476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88255274414891845003001860) (lf 107214061027344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 1117015867454570708) (lf 8707800029585975410702) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 139104664330421)) (node (node (lf 11611234443) (lf 954870334929666092) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 7379562420672666271798) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 136905641238713)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 1144024269602144328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 8855392028460266979400) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 129753378816036) (lf 15906676901) (lf 15906676901))) (node (node (lf 109962438189188) (lf 3506479) (lf 109962438189188) (lf 109962438189188)) (node (lf 93694038668630720082395158) (lf 1117015860944044048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 107761266884616) (lf 62128917192777) (lf 62128917192777)) (node (lf 1071986469458493610) (lf 134154915053656) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12147925125) (lf 3309923) (lf 12147925125) (lf 12147925125)) (node (lf 104466222563498) (lf 139650191573046) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311441748167) (lf 108861046964236) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 118760544075846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 127005875314855) (lf 12080930868) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 9150593959243499175976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369941) (lf 8707800032884510294036) (lf 8389369941) (lf 8389369941)) (lf 140204444672243))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 1144052856904466556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 8855446079352376918102) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 107763280150566) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3375425) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 136350717116456) (lf 135801968320663) (lf 135801968320663)) (node (lf 102158438002440724053245970) (lf 7674728314962298044424) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091621) (lf 7674737348549831868472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870385950048390) (lf 3277175) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 91268994875406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306159669) (lf 9003074071839315427408) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 57728185999399) (lf 14228676692) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843297) (lf 118757322850326) (lf 1843297) (lf 1843297)) (lf 9372063017957968363734))) (node (node (node (lf 2617368583) (lf 3490065) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 864783491727163408) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 78074452492296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 118759604551736) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95667109314694) (lf 3457357) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279119913) (lf 98967723868206) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762089264516544363790356) (lf 8707800026287440527368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 129754720993336) (lf 1957999) (lf 1957999))) (node (node (lf 303139) (lf 3408255) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509781) (lf 8781478919489890746382) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641320629) (lf 9076870068527682142312) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 828755251310133384) (lf 17046986878) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 9297978767246163886132) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 8707800033984021921814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 66527500640313))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 22541129293831) (lf 22541129293831)) (node (lf 103915996881045) (lf 1116991671687872528) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 7305649318299359805448) (lf 5436448841) (lf 5436448841)) (node (lf 136905372803241) (lf 114362497499206) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013707411) (lf 3342681) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424628740264) (lf 116560312827956) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8117540287063797563540) (lf 135249057988616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796782) (lf 8707836088069808390212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125905692598437) (lf 112163272884240) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8264916056523206393896) (lf 1614019) (lf 1614019)) (node (lf 761939) (lf 8560262105793049591822) (lf 761939) (lf 761939)) (lf 9298276040563618382004)) (node (node (lf 8633859947400709554314) (lf 900827139535339566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 9371909859828724056118) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 1121531563521933496))))))
set_option maxRecDepth 524288 in
private def p34275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6243fc87f211b252c42849238e06248a845c1f5047923be4a288eea1130dfc203804707491cd62fe87350b25421e2028684a10b18ec343508385ae2c72840c95d1165253e0af8fe902f10da61a383689087253c421890f0b89250e4a987e3108b21144a1507f864e20321c7c377071d23564a488d4a0fb057c0ba507b80d2025a83cca530262292283bc63b0d091cc63988592910f0b8c4438949115d41d63bb8818a0e710842cc8436a0e3126c077505fa0be1712837c5ab072a1172836c5bb0f7620c2835c82f05660912834c35301b2055a833c67d09521ca2749c3471d2541963b987610bf9418e19686af102141862e3905f86da231e48a8917118d41761ae85b91062190c19a85a710361a54828443d8b72416a21cc4390b0210f282dc35d1065416628d88f310e9415e2d8881aa0ab1234829c6e51e89414640c881b0e5e186c2fe409f82ce0114311827b03ae062a04ec09f001e0272827c04f074120f6010801b01b920ee428800d107a20ea826c69b08510efe03b83bea0971e7c418858d0e7541062e38d93904a239e7bf890c877f0e0429a8649077d21a61b18834908f185c1cf484182d20ac40e981b089ef0d8441744e989ea15da040c885021e21044344007800e015c6e3400781d6016c00380811cfd051627484f70b25020602c805b000e38a4003805b00aa352c02980eb00fe020402b805b00aa05122adc0ad0462036a0a2c0e1203a08c411b82b703320c7c559815310ee211c473847708422ad4253833302b9001e0758059000e051471543f38b5205720a2c00700b2015469f800700b2014c81683f301ba3fb4010813b0a6614d429785931c5a38bc71a87d300a60374010813b0a12001c040805900aa05146c9855b20814126129831ea08f092c161503f809e0492749c32706d90ee681988b0800f001c32680eb00fe01540298d4d1d2639bc1dc902707de0fb40708e8d0562397474787df057e06644028abe9d2703ac02a80071a9a03841c380eb00aa001c6a6864d00fe020403e8053047208dc1dc82b1057e066472e8e9715663a4c81f83f90e4d40fe746841d0fae19f455f4e939d262af41c083bf0a661b9441a8ac28773001c075805500a640fa0a5c3251ef5001e02a80530296001c1dc8d48800f01540a5864d00fe02041c08053204e0efc29a80071aad052e326838100a603847f683bf046208dc299852f0b26407415b814a87e70e041f950458982164a1dcc3eb0702409c1dc85e10bd614cc29790450b2610fc2148011074541162e8844b095d410e1f7902aa0830e047138d3f07d603747f69027077200442f085330a5e0e8c1d285ab0b2540fe80e8d4ca07b07d410c503b908224e281cc62500a20e8a81bc90b11a5156e26b80050002156a81ac8fb2067252c43f50318e5e1f120a5c14b063d40be1678aac87e714ac1f983b8a05b0fd4815c63f204d3f8626b8b34801303fc18f40078012001c00083f307ea353c6a886050c563f843e980b70cbe249441e887f119e05d41c88d39099e135c26a8d291aaa03f4432c04d050204922adc55b022323ec4a58865022123f649588fc9fdb02bc06e48719fda21c2814c3810771409e1c083baa0330e0480c502582fa00aa809d01310e1408e36f8242a04311dc80fcff310ed21364268870a03b037401081389f373e6c473501b8d2a1bf27f0c7d30c563f8280cc64d0775405e32581b0836705a40d9501581fa04e2472c8e52027257448650118242046c015500f8be61df2806c1f50485402e2d584fea0130e041df50079fde171a802c3810c9a0efa801c1690c9a06ca800c5a5094e117249ec4c10a09215e49e88569fff257447248679256219a494c93d12513ff6397877a9ff7169422e4ff98b4e0cec40d4ff79296233a7fac64d036123c64ae88f09fe7211c473489592a22252426c84d1fe324342e34fef9f2a243a7f6c95d129923d648b88f491e721144794feb866a0dd27f4c8d3121622127f3c3311f793f9635087149fc70be434188049fc300240008605071e197c7efc8cf129624927eec7470656203a7edc65702e237f27ecc6950da9256e4ad87109faf190c37e4fd583ea08fa7e9c63d0d093f460fa86cf02fe086a347c5e10f811a3634685e10d1d3f3e2f685f30df93f362f085e30df93f2e32187c092b7256c4ae892c925f211c4974fc99efe25327e3c6e510413f161658fc3863a091a7e0c16b02da0c7a7dfc34b0dca3eee7dd836a9f7b07d410f4fbb9eee20927bdc6e51ef53ee6443894911993ede00880dc9f6b01bc06e4fb3908e2174077485f9f460da2424c8c701de212442f4fb182f60cdc10c48a592a222927d7c383070a164a7d6c549097613827d5c26b1f493ea61258fa49f4f034c7c84fa583ea0cdc18f4fa39f2a23027d0c24905453e7e31083a49f3b21f4381c949110d1c0638085eb0e05038e0698f8881c3038400c80e29237259c464c3691097212c46448a19096228241cc8391236177a7cccf9910493e6e49889629f33258c44ec93111393e5e26085009f2b25444a74f9380ce03727c8c34906da3e3e0ab8f8d917e3e2e4ae88709f131b947c3c3571f0b20947c1c1571f03259443cc91710f13dfe4ae895a9efb0cdc10d4f7b869620947bcc36d1eef256c4ae88be86e312342e3436f86e20c141b74f75869205527b9c42508b5) (ReplayFast.packedGroup 6 0x232c456487b919621ea430c8cb10c1238648b8914917b245c47041f3917a07ca25fc90b097d20fe485883e91bf24c446f485d92622172453c945114d22464a88890906f254441b40fb92a203ea46ec95111b922d64ae88b491d724ac49f400d929200322efc9210bbd22e648f85de8b0b24242c248b7920a161245ac9010b0922464818584897f23ac25f431191720c42431c8b7062120de45a831083e722440f940fb90c603ea006c837001920fe41f800ca2d717cc36a51698c8a0eda8b3c0692251440e0329102851b0e0414650b582ce42d20bac60b02e941361c1904ca09f0dfc827484786fe211a2adc0710ab507fe0b581fe835f05a40d741ad82d206b2214c383085106360b3818c8317059c0c5418782ce061a0c4c167031106ae0b481aa87430dfc1d043a786fe0e9a1dec3810779095e0b68256899b0e14266418582ce06121d1c37f07450e7e1bf839ea02f01d480b45358c9214d2420c075108141b61b0906ca00701e4801503986fe40e28b2c44f0745458e18e831b0585455e0cc80e08447130429b421d843a0c5c11150db87e2409a483c5850622455c48350d380c2058487d90d321b5458602383f10135457e0369026a1db00f4876515d80da456e3229026a2b31a54369511f8c3a447a7d4c35f1f51455e48b88b8911f22f44475155884e11828a9c2a5063d454604a914f8022037a164c047080e0b228a6c6430d2a17f28a5c37f0e5e43bc37c87c8a1c706fc871501782d20afc80b4fb79f6e02528a4c1690566192c0d6510b82d2442a865c6492195451e26e9145921e23b64a888eca21f1fb488750ed86ee1814876514186f2450227cc64b05664362275c4f909d5450e0b0822903250e461bb8390832b05840ca40318062022a8a0c50f075944fe2798578a23701cc804510f8e5e1884887510b8c96442a870c213063d401603c9004a1af14c488d494b80ee438229ac38100ee14d41de47518d4a1d4248ec06121ad21be2a88b56801718bc348879b127625044a588bd123a21bc2ef800b0265221e14a8887011d435602d80f7053a145c86a9102a27b010c04d51018c2e13cc88048b392ba22cc188510d8c7e443289dc72f0f7d44e62f986fea26f010c04b43bb870218fc1fe83ba9feb05a47fa51158f36445444751358f5e0b1a899c4f50af9141e02180948a07140c2c48506919f01944675131866208621d2c37f074944be2f186fea25b18f4343512b863a08f2894c0410129449e18b823ca24b010404b512388124442435c94910d5448615a813e8bb7176c2eb82930329447e1bf804b223d23ee13e84f50f0109b613b826d063d233e31a88d9011f0584047455d919e135c4a588fb0ab943ee07b8132a1c318fc1c090e089df173c277857ca1c30fe487050e986f20a74874910311b343ec46c511f88b20e8a88ec0570115115e22b84470b25443630b910ca23714b42c951198f3e17f215ec733063d0ae615c82bd063d445e1f78688a22b22f44a0503b929624742ef41b182d206c2469d03b11a5444e31f83ef2223185c345510f89f609f43c04f57800604ca047c6371ead023634a86d680030234000808ea21b0fbc342510b856606c2884c7170c761bfa883c717203544061bf9100a11b07f418f479da11a233a3ccc79d0bba1e62882c1610c6e0a740ca5101809e4402881c1610c720652420c6411081440620283a48c6b0de431a850d0759438e14987db04be221c87150ff801e007c31084f1074943f63e187c50c8610f287dc90b111943e62c7845aa1ef190c3e490f58be61c12293c5270a46164a879c3770c1a13541c84aa18f821be42fe453f95421b94552453d8a7a163429f501980f24062878c4c10a7543be39786210bf943b626b8390a1d7188427890889f3f0dfc7cf50e98c6a145c1d648539216214a164c06901350b1e16383190591439e02087c6a1cb18543fb868aa1c7058486d50e18a560ef286fc013001e04e286ec00f0275436e31680610329436639787ed0f890ede1c083b6a1af058407b8293032a435609990d3911621b6495886ca1a3104404e428d80e60eea144c28d062a0a22867c823219b3e040aa4ff580f23fd2865c529076d432620086170d092e961938323064a2e92863c587218b0d8441841418082025400c80c8827b050400d813ca1871ea427b50c185b61dfa85fc1670092061282fc34920bd1e1616882db16191dfe58382e115f11b763c285e50efd1b6636e85e30db142f625385a508c942ee2d080b720c61abc1058955113324c444c50b9892212145a450b783da08ba85ac625031942ce15f82b503c113ae2758592a1631cbc3be42af855e0aa418f50af86fe18940c68119024600ac05e83a6a15b0d7c16050ab81fa04ea854c49101aa1ba46bc4f999f3208ba0bac15f006e08140ba50a781fa0492852c123050d428e34a86da8f8f029c06447c38f8617b43e35081862242044a6500d86b64032850c37f0b4616941d3509f92ce22ee18888cb117522ae4a288aaa13b1e3c3c58b1ea137130c39d48d791ae24d64a58934a133029c06e509782d607dc0154f57852a0652771c01d0bf91f7e3ef87db0fb23b523efcee30fbe3d5a84ac37900ca0eb2849c883126f24ac49b509184960c7a768c7d10f9e3b42847c1690c8e17f2540c703109d29ee8478a810e8a29ea847c7470e96)) (q (ReplayFast.packedGroup 6 0x6648b1d163047d4b3e30c818ca59b120c4ad451b8f16146a965c5b925930d8c41952c79eee208a962c62303114b0e32581aca583166c7ee52bf83da24aa95ec4c902114aee19a881aa573162429d52b780e206aa95ac6e725670d5c41252b18cae3aa294dc2df25354abe4978714a55b16ec82d52ab865205c416f8268a553187c0c448a1845e228423c52a78b42204284fc78d0492427c41152a58e6e48220accf8102b1408e0659022a547227c117489786520924168817104c6225c10652a18c3e061a94fc7a91061227e43c889ea53b0644115529b82e2081c1878264a533066411f52978c46187c40e529583da082a949c6af0b42204a948c3411035229e2d09062912f229c44b528f8dee430a946c67f03d1137e08584dea517108421d451b8976152428d52898ed62062943c61b0119256e1a5895aa50b068c85646b78d861adc2fe52838696496a940c34b104549fe3288720a4fb0cac3a7880ea4c3169c19f85b906c2206c41888330d764982924c33f249149ee1ab925ca4f3092c14348ef8b1e118226ec8ef083e13741c3845ca4ef18741d252758f0e049c16352739f4620424adc6e512b549c62c88460a4df0cfc2d38818886b108421a526d831e0a82935c34f02621e3c0ac82a324d322ac43a52498b4e4922933c6210745499632381aca4c71bdc1b1823f00e2090a930c64320a1497e0dc8e2e928f212c4a3525d8dca209292dc78b1045496610c92578c3e062a92ac6570e29494e3508810a4a305ec142524f898214e2926c42108f1492e038802aa4931b1c40d524792ae23842e0524584fa1b724adc95b1049490e80f8478a48315342e44f8386ae3e0c411523f8c861efa91ec649076d48ee3768824a47304c41d5902102b131163c68797188948de4128f9b08f148d61459233863a086a918c4c109f948be18d821aa273167c3a2880ea1fb43f43219138a45b23bc26e522b86b6090a914c7971045489e1a8878d104548967e6863b0d11488e32081ac9143228447448f591ea259245ec8bd12ad48863118186a43f254c42287e6a43b10a42c95073809e41ca90dc04d0309486609387870589485e0cc823ca42b18640c3521380ee40a2838c0b701a2055c838921190ba21da907c0d9148948360228188a1db0ff487651178c2e445a1dcd1d704ba0ee2905c6390325482607f8256a40f001c18f514180e24502902c4f510c9480e037813a800300040455201845e227443151ff8b7220c28fec07322b536c60388db0a3f717b489c51f9809206228fbc6192109478631291e0a1931c6c86441d9809a07628fac31f23e71ccc12b51b18c4a01448d851f180ea0ac40d851ef809a188c140818aa3db12045b351eb80960e828f4c5332011479e3128051074d4796055904ca3c7095c2f2818a800f1a740ff4001800e00028f0c0510749477e292851f0b25247e21f8592822b04540bb44018c2e100448f514b809e452a48fc04b123d46ce0e791b2a39f185c8e741d983b218648eec2790315410e03c9042a3af09748eb51db80ee40aa8ecc611071d474631f91d0a3af183c0bb51d5884a1a7a8cec24b05890ee61dc82e2822b467408a51d38ff6102c34651d187ea0a328e7c3ef07454736206809ca3971a2c31d8724a39301841498194a38f188c0c551c584960d7c16251c38b0e14ea8e0c5e1204d46fe022809aa37b17840c451bb8c320622172c3b905c946e60da809ca36f011410e51b58c2241f47f48390a367190430c91b1836206bc0c58fa9031146be312818aa35b0c6c10f51ab8c4a06221ddc06d077546a60228184a34f01b481551a5a06605da8d1c06d07fa02628d0c0450129467e0338096a33b219c4414a9f80420492316c3f7012d119631681c1032500c602c81c10061117e22f858b08c92a6e54d8a9f0a8a2a5a8cdc6c90e45450611c8647036536c611c8aa09b5f36bc2878db080c7018c8a051998eb617f28cbc72d21e61e6c47588d0919724342e2469984261a64465519586b20dd28c9c5c523232244487518f83fa17f28c6c5110f35462e27d83a69fbf17ac3694dad8d3a232e05481fe8cc319846d6465b91963f7c32d518996de15345af505d8c8641728c3cfcd2109461631d86130e2e1a1a8c1c6130d0d46061f9814ea2ff184c896517d8c2a18f43f48686a2f70d8418f517980d202528bbc5a7102945d603490aaa2e71914804455d8aba232a8b8c545157145be2a68a52823b0474084516d808e459630b83a29c2f18f43f8868a9b63145c70b4daf9b5e14346d8513b83aa01ac04c4ed18c7a1fa489d4e0f84a20422331ced11bed198628785111c1d175e33185d70cc1452e27d8f9ea1df01b481450ed80da2542874c42701613f161af8fc4a1830c7416550bb907e2232857c54d166d421e32283bc91b323648815077900e1cbc40250738c3a0e8a835c6790fde1fd439d85fca0bb3f3c3df501d9f9a41da768cdfd037e37aa550c647035d257632683bc92a318fc1de49498c862a824a2c643229524fe0b390ae92630d84835492b865a42ea490c06f2039247e1bf91648bb701842ed491786fe43ba47dc7f911f5245603290e892170d9486049098f9a3b42482d05d0879240e24090729203185c843417982be05e20bbc15f02ed0e4e1bb8392832f05840cb43ad86f20eb20c9c1610325232e1ee90ec915b) (q (ReplayFast.packedGroup 6 0x1abc9e8458589761612a1cc695043550de19b831d04e20862a1ac0e11ab150ce2d58faea25f17848975431872e4f9aa17c31d062e463aa16c13116b950ae18e8317050950a62cf8810a84f093c39d5425850a0a1ca11c04d0311508600b8094976b1aac5da504b849e1d7c82543ff88c60ffc230541fa7ce50241d3541d849a00aaa0dc76f0ffd506619b8fa51f82093c2fe54178b560e549dc84fca82b064469f5413a0d20d4c951541191ba216aa07c5b3029d50360919316a8174d4c14553d38f724f4aa04d3e7001e011c804841aa80f08fc9fc8242a80b012c20e518f9f82463c18f5403869250060699210a7ff01248dd53fd81a635629fdc07122154fe603881b0a7ef19f439353f5849e0c7a313c0d102ad0546098815087370e6c3bc8626a7e717942f087c4a7e345e416553ef812a105a9f6c04b074d4fae22984b2a7d3064471b53e7883a104c0369008a7cb01ac0d553e381ce34627d5c1f5066e3eac10c53e1818e30b29efc39508b54f760698156a76f16ac9db53db866e086c9ecc26b063d4f5e091814ea7ab1bec2fe53d38f6617f29e8c0b72517121494553cf8d5e4eba9e6c1f923a94f2e0a18462a7930d1442f53c7867a031c10f53c58df247529e1c33d018e3ef29e0c6f70e4124ae19388a71256256418693bf90960db29dec13102a94eee19b817b26fe0a2a9dcc59108b54ede19b8123018e053a953c6a9254d4ed60ce81e0a76715bc09183950a054ec62fe87a3034a0b0a3d6c24b24a11e8e3d187ad0bf94ebe05b820aa75b05ec0f453ab866e060c9cec1f504354e3e37886f50bf948e61a79238a0e30d4c83853818b5e4e727f0c3df1fc115761ee855c927f013c49f533d8ee24cf297cc62125f14d3e2d7938ea67f190499f531189024c42928c33724a100c61f48030a36b00fc8da50af8aae42ba25fc37d097d07ce0b181f2a4530d44914532586764e02949c06d269d476601f91d8a4170194905527d8c464c928f4c59f24f9445e31f9116a19719148f44ed3865a4a4a3efc38121951f563ef87cd0faa1f4c769536d8c3e4db29b2c27326c9462e310918aa35701448d552e18b6a4b828b6c40922d9257603c895ca16b014485a514d86ba416c8a68830a74f0d5c7c58f7f274d4ea693d88e706e14e9e9cc81550f0e049c29d53a586c61bec0ce8fd4a747166424c85c6a74340e488f8218a73f019c0f1539da6a6187c0c581218242053a99ec24b02464cf29cdc95910963a4a9ccc35710454e5e0cc90aca18b16e486253958b4a12ac2ea5393864a0d9a97cc39f0b664be29c8cf8b1efe055414b8822a71f048c3b88500a71b067437a8fd4a0b341640aa538b85aa0dba908c157242203c29c4c5c72082243436f8f8b201a032c0ab53878b8a4e164738822a42f0d7c90b4585884216742c25383918e171a9c0c76b102d4dfe18e831502f6086a925c23f0486029c9255233866e48cc142537d866e0bdc0bd923324a14dee1939138a6f30d745904d2f8a1a34ba9bbc04f09d649da9bac6d120ad4dce2df815ca6e30d8c37b882ea6df20c441683430dbe490c0ab51198f4a4462148c30f068a0d9c115c29104554db602482170319115622284550b254dae30d9338a6d30d8c0705367a042054a9b2c0ff23e5119602c8464a69f0fdc9a7518b809e462a8d3c409234d4d8e31e87ef0d154d8662f8d51038234fa9afcd391a7e06e462f535d8d2a191437e535b801e409a9acd0ff204d0e3e308803f071d41f601f861120f93b8e00f8ee2871f0e3c7f4907ca6af08940c95007a00e20429aacfef10214d4e024861f042e0622896c7f122594d4632186fe822b183c13081149f3b3e7483e534f808202629a6cf8d06d54d2e44c88c4a693184c344534781a22baa99ac61d008e100c99a51098d2a44229a2c75b0e754d0e0e78686a6831d6c40c500fa01e1b5299fc7f703a61a1a99ec2eb050d4c560269314a67717cc36d4001805e000202dc05b07594ce634a908ea66f0dfc1c084188cbf18ac3e9865ea66b11341d1532f8daa4cbc40c53338ed22062998c94f071d4cbe30a87f50d094cb62cd92f2a1f7015c87d532b86920daa994c3f107de078a83ac5ad067641d2993c64d00f246c2992c27b030d4c8e0cd819d20114c8635a86c10bf94c7e30e861b09f94c761a085b525c2206c3ad930e918722ac461531b8d36164a98cc4a90d8a16c42608561072a4bec27e8f7320c94c5e260856109fd4c5614092dea6270dfc1c1845aa6231664945530f8d7e1acc2fe530d8ec61dd42fe530ba44e239c2e24f9983da03547cc53098bda17843c05307883a105431f90089f330d543768f98a60b034c247815720261722981c5c9260303bc97fc86112314bf604380f2a5f7199c1d78412a5f318848a583a525ef030c0a752f58b22163c29d52f382ae083680985c4841308341848208a5e312d422f52ef9de633741e48f12811b1c6404652ed9cb2397c1ef8c9ca5d70f0c1ed8cb4a5d30f6c1ec8cf2a5cf3bec66683e71e0d4b962d7876925c14b8e0cc8240a5c30d0440c52959efe49ea8f2d1e50b2505661ab8158a52316d49484e1b864a4a526f9cc851c3607046f952df8c46063296ec363248f1e9c122c5bb10610906122831b0481418e2cc924720c54b6e362845aa5b34b3c0ef52d7897622d296ac199058d4b4e37b92c8a5a3) (ReplayFast.packedGroup 6 0x554c58b8abb16ce548c355865709224abc43b5553a7d21bdc82d85bb2aa304f458b8b5d0262371aaa7c1fb1f25553636f80cb0481552ea9e82f5162e2db4aa08b688be717cc2f587c4aa9315842609547872a402a610c48b184122f645e8ed2aa8b4b2441785bb2a87192c3e255418f1a54fe0698f82aa7b54c40ae553b82d605a411f528583464a140378240aa733e2ca9155378b7620d2a89c33927ae048ca89429fa4d20a7aa9ac243047e01c484c553380ce42629d8c19d04811dbe3cb88268ebf092c3b7875f276153be1ad94ee846308c48565531865e52649f4552f89821584a96c5ab072a13f2a95c0d3092254a67d99522aa4f17ac36a55259efe50641a78f8b1efe055ca8f80cb116607ac1215523869e4f72a90c5ab29ed547e1a8939905320552a60c243047a191c0d8504586764a22688c5ab2089001e05680069a03530468080e501d23442a85c6510e29512e2d98339289553f62839129029d4fa6a7e8aed2a1605741738b172a1605741b982f305ce52a49f48abaaa3b130428285010ac2447aa8dc4c90b255466192836ca14b1ddc85255178d06025aa8ac771214954263b885af2a11544ea8991f9050548661ab8f8b1efe486294fc361253d544e1418623050d54461aa80d50dda121421088a0aa1f541c313550baa160572600d4e9180154360f694e8aa170ce4a2494fca54703449515509824653da951d2a30c4d541e43c8310aa0b0a1430f9424aa070cb489c550192ca209aa7fc1e103d201ac0d94d539aa6081469c54fd95da1bc456a8f9916d953ee2d886c5103953e61a5836ca9ef158c7cb54f580ce02523edc7db1b1153ce33e8806a9e30cbca2454ef865e0dd2a76c5ab08b553ae32a8714a9d31ba4a0954e786a63e2c0ab54e58c961f0241dc83b0115538e33f8728845721cc43b8837113a08aa64ac1c51c5d323e62f8d47038634e263ccc8f18f2071464a46b58dde1ad2a70c58709fd537e1aa8f8b0c4d52ee31d94ba81df121406a80eea9bb1e3c92fc4bb20b131ee63d8dfd24be329a6f5c279029d31ee63d81c1038e37aaa6dc6670e455366033806b0479535e0d8823ca9ab0cdc1408217029d5286179837502f60bcc19b831906365282a64c6c7245f48bc1ba50e1866e16d4970929104fa09bc870814ea98f32c471b94c58372380aa61c33704d6531a63dcc7b03763232a56c6c72521528e1d391e700960862a4cc35b06e9524e2f785f50df951261ae8374a84f0cdc3ba86cd102d433e3208686a19b1e1c09390ce8de31bc4866835b02b9506636f92b2a56f1e2c7c150cda9322ca437883730de20c6c18c8337219a1bc41ac9419031e06b495b93e50c820d64a248abaa8331bc418d8319066e4334378835929914f8626387a10ebe509a866c17b29413eae1ab90cd25651bc6a5694c503ea1bc4a61949327c2191c0d3900d21323eaa9f0c2f305ce07d419b81b1280e007ca5184b329a250640c1821927c23a62a68c69527b5533e5b680e316cd1bc6a6281f51faa08f4a6194d127561bd437894cf1dc6037401294a2a9a35344a6254d3878e333aa68c1f5292612cc85c8e989f0b0d5c7c254cf8bf2528aa66c24b05815316a4c94c5299a2ca417982e7256e4ff2a66d499299a2ca29ddc14327755336a6282e705e65322a65c1911919532655d8aed27d22c5aa63c211063d51eea3d8cb0a98b526459494c3866e0dd2680cc5f1a0203ac6a6544981a65122a60cc5f18aa039c651544998be51240e48d50a97f01a409c54bda10a1a1ca5dc63d106952e63738b66a96f1a1c842863d105d52d62668592a9670d5c9148131219952c61a9949aa95f0d5492d427184e20c7a71dce3b1936070c6fa411f866e060408f8282a2a3019c8a854ada9322ca2a55c04104313e160fa823d1faa032c36f8f84a9534994961882ea94f090c11e8647294b01ac0d854a3a7561bc437a9418a9430a0ca4fc1431f6152766898ca501ca353aa4dc6e70c4e3e04959549986ca0572a4bd3bf12b1525626a8ebca9270cdca0780c704f20862a48d0df22f14eae36193aaa91f030410c548d818e51daa45c36d117e3dfc91d53d78b5e4f5a0d5d2c3200606ac03a853ca913424c3ab5487864e203aa42c7bb1069520e3b592e0a903226443b52a38dce4a8aa3fc787273151f63639324a8f734640728d588d6b1ad48ea54798c861f22a3bc17b043930be3568c2ea8eb1b2410e54559c360c9444a9454a8e71244a3853e1892212149f05471a7ba034c7d9546fa1ce079a97ec49725f951b60688d58a8d73ebc8285469892203baa33c6c520ad51961a493dc822f3fd429e4113822e000c0895219a73248640aa54638b12164423154618cfe1c82a0ec16d2839517e0fa83630dee4dc4a03864b1fa9515e1a59456a0474acc811815691df161c477545d86320a0aa2dc1f9063d516619b81830ede0a12a2bc94d12b223269c888c8a81f031ca07545591820db2a29c71904353ece7d98876a8a3122ca27c3ab08ed513633f817b03c150ee45388bd917a50eaa25c11f25ed51266a392b71c49511e068835302ad5116254919aa887003c3e354418a021cf440751e58292031c8f2541b80ea06ba847c119023e00aa825c361049619f482590c30f52506c83686ef0de60b0c1628ee3211e00a409d543f9f1a0db2a1ec73d214b0ce4852543b8b42)))) (q (q (ReplayFast.packedGroup 6 0x133c2d994cf06660d747e085bb0f62130482d8a2d0b2625241ce84fd229a1584610514d800e3fb418f801b2c592fd660083332b46533c1ae837505e616cc3978bf52ade188c2dd84c120b6164c2138d5922824e7c06e4fd98c263f6261bcfaf229911961938f908063119454080308c47188c3be4bf58e5e1df42f090d897432e8461b8bf497431d1c5d056438ab60ae2b20cd871ac61f746c6563f85da0bcc12b514f80ce453c04b4c01a99e30040ae53fd8c3e0632903c0e127f9312e3368804984312d46108d4c985b143c6a54c018666306a5e1d0b5031a187c22d4ba7974e2f0c0f68c0117852efe0108251240d1b665da86d9185a55842598c4b177e1abc748548f82fa523a900c24903da4802b17c70f1d312ed636c8bb50966558474850e39b423d1c72590e31e750aee15d962e9f6f019c7db563d896a308474c563b8022003c06e56398316006c2f28256ac6f16ec41947359f5e1cd2818c5870b7640c440c56358d9a1d9c40b56338b764b22b18c35d066a52dc30a8613102d0a8e1a782d104920a8ab17c1032c5b1cdc12b562b849258a61a782a2abfb0354afe5627867a503ab12c1c11c6d04862d7833d01820482b11c331266558860a791ef0431587e0dd8cdc8edf0d443b7462786aa189ab0ed01f17a955f61af957caabb488495090bf216a486caae4bed84ca0c3ca984ba18e8a2fb25cfc1711c052e765ce8b9f17421d1c3558eb3201e3ab2b0dd2212542205ab0cc5070086006c0925617866a4ccab0ac3351899584e1148e36ac230bf473541ef8646099a05ac1ef016a082a617c04d04312f0614e8154976b2ed46178bc0ac1f0c9c408560d8f42131c29b560b8f421eac35b560983da5442b03c32b213d301e1a78357180d58160f68329106d580e36493c6ac03103489b55ff81a24842afec6ed17a9204e1958812abf717b487a55f980364262afbc3412b4557d643988a504cd2a7e0088a9ea6670d6499955578b7a164a936c0cb24d943361af819906ae4e5c86682c2976b555c3548bb4aaaf555c5df5375867e4dd2af9c73327a957c60e58218918709241a2957511860a82062c17d01894d0619f9340abdf0b3c9a655ed9f1a55d2af5c33f063d57862d584632bc21182af4c2190d2a187c36955e78046007406d55e58042006c06f55bf8f4e56faaf1d31b26a157861ca84b4ab6b16ac2c984470a0930de3a58c36ab671ccc3be543382fe1b3c10e4a2da86628b2062c0c50431306e1ae95a897f31ce4264825697c72fe45f195b517b92fe65fc95b52b652fe660d82d317f1577e0858262abbb094c16155db83320d7c7c255d9843254cc0f155d7833257561af8fd49f770d2c7dd55d389961ceaae8ccb11a3203ac74c5517aa2e077aae7c255063d57362fc802904ad572e7c58f7f2045572619195bcab8f1a0439055c586564a9aae1c16702d20782999c2ef06e931362d6933297ab1084242847897a32f446268bd4ab8305f4062821ca9730cc4ad14bd1a9721b945e855bf8ac643c2ac0d581117d56f61a595bb85ba0daaadcc6c5102956de45f8f7f24b5427e3c6909eab6b0b3c16b8bf2a1770de485d55b385ba300a424c84906dd569e2d895a6ab6312a4ad7c6810e5149b609387870dbe3f1284fc35105a609249cc8f83213e258406581eb115649b411e55ad8d424aeaad5c35b2b530be41ba55a78d9656963b38814a90b0d84a4251998b62415c40c86b90d964662ad1c35925470bb41ba474986a64a8a39fc73f0e92177a626c6e9189956863748478ab3f0c54162559d8ed2205285dc0652176482aacdc35f03320bb4acd887912ca4e6495987870dbe458aacdc2ed06ae355c0aa95998196049cacad595242d565e36f8720ab2b0c749cb5593898a130c12b4007846a001a807c61b201d564610c957f8c3e55fa15bc2b70479563e0fa8fbd2b1b086cac5c0492b1318640c5558784a656163ae909aab073ecc9ee55819f16355aabfc045031555f67c58f7f24320c74811557b8c320872abcd5470b2241ba91dc355247555de25a8e128edb1db43ae93d4aaeb0d141b5502386ae408a9dec34f277955ce4a68fdca35f01448d75269810e4842151c131054649a40aa557182e2381aab7c6150ef955b6009801b01291d663b685fc8eab087c10d8049238d17663ac85d90ea9346e68d8cb701ca3572ab5c34b24b954c61928206a7ab1be49ea46f18de20572957c89504151bc6957833b0de254c417385b525c209f40a780b316ce54ac58b5569a13201cc0338416aacf0a1c0268284aacb1c2c7325563908a21d2ab0c491090a30b2aafc019001e0322a21c35702a94fa619d87770b5a20729c8c3572721355e1ab81568de34fa41ad92af06761bc4a3383751aae1bdc9b8905b0b6a4b842dd827d04de13e40a7831f048207eca2180dc9aaf4fa41ad92af06760dd417a82f305ce4abc19d8fc128ce4fa437885b525224b8435f86b30ec609f4137814f063e07ec0648017001e4c349c78b6d255e0cec2da92e104fa053c9f4909916d209047fa864b162e1e346ab555d8b56118c2c8850498431244610555b96d22d4c2aa8b38aab317b434355578d5e30b2aaac1fb017a43a2a9ec613296d4abea9e92af05ce0572aa9c46b1d154abe957815caa970c9c7bd4d579d12355c2398eaea55f2daca9e954b05ea0bcc3788ad516d2) (ReplayFast.packedGroup 6 0x3dac76f8e1f1e12097401f82e523ad5afe7a984d51e11424e84985d8ad7b19e43f486132d6e2b02b5dc5a521f21752b5cce11078a3822b5bc335102d5ad62d4814e9f2f168c2af8f96ab0356041b756b3864e0d2c2e3890d121e24647bf8f9510964a04407836b0f0e1cf416688028fa3521c3e8836a9287250ca4356b1864e1aac93995188e231c444978912ad5f1b1460256ad866a519ab55c363105d5aa631f83b6ad4f172446395bcad4b239c2e456a38d724752b50c6cb0ee62072b4fc35724b556ee19195baad3b0364921569b8a9a1712a74c0d929d114763c5851caceb59d41f083d51cd95a660c28187001e17840d8569790960dba825c2eb2095513617b944ca7671dc49d95635867e58d20a8c34f02a14f160fe93c4a67b0ce499e533f8c2a4cfaae9c2552ba5432e03b90caaa7700cc709538986ae4e22925d53b24954a6e194929aa32f1f3c8cb506b8cda41aa803c59b200d364e6c985c4ad2b2adc2a88ab2ad2733041ec8ce690df155c4375691865a203ab47c31305895a36a2b88a6ad17328c0dc8e2aacbf185cb2f56899cde328c1e48e7ead0f18841d3528781a24a1ab42c0750c9d5a0e03a90aaad03462ca15567f9c0a171ab3ec357208159ee5bb855716813e3e22c8f8ea40f481c5265655acaa2932b3cc55109262d0a722c1c7037239125ccc5990b2e2e62b3bccb3078e32d2b3ace7307923a0ab39cebb07923b0ab2dd6591982596c6735671994e327c1e38ca0acdf533c4b25385a70a171ab36c31906260a12b35c34b20c159a60108013019159760b3965caccf16d440e56658ade106ab31c34b20814f5e19c93d6abe757cc526411d898a0472b30c3e11de1597e02583a4acb3596477e83c91e3959760b5821aacb70f1c668565987aa0f8477556579cbe32940e18dfa945f166c2cb8a2ea9f30c9ca7c56558aa22942903c54b14a52a3e2cc8597151d298e531920714c1594e03881e6aca3328c0de8e2a95074c2c541564f89361284599564d8c2a1864142564b8c2e0e92b24cb250a8a2c9ab23c34b28d559165ac854516c558f619d930d103952d66fd8e2d03723292126c24d29694cee2f2933aa96b093ca5a55f986725074143828502ce423a22dc5b308b54fb60b393ecabe7155c52c55d984960d84160411d849a04725c0c3531701573630f920cab3b04f4084556f86920db254ac59b0b322a52ab0d1ab09fe0a0427e54eb8022003c06d516fa2de29629f6c16903bd4f667888f2d07aa336a91ac337246945ee30e839e9f1f18749f64e3986c21eccaee4e05a0260552106c20d02a937c61a48f8e96a353ac2a6855316a109d613a93d89bdb092c8bd4c83955e2afc16b8ab098f3320c6f88ded0376071c63c4df1990607240df8c789bdb31f40e08dec9907320c6f881b7038631e26f8ce39037232e2641ce051be206f46414a638942124c53155519566155c55f553d8c421deaa75cb610a8a2d5a000c853000138bea758e251c5e072464654eba9d6329c0df8c9ca9d707040de8e609863166c2cc8c30a99f23842e354978bda17843bd546b864e525ca43485fa6f60c9c42f542d8aa62adaa07c349273f171c8098156a5474d340ab528786a64bca903c49b1721308e2cd85990b2e308a8a6cad90a9a2b4a857c34925e540c68578b610a962cf2811ca5905ae2922807c5f90bde1f123aecf7f1f1607d41af90228eb31d743ac4c37892a53aa48dc34b1236496a610c5f90bce1e02602c5ad2b3930060c88db497834b849439290976b186c36b4b9da3564a8485f845e913716b48328818845b1b9c12483512c0a07b44af88731136209c5e0822c97130924b024a2d82ba188e3788a2d1802533c1ae862305fe491caa84b7f863e0a9411e4a2d81a63564a67835d0c4630041778b67145a54f45b492b1157528b619994cf06ba188c8368c0105de481c51681f52b1e3ef418f875504364f1c060814302920aa40c586252ac212cc41895690b1a15ec282955b1e6928b69488333299e0d743118c0105de2d9c9038bb516fe08e411a831f055228b44184b7f8c464a44a678c0105de2d9c5da833309ee416c1598a2d945a003c0338185298e188c5c48b9d16fd3006a67835d06660dd2516c83d0b1e161c06e90990022053caf081248db30ccc951462382ba533c199835d06ea568c7e082f3145a20bc41885bb027a034c31192e12522186c5ee8d2b01c208d436c831e97bb50b458b46d9ab9a57ca311c3332b46533c1ae8375145a20c42dd813d105e0bcc6008d5901c2450411a831f0db2188c5ee8b688c471cccab786232bb11b66a67835d066628b44188c012b460dd42dd8d5901c220bc11a831f228204f42c782f3036a1b646028b691d6a58f46e38eb31c6e0f043e687cf122a3aa474583f91d45301636e900f23e657e4af04a2d8666533c1ae837505e6568c51680d3299e0d74199943503ea0c7cb168021003603fc06e940f2ac22fd62598d4c974f16d4a354a2d8666533c1ae837505e63f04ad18c01145a16d497092910e5e186c61b88290b7640c427c863d17ea034c5d34bf5848208fc0fd80dd001e019c96f81e2974f04f40708ba7285a34aa516d4cf06ba0ccc1ba82f318022da451686dd17423aca516c0d318020cccad194cf06ba0dd41798b69240e1b645fa8a2d027a2f767598dc7285a2f743a38c04945b)) (q (ReplayFast.packedGroup 6 0x1fc42ff86770c32185c33c86230d4600e43098197199a06c61e983df1c123c3475e87cb006609740bb83b910fa220c1478703126e1d4c2ee8eef0a6a3fd471f91c91ba9065e0cb8cf907be3c220cbc7cb032e0f4c1ef8ebd1dde3c347048535006637541dc828f05263fd471f41978d561aa46458cfd199a135483e803f1fd100e635186790c2e186433b87f10c7a1fbc17280392d9a595c1ef83c52dba322c3d781b71c76336403c81b080731fbc01c8ea282e718c441c40398c2e39f40b986230bb21aac35482e50d4619e430b86190cee17fc3f887e90c7a1fbc1eb83c52d96234c3d794a52da25b4c6fa853500da4a4c8e8915b153a342469e8db300c2388401c8293045218cc1c98fb9032d234e1e285ff21da335c4a78f288bb31a8c33c86170c2618643f8863d1e12387c1e2806b03623c943d790ec85cb321c351417382e6283c1728b2e82e7283c0b98adb0d4619e430b86130c321fc43f7821d11a617649768e591cbe4a4c1e28e5a8bb3184c3f486190fe248cc0b98a0f0d46185c2ff87ef0f960b6c16a8bdf0f5e2fc47018eb31cfa3a8c0e184d5078a23442a58cb10bb2220a469ce7d1d460f5c74c48d1807e05e22ecc8fd126e15642ec850921da3ca20b9c6191422380c35186230cf2185c30986190cee17fc3f887e90fde1f2c0b98e9d1cea398c6ff83c5036e32a47428e312d8e43b20b9c17302e21ab41028b8b11a2234c73e83d71d45234e74a88d31cdd2e2e97681c3193e32b4469c39311a61762468cb8f07262e2c4688e9f126e17625c7ce591a1e06dc020913b1c4d2e2e1e2839311a224dc2ec8e87252634525bec06d20592a767048e2309aa3862508c6170fd21fbc7518eb309aa39f2507c61325211b8e16d95708d470b9430986770d461b8c9488c128dc71a8c31186790c2e184c33b87e90fde1b8c5ca8c052c6a569c5c98b7d141e2e42371c7ef0fd21fc433b86130c2e188c3518a110dc62fa460296352b4e2f9c5d18be5141f1ab454e46e3a64a2cfa351c62305ca19e430b86130ce2186433b85ff0fe21fa431e87ef2d6e1a8c3718a0f170e4b1c16a8bda941f1b8c3f7863d0fd21fc433b86190ce2184c30b867905ca188cb5b86a3141e2e2c1678ebd1dbe381c35486ab071d283e31187ef0c7a1fa43f886770c3219c430986170cf20b94b5b8a110d451b8e31187ef0c7a1fa43f886770c3219c430986170cf20b94b5b86a30f0e1ea43718a0f172e284616d8e6a941f1fbc31e87e90fe219dc30c86710c26185c33c82e50c465adc3518787198d1b8e6638bea8d472f845c787a90bc617fc3518c151f9a1b94710825d1edd1a8e60a8a11141e3af47728edf1c0e1d0c35486a323b2233441c86e30dfa3b825c7cb8f17c22fdc1688ed71dbe525435486ab1822303c5d496d70b565b260638462ad6f2c8412c85ff258e4cc4587824b06720a12998c2d515654b1e75e8edf1c0e1aa4355803f2661331e1a592c729f1188e338867716761fc433b86190ce2185c33c8623013a5b3455e4c1f9e3e14d47fa8de70526393a311c6790ce25af41e28abd0ce20b9460f8b2b05aa2c643f487f10cee186466387af04960a143118e8a983f321c3f487f10c2e1fbc33b86711dae5adc60f9495a92a3b92643c7f10cee185c3f78c86ad6f331c3f487f10c32048c1444cc78ce22c1433b8671198e2ceab37d66f2501331e33882e516561fbc3f886770c2e331c16d8c879dae18f46438ebc99af185c30c8e191c125ae41ef90ed1915331e33c86711579321e1e283df1976457c764462386260c5429a895d05810b9630986710fd25adc3118b7105ca1fa430986232d6e296a172c7ef0fd219dc309867905ca188cb6a8087190e5b2264cce43078a38fa643c7f10cee186433886170cf20b943f486130c465b5404396d92d6e02747e68cbb190e1b945bc4c87998e321c1e281b719ae406464c56d98f4e027491e96d9193d5b56b5b8b3e9cab171c47393988c471fbc3f487f10cee186430b867905ca188c04e96572d9a135467e8e2303863b92311ce5505ca185c33886190cee1fc43f487ef2daa188ab66d6cd1999188eb2b862316a95b76b6e8c8b036e32eab6ece3b199a2574b6cc3c519b1188eb6c8b3b16be152c0ad8622adb70d5c9ee56d9898213f42d185ab0c4612dc2498b3b14ae021c67256d78b22162c27e56bf8b6e493a7b5c5a309fa30762c685d489273074546849315213076250849b18392a76b5f8f6a8c47188c54e56d58cf219dc04e56c9813a33aa6ffc1c31bfd395617286790c26186433b87f11caa5b2404e8cf8ada700fc0db96d31cae221426a922fa06e0e4a72ac7f11caa1fa42ff86770c32184c30b867905ca48bcb5e56d382f206dc12e8e56ada35ae472181b71d915b3e2d584fca45f1aac215809d245e5b3c52186ab010e33346458cbb19fa253e01f84d504ba253ab67c6ab15995b3670481c31d79395630986190fe2395435586a9245e2b3ab65ce131df63d1cb65803f09aa253e4a783929517127c2528a8aad97384c7a3825d1d9d39563098eac9c3f3b7c70f81b71ca95b2670f81c31dbd5b1e3d78ff4ad7b1fbc75142e586ca19e430b86130ce218643f887e90f965af4b638abd05ca1aac55456c7ad8a5b0eb618abcad8b0cc4a2456c39482038c561522f866248bab60c31b06e93fa67f4839285cb) (q (ReplayFast.packedGroup 6 0x500e72b85f50bce0e0c1bf85a52086117406386d4a627034c6bc52ed86fe0e049638e5708254b1e2ed89b6a52716dc29b506187023d148308f269427284ca01898ca5133f249bd52338f06201a917c6a9147e1084372835701a648da70fce1f1d0147762db8538a1170d6c84551c98b4e16dc2ea51bf896212d42d28e58a34f007c01280dc8bb7005c1e0801f012e176a8a9d65907a60fa41ef8eeca27716ec2c950ed878a0f4466145db86fe0e042ed50bb87ba334a84ac98313121aac4b95093869e59fa830ca1f08d611a47c350438b4a4c4a7f4c5cd0b253ee61f094d29eaf0cc460d4165803e005c04b416382c6059441b48b186a622c2772c32f16f93b862e585cf1f5d3b7e1c0801f002e0dfc256841508261a0404a4ea18dca3cf24dfc553137d395e2e88e569d3f0d2c1b54e9d890626ea4eac9d50a9a270a72fc481137539662dc8fae9caf17347d74e3b8b2253b2711c4db0725388602094049c3f3a8428b8dbe8cb718ac1ee86050fa6196a155c2ab22a5381e2f085eb0dad37d607280889b671304a70924e9a1359d4b384cd7865a1aac2cd8810993313fc9338500990f3a3c0e28e5c983f16e425a4391807e0e4260ac5a717b5235e032872d0c6a235c3ab4b958ac2479a5c9c6470e09097e12f8afe88df11bc45a4b87972a2e4c3a78b86982701348ee4c1193121aa44bf4c0f82c242ea358c6910e121ac25fbc06d237d2cce59f8b330d5e2b325f8c59b2d652fae30f872897d320f49014be7967a236658782d71641176646c85d897cb14ac9094be18c861c125efd1e1094e479a5edc33510312e5e0eb809c972300642144b8f80d601140e68098971718847cb4b7d85ea5262508c4990d52401a4a7c35520d21bb443c9500856f0c7415b49378aa623f62cb85c491a71b9c82048b1894a034431848af86924182435c0d92a191d4e19686ab200d18c62cd939e8bbb034c247940e8a630cec2d3928885cb0b5caba41b186ba20c20bcc03b0c1e05e2016c6230fe21fa43f787cb078224dc0da867f005a06c4172853103b607547258e3f1cae393c6fa860d09aa326401f91d721da220c442850911fa40dc2ac83930b7e10ac25b45318fde00b429885db929e2e3c66c4531878200b417287ef1cfa2e441dcd01919350b960168e7d0fde00b41e082e50a6a2e5a172c7ef126e3a8c1ef83b905ca076c65843b98f961fbc3f48623126e00b43f881b11d460f141ef8f291e8e2df467e42e58f961fbc3118937005a3a8c1e281b509aa0b944698dd905c7097417142e58f961fbc31189371d4613541ef81b505ca09741718dc685cb0f0431e915f191506c60da83c108fa2e2c0d881db03aa43b429a850905ca3a8c1eb8f0d1c1217746ea88af052601844358f5707710b9671f83d71c9d00b649b87ef0c6200b429882e51c9d14c629883cb0bb62f6c0ea8e428bb7469c1f29043193514c672582e583aa410c5ed402d8c623a643f78ea30fde18c40168bdb07961d4a016c7ef0fd218c4458802d078214d45ef8937036a188c01c863d0f9614c470c816723c240e426782e304be0b946d245318fde1fa431888b1005a0f0429a8bdf126e06d431180390c7a1f2c29883e51c26059c8f09039099e0b8c12f8da105cb0edc1bf82e48a63469c3f787e90c6222c401683c10a6a2f7c1bf8937036a188c01c863d0f96322c0b391e12072133c171825f18d60edc172c7a10a6228442fe42e385260b8c45782e50e06176a458cf591e8e0f948d38cfc805b188c3f78631078214d45ef8293126e06d401c87cb04ba183c01683a5099e0b8c172c8b1115e24d438182e497bf378c6f383e5234e31da508c42509d500b601683b88c630f04508863114220f0431e935a8c632e8c01c87e90c7a0e941d1844b087e13ac3184ba38a6248f2508c4011a3224dc3f78a111c6e2e8c49b81db17be00dc7014bdf87822e8c02389370fd2188c0da8bdf1d661f2c1dc829320f6371a5efc93703b6380a5d1ccb10fde2f7a508c1d517c124de3f789371746011c00783c114222f866588bdf9d160f4c7514bdb97b62f7c78f83cf1e692f7e1e983e51e352f6e6758ce5079633625d4ce3b037a06dc64541b183623c6c77783d71e3d2e8e49b83c10fde003c5088b979d463a2c1e28e7c942318f481349378fde24dc5088cb11cfa2e461ef8ea2971f3bbc1ef8f1e97172e2c6668ceb07ae33925c5cb8b07ca0f7c77d4b8b9e020f6c79a4a118fde3a8c1e087ef126e284465883e500720e941d185ab1d3210fc7458a9da1ae48f2508cea307a632c24a7c94f19d60f24780494f878a0f4c6664937878202720d8c1b11e020f0c79a41b187520f2c0d848d3ad7238623d7c42508c11d4e8d38e8a8d4706dc71b4631a9ee0eda311c7f11cd5176631c909483633bec1e28f1a80735af435186170c2606c401c8f09078a3c9201cc1b12d7a00e435186230c2e18642ff87f10fd21f2cb5c8e7d078a00fc7648f2923ae176426a88850d5248ba2eecebd1e1a38246ea8e3f0526097417142e58eae17748e441b18c7a065c33b915e832f185c3f781971e021fbc0cb8ceb0fde1fc433b86a3032e3b5c01c86790c321fa401a83c90f9638647ac83b9051e307a0cbc0390d46188c33c86170c26186433b85ff0fe21fa43e5819703620b9467e8c8b1976176601f84d504ba424c8eb42e58fd2) (ReplayFast.packedGroup 6 0xc9c95349e5859e0c8caf693bc93870cbc50f49ab92de16fc069815d004a007c06e802906ba491c09d89e5138626ac917c1311a693b7e4bc8bf5891a3b7a545c59b17e928661a7813124bd127e24f89830942286224fc4a5093e25ea249c49309322a2a899c38106fe44cc97783c7234f0f5465f513387020dfc7748fb91e2525e64bc90e186ca4dca807c4210a26464a46fc8df122534fe46e931098f30f04ab84c2186c653b25fac327115d28a60918504918f231c1b54a158902171a4ffc32f05ea51224fdc0d91af927ce4868f8b277925e64b7897913e64dca4fbc353133927ce00f802501ba27cc00b80d3012a264c4ce85ef003e27cc0d785e7002e4d7c69f818b0322268c4d549f386ba1bdc9b894ed0482442c4d8c317289125e64d8833306ba00a42fc8c1b2892568cb1f831f13da1bdc4f686df0bea00940ff8e9d12f127be2cd8599145127b61ae905b105e16ec80749eba026170a4f4c48f1309279e2d98fae93cb0d8417787a92b3e4cca4d1c2e729e125e64dd899d12e341a421080d90902490a0d9c35b005217e41ba82f32c7e0c7c0f5896f0366548c4d5431189ea053a0d9c879132e26ac4d1834f04920ca418840db933a02340d9937501b625c42f3801712f2520c0c682f913fd25e604681b326ea271c4e692c712f225cc1a984a501a252c40ab89fb1f1616ec48689d50b9125e6046886b139925c604681b32bee036a283c3532bfd036e01285f526ea07fc2f785e7003e005c0c481af01b6025428389e512f2585c3438c7b13ce51b44b849e5a5c20d04137869892f30d0401485f904ae1a661b9831e8a0f007c94880170b6a4b849ba80950bde06bc2f3818906820e04014837f06ea0d741ac89f72c2a520c092814f08a6141c71793490fea1052283c9e513d2279c4f589ef045a27ca0d9c08d25224b842da83410bea179c01485f90dae141c0a78699042e25e44f6933304ae0c7c1b9801f002e27fc04a8993003e17bc0d994c693ff007c2f781b3002e545ca7f49ed8bde179c00f837f070a308427f89ed06ea0d741ac81b313ee53fc0ef84110d0927de2f785e7003e005c04a868718f227da4f6c01f004a036c4e385ef0bce00a400b85f906e60c7c12b963f054a02543438c7b13ce27b44b889ef093203445fa49f793e6279c4b894b113dd25e694883410b6a053c10b88fb06e6438247dd45d06e9141e04692910bea179c36b801f25c20d041c0837f028625e447d89f70a0e12cca01841293ef0e041bf84b3082923ee2f380290bf213d447d8865245d25e6046801f004a036c9708029002e12dc04b8a151a0225ea046d2e125221b1c1a085b5292a053c98a96ad0bde007c046949906ea0d644ff8979234e141c34094fe92f35ab497092910d8e0d042da9495029e271c046949906ea0d641a194490052005c2a184f5024a520c4fb898512f22634547930a93ef27dc2cb848f0b862434838cf8b27b927fe4e38029002e27fc50ac5db09ea44cca41812493ff25ec4fa8a1520e227fa046d2e125221b1c1a085b5292a053cb5685e70052007c00b85f906e623ec13e85db024a313404695a3012a26dc8d3c38106fe105438e9336811b179c2fc88fb0bb609f42fa838106fe00949b282ff063e07fc4db86810826106404691a703a20902adec6c5252156de19f86c7102d28062d88a00aae315f42ed5313a62659cc65c4e9d87060dfc3648e9caa1b23049c9541383da0364a0955018d8e4aea7e4cfc9256553b637b8242a9c31b1c9ce54d39f464caa976c34b25d9525600b80252d5a52b406454218682053a8cac2e723290a1e1978286a6ff16c48225313acee0f541f08eb6a5db0c8cadb95bca5b70924169878f2c514b1e2da8faea4a34dfc928428784960b9c14350638902418a830c67d0e5125fe252897ea087032c0a94f43891e2622798c3551b253c5e1a593869e173e2c0a94a03a0d225da4fbca21140641c44fb4edf891e260a74ec5b32d91395e4878f9523d1392624d85c6943f0bd41ba4a1391ce17021c7d2c71dbe0e3a500c38306fe4b6a467c1db03150e3e72b8a010b4e176c1c0838306fe3a841c7845d016627344678415143e25ec1ab9472919f28041c79043004a39244e6801f01ba17d42f78ea10dfa4bb42ed81d50482233c4bd90a913fd233e4b78a010b4e0e0c1c7904302b6392497681d5070a164c2db85f91d4217bc34187bf03ba17d437e807d036a273475085db0702124450988cf20c1392697685ef0702007c00b837f2692025420a438f8bea17bc5008ea10dfa176c8d3838f1432287c50a897b0dca120c989438f9402169c2ea91a70b6e17d42f78ea10dfa4bb42f38381003e005c1bf841500fa056c9709291012a3b4436b81b503ba07540ed82010482380c4e68ea10bb60e0474e8f0b071e120c50988cf9e2e3cc47a188cf1c913c2e1bf8f0b0dca1ba4504540383ba076c917d6c104313a7674e90619d9a284e3728a129d43169c72cc5b90ba928065008c118b523962515ca2b114e27ea500c5f50bde1bf42ed8e57292a280450f86e520c12806a4a940325da395c1c0837f082a395c5008683003e5082500c5f50bce1b4c2f786fd0d0e075400f802501ba0904012801f01ba28044bf898d1822120c7504a01a1521244500922f1e815256a018e57003e009451180dd1306034ca02c4851af9))))) (q (q (q (ReplayFast.packedGroup 6 0xd5ca4d8599271228124b9c38f138e036c4d58a270b3225ba06dc96f071e271c2cd85950f96023400b8573003e00945fa80dd201a234c7d785bb13aa17244868f8b01b6281a469c573002e009400f80dd201a234a4b7c08d002e0e3c4e38573003e00945fa80dd201a171c4868f8b13ee4f72469c08d11a500a61ac802891a727344f194b1133917e617390468beb01f490845ef86aa234a2f3c35d1fd50e166ac96131d610e061ad8fd48367005c19893330ae617bc1ad81f52b56501a046c08d03660e3c4e38979002e3a741c0890d1f16005c2b9801f004a03748068a032db641a450443819cbe171a0d9c017071e271c74e89ee82cb284c913408d871e0232014c2e72339005e1c0838f011a0e141c085b5257605942298381002e06cc01483330b6a053c092838f25c2036c13e949887030e044db85f9071e271c4bc81b30666059401480170b66179c229814f024a2df464a45e7936e15cc39089b702ca12a42fc838f138e25e423e867f12dd0e062fa85e70db626dc2fc838f02ca15cc1c084ae8bf30e3c4e389b712f206cc517816508fa31e42e3890f1f2a17e42548973130a27e4513943b147125ce51789bf145625cc4cb80d3131125ce0698972932f0cb44539139144117e64fa8a1d1436540c50b438589660592188ce631bfe32a20d9c1b3062216bc7d78017004a03249eb838f138e059425989790bea179c36d85730bf20dfc1c284af0b7a158427e877d070319f43904311836605941c7808d096506ce0b2838f132e12d44ee9615132e16bc7d7838f062216f42b081b30bde179c00f8017012a4cda188c9dd2c2a265c2d7833302ca17bc2f38381003e005c1bf89e710364b8404a868708a60c4420c49dd932e26de0b2847d071e27744e3499782ca11f41c789c7003e005c4bc808d0952025c4db90550a8617244878f95132e25cc7a18988932f28fc4cb5055871e02342d785e70bf20dfc1c284fd09fe4c547cc81230ef93e6617c928c947f17244878f951e86176c51f4f438b5e0e0c1bf83850b360cb4b4888110e7a1a849e58504936f12a44bc847d12dd264e2cd969092df264c4f1896f136e021c1ab940093bb265c4e6875313b932564cb89e312de3e644ce41b3866a0e3c0d980da93cf0cccad189e6944707240e28c8a8cc7198c51181b7192928c633e880493db034499649e986ae543a4f3c57313d925ee1ae882e82cb265c8ca838306fe059424fc5b308b9059624f8165139a25ec2b993f692f7059424f89cd20aa150c8ca96ad07060dfc22d86a1071e271c4bd8a3913d2166c19693550b9125ee0b2849f139a41541c789c712f24654b56838306fe116c35089e70b7a150c7a185e7003e17e401280dd0ac225ec3bd8a31147e1d1424780d31af541561c0801f06fe104c20a8681225125ee2ed8f4290532434388cf8b2db5176e1ab9304893f4654383882901660e3c4e3857307060dfc22d896f0d42127c2a192c720aa278a24fc38f138e12941c093030e2211cc73f41b3ab4606ca0b2c9b712f6176c0b29195071e271c2fa85ef0bce0e0c1bf849f0b660ccc22d932f226525ee8ca81651052007c892482987060dfc22e882908bd05968ca838306fe116c350897b0bb6150cb56838f138e3d0c250816528053d0e4b98f431311500e1c0837f2d1125ee1c789c7232a5ab41c1837f13ea28742cd832d12f6116c350881127df255c47093498b36497e24785c6a32b465474c51bf804a007c06f857307023c6c7a284731af928ae97985c506ae243c51f8f95145546561c78e5f138d42561aa86ed01aa48da7a1c59b065a3b8642188109dbf0f341f38cbc98230364069897696ff5a2c7094a239c4a06ec73045738ae627c64e3838f9dc20e3a4c6d61d27b915ce4c685731d3126364c68e5e8ae726342b9871913e211f44bc86df26912806197919493e34a444f7498d931a3a644c685730e324a444bc86df2692166c4ee498d87060dfc23e845b0ae61b24350847d140225e44c68f432832257c7ca859b10220cb42478972931b123c4c64573a806271ca498edf0ae526ee1a495188ae7524c2b99494905317d42f38a230dad15cea49835d29da497c2fa85ef18220ccc4e389ab105226ec4f385bb0dfe15cc9f786d9036515ce60889c7135615cc60889c7135616bc7d785bb0af526ee2fa94ed0bce1b5c94889ba9053524c608882913ce12ca414d493105216ec2c385f50bde1bfc60889c713560ccc1ae94ed24be150c2f38029003e005c0128375237e0374206840b0aee04ec5bf831f04660b2c4f882f3146b06340f149f186fe0e1417f812320ea141439e89f10b361704486890f1f163e54405880f212a0c149ee49f1946a28e495889f096ff0ccc2f78029003e17e418e963f16fe535aa76d4930bea17bc014801f0bf2009419e94ed06ba1bfc0fa831f06ea03745bf963f2981281e5038988a9db524ca4acc1102b94fbe2f785e70702007c00b837f27dd51769ed8374a8073b8492f47118e221722974d2e925cd4fbe34393eea66f1a1c99b525f8bea17bc92f86fca69359f44f14a07a88e281a92fc38f138e26ac1c0838524be3a8a511c5b10da925fe4bf89830936288a963c38f138e26ac1c0838524bf27542dd8537071e271c4d583810052007c1c289d50a721eec09c49bb92de27744dd943b132d25fe24c897e943f) (ReplayFast.packedGroup 6 0xa0a4e8c9d105ae269a51ed2b90ba9283651e8a0d27314d3616a934ca5ff0ba497f4a3793a21e344d34a0d941a28daa87c5b9272953fe45f8f8b1efe50829e4c3272792203a4a1c59f0e8a15244a154f18b36534e19382dd29a63f72a76cfef2d355376350960ea9af371c14e8eb4a927166450a542f8b36521a925c131249550866ab954d25654f4e2d895b89c573e549604e258b6e157c2ea499f845238aa4cac96b133e38944ca82cd06924f4c9c949478fc6251c1b753ed89561ca29e5c41503ba104a71ac3392d69389614289ac9367123c2e1499f850a26b44cf93cb27da570c0da89d113661a0420483fd081e25ac4e48e2502ce0b5c16e8e35285e50842488e12a85f124473754218c2200fc0bb887d110a1c0c81b910323b2127473f4e3582d212447154e25892239724e6c5b52841267e9f68015003a0f0404b4295865a2842142d42f06b2267c4e6831302da059c17a828505063894a6b8169052a1fa4a4986631321389600e9014939b50bc1ae89df0bf650bc1ae83590be21f04a6b899f06b6273417989911c4a1e344e84e2582d238d40c8899a939b17eca17835d06b217c43e094d702d2273414ad4dd052e0a546db4297853a0a5c71254dd9cd20a5c6e249cd803a2732a6bd42f06b2269a351c16902ce380c3518e6aa94b1b9c758499f933e50bc1ae89dea1030be49e5499fa85e5294a17835929ae269c1a19081133d535e0b4942f12be0d0c439815701960d0ca4a8824a94b0d6c4cd54958dbe0e12840c2492c0a2652512c1ed2101282e5128a0aa7bf12a49ef4a0d8f1a2832a49c2f32b8528963a38a249a0f342c62a81b91a0d51a60b38e029bef37dc64e81b91c4950be1998fc08da71b4cb2e541d86924f4aa0cc2cf06dd4cde0ad899f266e25ac4ec89ad06563e9aa01d3d306d94fde0699468a7ab0d9c9e9d071117d4f2e0b48015003a059ca8b95c2a71f12b49fb536baa8e050c837535585e21a0c40153398b4615b42ea5337a65a4b941a085a7002a009c092814f266e02cc1a1896b28e6272299bc01500464924a3380c89c17129c2ea4daf895a1752330cdaf0cc2382a997c5bb2b7d4cb61a08fc0a64316e49694df19be20dba160c31305814c76359931d1066161c2c7881b062e1a7a98ec3130636206c2c5869e89ef2df427b47b78f6e446298cc35f03ea090c19e831f04a2094c2e080bb018200aa926c48324994c3e31f911aa61b121c2468a8ca5ff066482352c7891a123c52b51ed8b7e12348f68b48a51b090c51d823ca4e743b465e52618bfa015431d84129f4304c4169878f069e3e82925c54929b9366636893c69b2b0d24a1f94469b2336646c8850f1b29473e0fe96a2a37f1abc89951998f4a1becb5551979d263e348345195adb6463e809925ea2e34bfc0785145a0a220c2410c7b70f6217f2233c46708d222444af8820a2670c9c939836c9087165c42191e8a23b151425d85c3228a13822e0c1f5047a3ef42e08218836316e40d851198b7620b25dac5b525224b8482a8bb4a1bb0cec40c50db9f1641a284bc5b90b4e20c48288832a11f5a748344f9d806606e402c8f9d032908561088215063d36d62dc8700852f0a5c1498e34852b371414a8db4a0d720642c388311f8228fa832d12d0fe24fca82ac33f268258d440d86bb0bf94146321881b0d2a280a812c7a921890e4630884d707211e7630889dd0f3a0e426fac0732051015634a86450bf900be02a802f1be940463188305200d3fae2b8867d0ff93ebe193956e9f0319fc3934f5f8732030c22e42238b6e088a702ce050b853d0e3e28ded0f7d3b860da81c726a637ea74ec04b1f1e0e9c310881c9cc71a5c0558428802f005cafc4e5f802e58f271cc0172839226e00b889a9bff005c8474759802e1d626bcc0172c15325600b91988ebf005c3af4c79802e4f523b6c0170ed9304600b918e97eb005ca174b7d802e4f4a537c017249528fe00b91189477005c99c4a39802e4daa35bc0170d6d28ce00b938e8f47005c3d14a2f802e4c72515c017261d289e00b93189443005c9904a1d802e4c3250dc0172021285e00b92609413005c8354949802e2522503c017212d281600b9064920b005c4824a03802e41422fec0170bf900ae00b802a82e70de40b948fb865e23ea4fcd0270bd610a24fbd02d001e473a4fac5bb0f4e20b24f8c06d21b5233e02288ce93df13cc81f49e78b363b824f1c04707412776019911c93ab212c1679574939b009c09c49c78c820754a5249bfac0a23024dbc0d314dd26ae32382390e09267601f9196932f011c83d49898bc21efa4c2c4c10abe13f24c1ce931f1a189a4bfc017043e086c053902492f30d74a9b41978d1a18f40cb868892ef05c4104497395622afc16e8aac92df2adc8b88aba91a7592459445c1802e187c99c457380264372237c0171c724f521c7c30706d50e0e91d8f8120d10dfe19196a683670b841b740db8976165c2e0890d1efe23c4410846f0a31005e4f885bf002e0572046c5b9105900961b08832803f195c7af4017811a036c4c18017071e271c2b9801f07060dfc0128bf501ba40344bb8c110dd20d4c6bc84b30b66031c23186310da2262206dc38f138e036c00b81b311a626ac9ba8a390b3625ba0d9c38f138e036c046897f12e625e40d984b3237d25e60468017071e271c5198a3b144e)) (q (ReplayFast.packedGroup 6 0x1db23d1c01516f91d5e00a8a3e8d6f005435b46a3802a28ca31ac0150f45188e00a8a2e8bfb005451545fb802a289a2f8c015144117a600a8a1c875b005450d42bd802a285a142c015141109de00a894484db00544a4416b802a245a0b4c0151409059e00a8904813700545014065802a17f2015c0150055018e10a818880c301848824027857a2062011c42128a100763769412802b00541428023036a28da00ac023036a17c42f4816902d6059c031801d075a0054181830104ee2744a6382af04da1a2c20883fd055a14f200ac3ad003a018c01181b50be217a40b48015004e059c04d89d1298e01943fb87fb0d12102409285af2461026e011862313a100760318023036a17c42f4816902d6007401385fb02ce40241d6809b06060c0409d827d04ee0a3c7018e3713a2531c7458eb31b8e3d0c31c868b22463ad41e084111cfa145c4ce8ea281370eb42f8801d2012008c4e88063004606d42f885e902d2059c3fb87f10ff6188c3448e031c6e531c04d8e8b1d663ad475183c10c721024147850d133a39f2311c063004606d40b4801d02ce19f489e94c6875b1a8c01143918a1a3a2a04dc023036a0bec032c27d04b21f2c1668023036a05a400e81671c0638dc4e894c70c463acc30787fb227a10241fe8eb51d460f0473e8e8b09aa235a031c023036a05a400a801d02ce366c70189d10d46531c01d80630f961fdc3f887fb1d663ad4751826109b2183c3968757127240dc04d83c1081243cc73e4063804605a40b394c70d46274471b8e03036a17c42f4801d004e1a2c89183c108220ff473e8ea31d160e440328639119a235403183ad0c6a371c28491211d691b4e26c8297807657b2011c02313220a5c840815c8bef0c8cb3542979322265419e80230be205a400e80270bf60574a6495a302721f04b448dc71d6a0dcc14b89a68047008c4cd896a82db16dc804402382b626b40b693370bee26444ca833d2cea5974350802313b21b4c7d189de8da7583c83f85a1141505b62fb8991132a05a40b5816d02ce51347be83370d42394416682e91f820a2c39e91310da60dbc45f88c11efe3e5483f8a0c8da71b4c4c85131932226542fb8e5105e605a4a2680229f8326444ca816b293d39464c8816b132a3ec40a192b88bef26444ca85f71ca11b4e17989ac8bef17dc2f4833d018e1b4a728c991132a05ac0b3833d0431008e2dc8991132a05ac0b3833d0b5259d4b2e8219004617540a1954d1f8216e42f885e902d205ac2fd816d02ce077c0f182fd0e2e0a2c416877b0abe3d0a011c169002a05ac00e8167004612b425580970192078c38e821a850b05ac0b39131050937ce6f996a71ca206e467656a7838e06ec64b52e99b1206ec6a252e7909653e2450c48d0dd20364450940e9bef4b9c9748f3b07c233925d4cba91bed5a8e2d09132ad4331641028cf8ad3b16dc2b3939493bf53e44ef568b81a637c27e0c3611f815a2619e8fc0aceb031c364967489cb168c272567f81a61192b3ec4a50ea559de19b8decaceb05ac0b3833d044149d67c58f7f288649d49cc56738982157c29d567182fe4e72b33d1ab009a140ab2cc335192958f693292c3105958a639386950e5146f60f3804503c106be0b3802b03f6281c8de81aeac430fbc8a5427b84f64db2b09c2512579241e25d8421120d582e03c91b2abff13ec43255f98c4a304aaf6c0f70229432631d90c8805b200401688069b5f0d04b3344e58ad636ba225c44b087e13942c951c784f6471a643cc871c25579e1b1883091870c8c461475f85d61d7a9efc5ab27bd3d7e2d98f5ea4970d3c9254e23807a388a876c3d321d91ac630086b09f730f647dc42b786320ada712c5a31c493f6638b8fd88447157c11155c3866252622fcc3590bf126162d18984a79b16c4b5048d18c2223420bcc26102f12fd618d8bf49cc7112473148cf8c32233a8aec6bd27990c1e1fb915c84570d341154291860e0a42461c2cf118556fe19e9620aa8b0d8caa2475f86be1d7aa2ac34728a94f3e19693ce8db30d6436c559f8b76567aadcc5bb066a0d748a2557584a61ceaa8bc599156a53fcade9517157253fc9ba9574a28b451482d557595522af4a7f95750b2a56e44358aaaab730d04b5084c113365b0c2dd83630b261094acfc821106155d62cb8ab6aa2f166455a85972a2e2ada473d24111ce5a7aab7d57d117d545ea7f899b0b2a1604a8b8abf06825a84ab78ac328ce2af42529241121a3e2c7ff9447277a2aac55780d308f21b7c8e784f6aadf15342ed5517a9fe16fcb0a815ca9ff166c56054e186ba491a9dfc1f52c0522861a3858108f222844748309277d231e46385c497030d245c050dba1b62432a64c16b02da0d7418f5495a92a4102a34c363063d4cb6a7f932a93a305a4a348e3703763aa20f7c2cf049207ba4e4c33f29c1266e4e8833f1f824cb44e8833f02ce0d0c4cd837306b653244e4549b859a0dba996c99b06ba4cb251bc169003a059c89494c693a30a144cdc15d2ade4cb4a8b899b06be0d8c4e8836f117e3dfc4ef8a372731266eaf3946d133527264e489df2936266aab8c27d05f955be0ad89acaa9b17dc00a801d004e17ec01180970aca15ac266921caa6f0d7c16555178a624cda648d44701a23eca3a6c59b22651d0e64881bb19a5177e3a687430bbd4ae60b68167066e) (q (ReplayFast.packedGroup 6 0x1d4a318c353091a03643184a15914e3fbc50a5073929a255c7c588e102ae171c065846d08d609049918f2691670d5c7c58f7f2a3e22ca835ca310cfa1ca483b87270c861ada0c2c1852442599a7d0c24b05d2433272fc6a32a69366619392271eee0b92507c1f51b31278608d954693b70bcca7749d3863648624e5c87312be4e64a218787024e00a24e2c99500aa14da4dec621073d26d619a889a902b19cc39445ad8b5a05a440a49818eb21ffc338958700c925f6822932506761dac2c485870d7e1acc835875706321cec41686f30bf925b63d587a100c923de17394ee91e716b440c8815062a1b2c35c87a309ee426c3e0481d86c21ecc41a45db8dde4c722a8c6cd10390dee1a4885e86ef3e842ed88f706f625b44ed897d130226f42cb8551136a0ddc4e584a511e52706ab7951886f318f4507868686ef0ddc1bc95bd0c463a741d78eee937320944d4cd5708da171a4bec97d137925fe1a089f5119a188c34a897e930f0d044c392f9138a27324c5c0bd116f030c015437b86f623dc97289da86fb5b5c22e437b91ee276c4e985db11ee262c45b85db0aae26d41be837b135226e42cc88b5121a28524d4c5fb139649ec372848d12c63fcc4d4498b93a615344e048b78b5e22dc4ed89e113a615344e089a702b926064de855313a525f62a289c091ef166c1bd837d116a24349a4896c91e70df41bd91910b8d176e7d08e5f0bb514062d784c10a0122b6b56815c8bb722b47d0898b11e6176cb56881f20e6260424696a524f5176e47b85db12f923ce4568fa106ae23ca4c3c04f229649dc6d748f78b32425a479c8f3130d1dde26085af11ee1ddc9f4812327ae447c28249c59f1e36ba456c8b7115a2712472d29125c21acc0b486f30f6d22b645690970b2a44844ed88e5131722dc0ae48e5934e262c24788e491ef16d42608777024614062b08500915b22b44e048e581a6239447b51219cbe3e8645b89c49cbf166c84b49a986f20dec23a49a18de627d2472c8e50b9123de1bc837b08ed23ce2478e5e915b22dc4e291210b2e166c4de89db115a4b944e948ad916e27148908597137a16644dc859b13b60d049e6837706f24a4497090750d721d844d0806511e62784456878f135213dc3228f1f09e23bba456c37d06f2146447b88ad1f4226a43dc84f70c8a3caa890c8b7212e2712882c59b29da3f7274ec3410b6a3a744e6804f23160e9c30e8daea1e71fe440c50d3808e49da465c5971195425e1be837b232522de0ad88b6935f4acc2368d56916f22dc4d75095853a434a840c3350d72026a839c9cb01c6278282cd4bb0d093f962db9672916f25b445b848b1fc941560258f9ea0a314449cc5021876e40a42f0800f07453f0682791eb2d693dae1db923d1f8130162d185d50b1a1da46028f6b20e614027f2c3491cbd3f0e1d0839f001e470272fc0d31cbd3f06379808c9e8716a42db92e12522186c3598821011a1bcc2fe85e90e62398c2148a9f13993926023806d012d35e6350873d1b5d22de45b89b4992b0d8c4b549fd8b1a25d62c7936a91d31cf440886a1282d22de64a8975116e39240b388e91f4627f245bcc951af222dc75089e092eb325445b8e491d4211f47a180d311d225d47d1c3631f3b0d044b54f438692397e1bc837b2042055a728c6a11b5d39266bc89e09c173dcc0324dff909626ea6bccdff137225b464a835706f20dec06993dd10ee3fcc23b8491068235e26ffc96d01a6355c43b8ff306f20dec24284769b970c9c9954c9593b632541a48327287e372c64a4dcf9f1621e445f896526561f5c9404dcb86924f744b64cc78a22331a6e4c5a51c1532560ad89ae920f1e3c1a7813120b123ce48388f52d3d1f4619383490fa122de2a185710aca15ac4e089d3137a492c4d488f313b6167c45b48f386fa0de464a851911e625841a08c792d3e27826bcd467139532563c3878b218a278263cc36112d522de1bb837d06f61d1491688b691d303641bc837b08fa11dc474887b20d1313e1979090986b0a747ce4c2f828630bc0924bf3841e09d25dad3e90eee502a5d3c24b24f20a2c17491f89217242c4b94ba181a6054c8099240945728ac2c090948eab07d435194610ea92df60fa926318424dc484c87a50f3e28fe35b821e946f4eeca3b434d869a4a72519c3312b5127761af92d0920f15fc3c58518886f19f4254841c81db10840ab887310ee237442e8ff3086e03b41e4847691ab0b5c1698af88f3b2c1c1678b2c8c7359b4a66429b97422fcc61a874f189d016e31c8611006a1e744ee8851109e3fdc819870311aa476483e81772206482c02d859d065207b4124829b120d28be226917a94570d542478a278dda4102510c5991c912876192966a94370d7419a85b11359285e288850d1b91283618c8fc294170d8c7ea4a099fca36ba502c6a92d45280e6e48dcf0a1a372a4ecc26113b1277e39687cf23192766a44817693a3186c34b8064802b0054b2c49ad802a45124d3c0152b71267600a959e89ef005427b4055802a0152410c0151041266e00a9260932b00548284991802a41524bfc015176925ae00a90969293005498c4945802a25fa237c01508dd24e600a8e5e8e6b005439a489b802a226a48bc0151bfd241600a8ba68eb300543ac48d7802a35e2466c01519291d7e00a875e8f83005463c476d802a) (ReplayFast.packedGroup 6 0xc44e68bab02b616d495d93eb1d3113ee6488aea84e72eac0ad80310b6a294c0a1923b04e61be451692bb25c2186c27484fb0bce3a8c94c8d192312453427680b7094a3a644d68e071736309c34392b089f72eac91d835b00620cd41ba86f902b64b8427485b5257609cc5298a2d2b464d9418f908d03f64a6427d84ed136a0eb460c85bd1326164c818873307664f2a4d6c4412aad264e2e4890d1f165b6c5ff4733888212ca37ccbab24760d6c0a1815b006216d419a9615290656ac970873d0bce58641ba90f30fee3a8c75489931962071c4b745e783ea56fa139cbab24760d6c0a1815b006216d419a89ad17b64aec2c7861b25a248c498a82730d72179c13e86f90ec213ec4da87c108ba25ec27b9545096a18f417f823f03c602440fd83ac8df300c42da8bab17b6179c13e923104e64b4427492bb0c36294c1ad8335187e4c243c090810e66009cb558235046652748ba80430596049417f801b036a402404b83c11bce393c78f8f5b0bb30a742ec4273806216d45d58bdb06b64aec30d83350dae1be4846897b04e603fc8f982a9293148c62da8bdb06b60cd40fa95c32bd6009c07f9230a5a316d496852318b6a57acb1f95be987f2d445ae4c19891e124461f4bbd8d461c925d5c031246256f4018815d246249245298bab27760d2460c8bbc98570694a9b4bbd98562ef405b93c1890a51c29ddca5300620574918924926422d145698aeb016e12146484c19968a2b4c60bc0b7188d2eae018815d24620d049248a53182e2eac05b80d3090a311cac1834312d63062918d23116bd4d1e25383950ad61052918ca532462038c5b2523180620d04529815d192a48c24adc49112b51d5606996db0dca587209fc13f04791b1e19f86c72b6e58d43ad8754a66f5204313531d8dee4c74969858726e21e943cf93370bfa569299bc7572d554c66060802aa5a34b4498c5323864a3e9a98cc3630682520c46692e125221d6c3b38e070f823044861936525f3095c95cd669139923361a092e12b4e23343ad92b8a5a358d44c8934125731f043d296aaa53b0d04a418c4d0249278626289e08d9b1b3435d8064a5332d442bb8ea293ab0c8c4ea5263a74a1bdc1b1867f278220bc3cf86b698930d7c94c4bfd989231145fe42b985721cdcaa151a9a88e3e2c8d4516b8bca45aa930d5ef20d120fe41f88b8a027497c80995229fdf166c2e38fef114d48ee529923181c24d1c6ac522d90e247a23f3c65705be1f9a6b1d1af08c506fe6a28d63037e06f42078c64837f358c6a281bf1b1121364269446931b1b7c069898c988f12140698c4680632d8c018967f14a50db61a4832706da488638888be9efb19fc3ff45df82f63df2009c01307490dde1bb85de90770ddc41d473f86ee1cfa006c3770019002e1bb800a91730ddc45c503b86ee40ea41cc377107120fe1bb883ea42b0fcc7cdc4ad1f3500c6593815b006147e60689434a3b30bb4ad18315272d470619895c303ea40341c081d30c820aac9fc4bffaa462ffa8c7c7270cca501a839c57129e5419e0f693ce9f6716942538f9b8ae23962780c1dd0139311e7d98d5698871b2406388ee9883104c32493e698671cf44054c298ba633aa612c5d31e01306e7c59446886f0e542b7843697df031ca3a4bcf816e51525e6d5fd1f3648ea5ddc4a9072a28ae39386f527cd28461958a1091d3123c515403180620572458c8e9101d20a62cd88290b8d00c65ae803114a62eec4588b6316ca166c1998bcd16be2ae4252967d0b8e2b4c486891303ea3e2c4978bcf16c2495435086a9278e2d125e7d3332a462c525e6c59b0666306c5af8b61094a171c4878f951fba276c58048b19776294c5b18aeb11622d7a5ddc0310666294c5e68b630b362d94a2486f726e2123c5e78bbb162a2134a914bbb86b64ccc1578b6103ea2eea5e7c59b0666306c36c82f316c22c54580834f20e63f725e6cbcd16c508ae196822a979b166c5298aeb1467463ca2342998d92419a018ca5300620a646218a3301c630fa519c6f117de0cac1998383179a07d41ad93bf184a1684ae5894d101e3f748f488110e7a310461986a1266628cc2d78fe70436050c18f91af2b26141214cc03114a60a645e781f506b647046234bcf979e20a49a442998062294c14c81f506b630a48e0d5cb232130a69df835b03ea30a4ae591a9921a288247dc17b1f62050c47d403180622d72623c0e3188d2f3e5e794b1188d00c65298031059a0a641ad8b6315a6464419695252afa2c5214cca5316c62baca6f9190845707b411540318666294c14c835b00622d845b18ad3065a46447c58f7f2a4a508458a819917754646486934897772ae45698a0106ea2c043a389ed82e2264e759927d1c0500c61ad822526663b94ad58b6315a62c545808ab90b360cb40b882492a4a380c451890d2d3246a490a82630b8a38dc65880311d510a665758a5305320d544f68b6116c6166c31380d125e621cc7c187cf1f2a264a4f6cbbb229a27b214cc33314a64ccc09e8b6315a62bac58a80d1065a07b47c189e90532371a8c6cf7f28fd45162da9500a27b1e940465131867e25aa80fc6e901b241a480f924c8027004c2664ded866237b417387a3030650aa891c34b1ef24ad209fc103027d44861a58325291528562cd8a14a13744e47f78936827f01d409f5097891a)))) (q (q (ReplayFast.packedGroup 6 0x497c4878f95226e2ba46138adea26f0d54a4a4fe18e4e58a43824843863a084c8e1872083b33b8c9b080d5232a2bd208dd373023216fc08d89c30636580c977411ba6e60464198811b06ea0c6cb01948a82374dcc08c96230b7e0be404e811b0ac6048442184af03b203841ad892123fa14f446b87f10e51210e09085af018e589c5f78d6323de57e4b6b41d98b5e158c26084af1a02050c27f926729ed046e9b9811905f2588ca70811b277e522a08dc11b0d92589cb018bef182607e40ec85e12991046e04e85bf095e593cb3583a1013a3f8408d8843226e400c0d68641234d046e0da809d023527ae4f59446a46741dc91948439fc244dc043943729962bdc58e8843162550de5748adf10862bca89bcafb167e210c59a4fe1955a2adc560969510852e1e5c38f4682373f84a3d94eb2d4e0e8408d4fe1828647ac08dccb11cfa3f846cd4119a6e653842df811b1dca4f8417a8701226e031cb13944b22ba038408c9437017e51644b68065287e12d4a47543f876a15a4a3f96850a7944de2df84b302364dcc77294e12ce13b8e4268aaa82374dcc19896a5018e589c08d81f52b8656ac1fac2192d32304a08dd6a52c4e031c2df80e10236158c4c9913682374dcc19893332d4a5384380915d01c2589c2d980c70b7e0fd4090811b287e02fc77183751002201418d87590cda56fa771d4e10e024574a1f95a50b1e5784367833105f20dcc0d58d632cda0864680831d096a56141d88ee328fe193a1fad37306624ccca70870122ba16fc4c9901528a20be41ba83f506365a644b6545181c25864a3d43f5a8a24bd440088050a7a0fd4b10845cad4f5794a758124ad4b16fc2478272970f37dc5c356a3a9b244a2b4cc21f0c3e0862ac5cba92b1638ba89bc569226e12d468045ef9326405407085bf25ea14f48019699096a0fd41fb81e71c5e53fc2f78aaaad3311742308d01009e0fc493b5689a09253b2b3acbf9063d59c607096752ce102c6015908101612f1e2cd8599178d59d624780d11a9959cea2d8064ace32bbc57a875515cd59b600d806900da14f44b6962d28b559ae06094eb1a0117be55e85ef1585599e36185e30bc259c4a64565d87d20f7465f56598842034c9b7563f884203649b7561d93264052afec0d9273d0dc686d8370abdf104c023841aabdb16ec96955b98e4e1c9433286b691930c9c46453b98b124ee21cdc1830ce60e6a35ac1f90d6956de324863d083550d63bc9434ab4b130429b807721e1567e31f853cab2716c449c546b8e8a51aaac4c421090211da53ec48d14f94e0e9c195c8ab0f16ec94f543f8ac61eaca1f556f8c321a12aa6c5ed0bc21eac3c187fc94ff3a646ac80e9196129ee53d8a7e952f3cec3848f4094ff29fc54b54178b7e55322a8c33f0ece154205fd417017e00aaaabd1e124ee0882548c48d09022a42a34c1f528d1408e8118a4aaa9b12dc2498f34aa8b095495e554395e2154c574479daa861e7458655438f3a2c6c16e8af6aa6f16d43d58990a79f4f3c8bc48c9869624344648918aa3f120452751c3867a0c7ca2d81f50e092a8e2c491c294ff2a8c3a78a7eaa031a7c03254f394f63acaa6fc3a708312356a6f8a508f3b23543ce5451a5ea20048a5845d28a2118aa76c6cf0d7a0192a0bd4170055537e2a98a589533166c2cb8a989ac7495c6b154cda77e0382a64c7050e4152ee21383aca93f56248d78418a7c74f8c74c537788ba4ddc2305171a2e21722a47c48f1d3113863a284e0a91716fc977c4af2c9e3a628d3d2ef1f72469c77454898b3616645a6547f8cd619dc0325477898e14eaa3ac9f90b25514636484b4a89b031c680543f89821d644b69435873a5b3aa0bca0721d1502e2cb859916854fa60fa91f4a3fb40648fe8fd4a79f03049ddc043139906861da81a10c9d4e46092802b0176273298cc4c70e75487601084c924394ac60088125139905f6060817d043948ee2148730a3eb0cf4a47508181764c62770cb770aa62d6a3e8c2512bd5002e3e8800a9833308c5bc8b4f16162d6c24d8c188c5b01b4316400b9efe4e647c58f75285e583c6e5872d0c124e440054c3f864e59aa613d1e915e5306672b85c6966f0b3c3a793c8935b1b7c3c389788df3100c27e44fb940e0c7a13dc5bf253109ce2598e9882830aac82486a3047d032697086230fee1bd439340a981522eac0ad8a53091e2d72054c031175609cc97085b52a025ab40ad89ad09f602a40a080c925760cd4a4c873d2a0209ec50086f89603398caab46f996022ae44f68ad284f70bfc83a8577187e32947468ab91dc21c7474d40c9a5c216d495d8335293209ecb0a961721e61fdc7c78b36815300c45d5827325c216d495d89ad066a13eca4c827b2d5a5404b3486b302b6568c5ff80a90192010460c86f916b9306619a95ab0aee15ec4da8681033a078a37cc3352b561acc37c81e3033a26d494c44fb935a02cc27d8a5297ff0dcc17991f497371e8c9b849ad806227345d5827325c2056c5cd84e90b6a54045ae803117565ab44d68a52973700c45d5827325c2273419a923b293209f41ad85b52a024c54b56918b2c2a56a4b0b90f30fee586459bcab918f63fd46848419166d26b668c8ea3229a02dc5a249938036003c09247338eae1bcc4bd46f98d021c748188e8c8b7b489c58a42739756056c5298c1904e6) (q (ReplayFast.packedGroup 6 0x274b5291451d32473420195370b5e503209bc11926e60484500817f255a123c07082130b7e29fca3d84b3095e050c0a491451dc606a409b81ab0ac2308c8ca8c18835351ec53f840108164c5ca9b41379c5e53dc63d41218736084c9b9817f02320cc407096a5228a06a434c847d081e47341fb8ee30e421b0cabf877d06b20dd4152853d026e0ac48bc94fd226e04842ca94948efb0bfc9f286628d334514607872722ce050c208916d07fa36cc247877c83534dcc0bf821307365a948a280e1255a04641988a7f28f611f434c835923de4bbc1ba83b100f6452415581a90a7a102c42146999dc60bfc3be958b0ac206aa1cdc213013a16fc25780e114fd084e9b9833129424dcc198817f255a0464a4596a5228a1a04ae387272cce038423e83312b460e6c3be84c10b5e1584109809108064c5c27e90152161084e198947b0286084c10b850103d256cc34c477d9846525492f9437183624321cdd00307ee078c10b947a854b1ed43de94c8843f521434341f9804e1b320bfc0e102fd076633a80648307106c20b8b9503c505fe9b9833102fe442431d8183140241b4ad1870503f2437a0c1c17f0c76442408c9373066216fc0c1871b03b23f2c38285e303f2086c10f8049054a1a2c53f84112922468c29e42a986625172152d3730662086c0ed8a7e83b30cc41ae94490dde267433a948f0c32185417f81432469060e06290f517f105fe9b9833102fe41b41ac95a30e020dd40c1809d2872076438c840d236e14f43de82a9238507660bf906d0e024dcc8a295fb140204643948fe10d86190c3be839a830705fc836870126e616fc198835906ea57ec0c184af28f647bc97783b100f6191c15291c283071ca468086c3147601548f792ef00f505fe08c937302fe03140c18fcb03b250e404e811926e64514a48853d081a15847f094970737123c6188f3b1e921f347a341d9830604649b9817f018a49948a281d914fd060e9b9811902fe031419885bf0b760d74a2488310de61bbc4ce82ff0f621adca1381830e52087423e84af0736308c8f2852129d50316198870106ba0dd406282ff03f25342613c35d133905fe9b985bf02fe43d48a2936d184d50e618386451fc1309e36f8c26a6db0cc42dd835d289220c437986ef03ae1ec435b8729043a12bc0a48091243a420287ac3310e020d741ba80c503ae50e20bfd3730dbe16fc5fc914502fe309a7e5cfcb0c8643d2613c48f184d30c6618936c984f52246138357183105fe9b985bf17f2451408c85bb06ba20c437986ef0f62208435b817f0e52087423e91e509821484a9bcc2329d52fe61988701096616ec1ae8d0106ea03148f282f317f2516aa7bc37317e550e60fc9438a947105c20d8561294553aea4a8ea2a9bf02448404c0fa7c63562122c0f7181d03163809351048902fe0fa80c503ea3f440cd87c12b9e02fa2e0c35b0662403484585c1034647baa65c35b03ea0cc417f82571f9e0e04a9a95f0a95716649c45495a9565252a64c2a92ce552ae2a9884d15d152564268af0a85b50b455f548f8c2655eaa42c3af0c7a14f287cc58721f151662dd9484a8a7106c20a8617210946de8b391b722f151462c48540a87f131c22a5417a3ce5a02347c5e50d1d4db68ca936ca79f07246514ee3a9fe3b8a9b6c84d17b1493e260936d249e025a9b6c047008613fa927c06900da493a858d0b10a794a5694a859b15e54bbe09b91eea52b171c4868f7f24cf4e6457a51fdac3a27328f7d081028604d609a9612a29f079cab781dea26f37ec71681bb1d35437eac6821ea0d7594472e4fe3863e59d4b16853a9fbf38dc75481bb1c05321ea4890df29bd2e662098b990835312e3d580390d112e660239686970b476c29b4b8380e2019c0f34a3183ea0cc492c8fe68df3468410c45e78b0e163c23141a1891e068225bc5e11fbd124e2f285ed0d1102660fa94d901320114a5541a1a9fe171c426890d17064a545c2411ba3e658b44014119a6e60464b0a937525c216d474e92912a6e1d6c4c886bb023615a4a3f8fe3075e10649e7853c82374dcc08c85b513224b84a9b929126ea520cb0a94ad29c20cc42df84b70926046c2a187f90fea570c1ba831b034256fc10b8c87173227ac55541a1a3ea0684af2914f2ca64e420d0c7010342025c0f4936d1a01046e9b9811906624ccc2da899125c21d6ca9b92912c6a4dd4a419615295a046c2f381f506b64a34af5883d04ad179e04e84930b7e12dc0d5966b24ae2dfcb4a941682370be46254119a6e60cc408c9623023615a433e86f91dca56ac518892120d6235c3fe853d1546179c1d89098a0d70d6c0fa83311fce086c06096a3213201cca4f4299ac4615a433e8ee5066256ac518892103ea0a6439486c311ae528c3fe8aa32ad2179a518c35b03ea0cc4a60900d001e53641d8841b293e514a37cd3730232046c14c867d0ad2538437c950905ea270c611906b14620d0c23e88d70e421b7c61346f9a6e6046408d82990cfa15a4a7083310df20dd48358a31068611f446b87210dbe5224613d0411833213457a46f9a6e60464070811b053219f42b4962329c20be40d58c190b5e048437c8c2703b311f40ec4c278cfa59941d78fe083b352240ec46f9898219f42b49179012a01b429e88d70fda1be43944c198ad206ac070867d2a9a3f8423e8c231832) (ReplayFast.packedGroup 6 0xec08a400b801612f427145ef81b24bca271c48f149d12f6240800a881f229c565419f867617a440c400b8a12103c3ba8945033e2f1c005438d8d52583a005caf315ea0d2cb31966f281e171c486890f12323e2c7ca884b02aa0174005419f928a1dd4207838d06922b9c2cc85c7121a24647c58f7f10960554093948315be0c8ca0c932b15c20b3416d91351556067c31185ee871b0e344a283490eea2b9c4cc8af10b324e0c2e3940f2cc659bc56f890d121e18bc3c487771f1623744768ae902aa154c02e842101ae12f4448438d8eea103c57a40d78b32035c375838b086a240c35080b31b5e273439e810b09c50e2e1c6838b107d1dd62078945139216641c18b4e881f251420788a106922f1c2e3890d1f16055409389191096243c7ca8ae715e60c9c7f7880f1b964a9c562873d059a2bbc3d68af10f4e4cbc4d0906d22321ffc3ba86ef0ce24f8403247ad9b960b3419394f105ca0b8456f8ae10f5a2aaa450c40f128a289c5458b4c881f103c573840f114252b448286df28262b3a450c945081e22845a4440f944e25141a485990b8e24347c58155024e24644258fff0b76103c3d3958713ea2b8436f941908422b7c23a904507525142207c1270b32171c48c884b15e256ec56f85990b8e2464425840f0f760d84a4d919c881f2bc42e389191096103c5704a27928a16644e4c0d9281d24162ed85bb22322414b1b4945928a2b8a482c7b7062624124a2cb230b320d4cafe48439f2a53723a6d6b10e9a1aa45674817958a3fbc579477595e62ba456f8b3715c11c661a395188bdf2bbcab58af48b5f1e74b08440f85ae0dba077c0b701dd100e19d8775102d0dce1aa8a2686d30c941b442af961a1e34596420b8652082a154c59b187d0a6657882d715c109b62b1821b8b5e493a10ac917139906fe0c6804d00922732020c041277503169b9894506620d6c1ba81f5018a06fcad183f4837f03144a293bf018a4dcc4a2833106b60dd40fa81bf06e60fd20dfd373128a0cc41ad8375018a06fc0fa821505fd06fe198835b06ea07d4ad583f4818b4dcc4a2833106b60dd406285ef2bda06fcb1195a314022a4c20741bf928a17bcaf6937306620d6c1ba81f5018a06fc10d93ab06e609d415493f504da103c81e89c90d421a8c49080b3152a0e048e08ff50e4e14f423e85430b9229744878d3f1085086e0df89450bde57b49b9833106b60dd4062821b01964514548421b85fe0d6c1988403211506fe4a285ef26e60cc41ad837503ea3b94ad586c7037e0a64490883d2c7628c45379099047201cc10d88d70d861c6438b92570a7a528c2b187f9274231ec5318b8684370d6c0fa83310436478c18f4299928a17bc9b98ee5018a0abc19895ab2bda0d6c1ba81f5201a422ca6086f50036003c5ca8a310b0e050c18f8a8f23e6086ca8e87190532297454196550b8917be2df80c50bdd2e561ad82f52b5659d48f88ff50a821fcc29c4a9386b62974b1d8f852b36068c84c8a3095232a5452e83572a3e4e7a547d63929812a0eae5890c94ef036453c4945818a23ee070920f1ab1210e5418a928f6b29649858a488efb1f547a646f981b229da34cc1c71c05193e02383a68bdf12cc5488e988b874b1c74c44fbac5a13ea2e0c3851489140636e840ba9e629621b9c33129410abe547961515290aae3d5864e830740e49d0821a823318dc61a40c5a6e60314198835b2b86060c1b981f50232102c2e082ff055604649b980c52b86060c1b9833106b607d420585c105fe140406583810dea1a8c35b96992b1e02cc84c82af0e5201cc037847d0a7a150c98145c1ab860d6c0fa833127560aa4a6186a32a6a40f2280d5c3081f403437a835b03ea0cc420585c10d6e4f6c17f440ba0924fd417f418386e603149df937306620314ae182f32b4607d41ad8373228a100c8458381019620f4490948b0d020c7c5ff962d081e060c23e87191fce2514059814300e6140429e8c230a864c042e141838816060a207c1f529b2075c84c903c881701cc84c903d03ae5742201d38d03ea072c0cd903d273a4204ae786b686e74dcc06295c303ea0cc4b52837307eb589c06383f4873707d41554373ad4a4dcc06295c306b607d408c8331042b3f44ad182f32c4e031c9e3903d0d7a08546138009299509b613683812c6653920fcc5bf04e506fe0fa94d903ea5a8c37c41a9a52216d40fc41a18dde309a0bfc6ef00c904866a780e919490316070812107360314254817e818b04849b981a906e60e6c0bf9375066216cca7e806b018a0dd41ae81a101a606fa062c37326e60cc40d48119024216cca7e806b2c4e010c1cd817f081e4dd406282ff2c3241b4a9781a1238e3f7a062ca0104f203147ef92ad03410e6e1b981a901390dce0708121018e51ea152c6e918a1073668d81bd1a8106a609093730352084c1cd835d0e020cc4063831b04320384874837311f6589c2d995a326ea51ec6078091081a073423e83ad054a17ba1cdc12126e606a4070833106ea031cb1382130662568c9ba947b181e43d404883f7081a074423e92ad202a14f4152c787070a4a52109c6c92b6106ae4868f7f1f8d06a609081a901c24dcc1989603018e2fbc18d837503ae51ea0d4c1210b7e12d4070817f818e303a0a4c0930732105a09bcbd70dda3142090d3730242084c08c848f026e))) (q (ReplayFast.packedGroup 6 0x10ec268967f149d134642c8a5709a22c641b0902516de24ac56b85a1064e534c582824b1f4a365457744d1868a13448cb8aee89a32634965443b86de2ca45958b230d521684525849d08762b2c2689025165a24b45718c910166511c4398f952b8a202c57c874527ae2c92496c33d093a1aa40fa8bff15f257144a689551ffe24bc92a8ab10f5a575c06586df249910ee21d8b2289a32cac2688a4a91b71e9c04644d1961a0d3ca9c849d0d52168446d894d2b8a202c57c842127ba4a2c21a8873016622449eb84d116490dbe1b78b31169e2dcc5bc8859869228121b7cc27186205ee0718a5a81e707d442c88bf125a4e2ca0c836f15822c24166817b1f624e7405986a101e61c5403e8651275930c66138c31186b038c5254c31aa96309e52b8b7106da2caa54acb63143f2de4a598b1c93b32d9c5b58a1f165107fe94886bf295a16d42ed834106c22e8454a81fe8c1f183c4ec4bbf8b36583a5d0c5db033e26c62f089b0973759a4aaf813a96fb0bb4a4c47b3891e2e82201c7b30f4617f420149b18de613da457c6f7115d26061959006922f3e341b447fd922e053a0ffc4f70de62efc44d85fd209236b495881fe8aeb1d642b787fc858b092c1b087a92186412c17593710dde1bcc4c08575058924c619a92d30b0e2a52457cc21126226c23b5c33b0ed64c94175824b0d7e1acca8286351ef91dbe43c89650edd12661928499115d2a562ed8b9b0d7e206a545c6f724c6430ca2f45f9a6a21bfc32385f894e3002c0544a278496048c9eb90a505d2289a505d2910b6a2f6c30d87330c4507de0e59256823f07d4198835d0dee282c4178b7d057251a200bc361066e092c18f81f728b60b9c08f8ded002e00a403a904693db1beca9a44df89d22732216c0b3085a137a131c32302e254c41878262936b00240924817842a0c0a162c805058a0b0c33f86652835002e005937289c7489c58840d78dca3eaa005c00b01ae2d242718b4f018a2b3c53790971699138e06b800b1692038c527400b81ae138c00545959c56243a005c59500163b94af6835b01ae0ccc0628c23169e2bf45278acf156a05c44148e032c362d322cac0c5001657b406b833329322d3c5a58a4f06ae20a45a692e125221cf435986bf102e2c442ca878d1686165c9c24817959e280436c8afd13da2ad22cac77705fe06fc0b4443b949650ec5974423a0ea2b42096c325064629c206bc5bf01ae0572094c9bb15b1035e2ca80d714de53842cc8a8b0b8e244c497885d121e3e5446e8895018a2cd454a906d102e26d47f7925514b6275c58e80b7212604b40948209087610e40798c37084600fc41d49b58b8e24347c580c51486548c564481796ea1d4c56c47b5809a078a2cac00b2bda035a086c4c72689035e06b8599018a2a2c2e3810d121e2dcc52e8add11ba1ab49e8410d81ae16642e3890d1efe49ec8ca8a5681af4dcc00585bf06b6035c7728c1b184616540628c31018a1664005810d102e171c7f7890d16122c741949524821b290c56d8ac71592288419595251219035e0628599184e4a4435080d714ba2b7424d80b70b8e243c46e928a81af002c6138817252230d41ab86b30d7e4b8419a94990b32171c8209385273e243448786df0c5e032c7c588a511ba23b41209443136a017406b919511aa1ed206bc73d0b32066417387810e5646544b48a5914a223545208a472556043406b4c35818a16648ca8a42984f03146138c3194ba2de456e849b1fdd309e062800b0b32309c40b8fef232a296a613c3570b32290c56d8ad9093628849c2890d121e1e347ca8ac91fba55f41738ac68b2b585419a859498470cccad447ab8dea4ec22cad4990b6a4a4431180c921e61afc38e87ab0b2a12ba0b4c35b02d226d437a866903c6090411f806721ce07ec1d689cc9823381c3b3875b1822482497c48a3a556049c78588a298370ccc9994c1983324b54161812720860ada08bcf7f1f16510ca108127022d2ffe1af9090936b41d44da8bf9834a067417f49b78dea26da26fc4df139924e60cc90c1242d08561a0835f04960c7c0fd908d0b6a06940d189390bd2085448b86bf174d2f1e17591c484d3229413440d78902035a5dad5cb2ae52e260fa969902812a4e90f8fdc8b2b0ebc643853c86e71dac9f0932505ea2a4c2fe867f0f561ffa1aac3551711002e1b98ae706e6002c5da85952912293c4d388e9169d2ed61b984e3109a293a5cac32d2135205e24d951e86e712041b98b87018a205a5c3d0db292522d625c88b4966f01d409c499f933e353259acad7114e2dc254ac6a90d5a2b6a549c3350ed64c94a3e89c305ea0c64a824a7795ca155c57849b78cce1c9a1b9c48114ee166406292910d422a4c2e3890d121e3e2c46e8373148a26dc05b9310936f26dc6ab4a9381c2281c6ac43738b320dca548d06915e92a3e9d48af490df21bc59e855316692a2e24c849b14ad29de0058a6f8b6a269a503c0d314ed0fd619e83f48163281c0584a63a4622732513c33b1769018e30f80629393129480849a198961a3213fc48f261909c613f827093374c7496847338bd61cca4a2c54511f9242e1b2890a920b0d6462746c7a8fa1b1a481c0c5015122861f88e48907f019c89447ad83ea485a3c4c35f25fd01be03790988c1b183471147758b2e447225ec6951335036e2a280da822b) (q (ReplayFast.packedGroup 6 0x1ea436f86f30dde2d742109069211e21cc23f8891167212ec33e857516a5001642c815b01e600140408b2b049a0a0c8128b190a622c149488e0712fe27945af428396de3e8c5778ad716920d049488c790d422c6416b83691182225470d80b714ad09360408b7301022b5c5a48c1714ad0206126808116462b8c5658341050625ac1a18a4b093a0a4605b834485072b8c0f68b310e92292a040c24d01022b3c57382830a622bf41488b4f204a2c441678369117e3e2c8128b112522381c4bf93bd16890a461929122850709340408ae7159e2d2c38c88bf06820a0c5a792e118f24a4458886a105ae515405989cd2ae239aa141cf7f256902061268291050609342d392e525c24a443ad8e0713a202042dc897f0b26133408092b881031ab40404283849a0a0c148d01f15890a0e12685a706820a0c2dc8c7925c24a4430d86d70d2a1a5c04685930be614b40708eb11d1611cc6ac42838d5a052c57a8bcf14b909361268a4b16460d0464a8755166109367d1824d05062b7452e834909a10a0e0a580e314850936567814b169d085e2878d1e821f021c5a04005821e03cc0028b4915de085c52b824d179a2dca126ca57067e169c40d86bb0aa22d242dc8757217258fa10bcaef16562d2410b8b73179a295a10bca5716de0cfc2d385b9057a4b8458c881b0c361aec06882d7169242e4834963f10ee3e2c410889d117e2d7c148926a800b043c0798217000a2c8c5738a4f049a14c457e8323068e0af49308b10842f043c079800515ce293c10b824da9622d3a10bca4f16462d2c15e8b1105ae03446f841ef87062b8a087c0f3067e325408781ef16562dcc55e8a570696085c2988b0505b60c8c9ea4217957a2cac5b7941d036507be079833f192a169c40d80050d422c8c5a7895b149d043e0fa80f3067e169c0878b2b14ae085c5b7853124de1da4582881b13221cf45aa86a10cda47d40f78b1905e21f443d68b83272107be5a4859d21721084a328873114a237444881ef09a610d210bc33f192a2dccaed95411631043e079833f192a169c0878531000a26445918b4f15fa0674aed832316220b3c996410f81e60cfc64a800516462d3c5a595db021e2c444b382d72d2d043eaed84e28177479c110409f8746004400789f881173bcc79683df19b900f66fa8a04800b03cc002803d092a169c19f881b09061a8474c808103ea169c9a0833f10361aeca3f8571189a3a744c888190c36173404595bf1cc6164c04f841922ce55b4266896d0a79027e32283b30c9a4264120408b83ea169c9a0833f10361aeca3f85711322313474e85310f9647d4045841901224e4401084290b2604042ae408b833a07d48fa86450766090441e9390807b0cfc01e85a710361a84040c92d13b100f619f85a71036206401e8e9d231627342418e63028a173474c403d892a07d42d3809f0116172c2e98565067e206c35d88190c36120c77d803d028656fc10c8fb1240a1e04010923a807b0cfc40d88190c3608044e68da1042e398c01e8e130e62164c3c084cd04b203d404088d08117125404f81f5067e169c40d86bb103202ec0a195bf04323ec4432802102021f44214859305fa1e742e6808a8177169c0fa833f1036206405d85d50b1a16dc087930903520d7c2d7410f939a085c0fa86bb0c360cfc2f48bff0ec625cc09e84bd2a6a0c64141810929be0c0205dc33f0b4e206c4e68e63042e02ec06081f51032186c2e687310d9a1e0412c8bff021e0c0414183191c72093494694d9124210c2087c33f0b4e206c4e68e631032173439886cd0b26085c1e086bb040206d4337819d03c602441fb90992102090407a921d020a26540548661098a00fc308907d110640cc4338925021e369c6d2865f1b5513166128f0f0a22375204fc1f5067e169c40d86bb1032186c83a889b0ec215ac26289730baa12f42c684ff028656fc10c95d7013e1e7404544c58ad60cfc2d388190ec2206c35d889b20ea07d430d85cd098a050c27695bf0b2606742148019015e252412082fd0f3a40544ca8645138a3b5c7738a170151131619f881b0d76226c83a84cf078207d410089cd09fe085c2629081034e39f42d78e0306be46d4a6c94c6892b0cfc2d3881b0d4212c424a8b21259a2d023e8c1f506be1f42618d65b22a649ca2aecd9b1cfa3a8c2ae8ea8892b125474c4a058c8a406412049d995c64b3457a498d96ee0b845614973883a18fc20a495995c62bc41708aaa8eff25cc485877f05be2cb2496c7010dd23ac2218c5d3096252141d78418853339f468c84311d31044e14c8ae281173af468e84311d9d0016079833f0b4e206c35d88190c3632542dc80050eae407c522849d2cb1001619f85a712d60c6c18c82bd0b5e0cfc40d881904b241d4a6a8e9d0432050c1418301036a080473e8e031b3600fc83e8883110a219c429810f022603d400280f7071242040458dc700d232c2079c0f310b328b452a40f382b603ca21dcac903222aa21b7c0d324850d16068958281e70dbc21d8b2f16d603cc5b88a5b169a0d241a28adb09a302dca39434594b62d345b8902516ea407c0698af31be23ea416e8b0881e72dc45978a5b169a2c740798adb016e54aa079cb4d14b612740798b4d203e2bca079c33d163a0d1483880f2887710ec2688b4713b225644258fae90170d1c8df44d186de) (ReplayFast.packedGroup 6 0x3e549298a3682fb05f457a8a450b720d8441986df084212141b7946482fb49240be919708fa2de42dc8361084220cc36f908e82fb49241b483490b4244cc74c86a1085e05f4126436994b60344070940486ab2b0416a8b1c86872b0416d8b0885cb3f24b07429187062bc2131c7a32189093614c87291cfa19d41d14081804e0014040824d159e0a4455a834316464c845a7834b04c60af65a694f9117e3e2c591834b05c9098e192853125222bf435082db057a0d9c05988c1139a2254452810b04c50d0e126829116462d2c55a9321169e06cc45f834b1f160b969ee8a4e852309345918291149e4c845a782e506da2d32148c24d159e2d2c5919321169e0d2ca8c88bf1efe496c5a285b711823e541488b4d26f62d0c2af84c1274d0a465919321169e4a44359829085cb14c494886230d7e06fc1aa4299895a56ba126c24d1596292c05b9321188e2cc2126c24d05320b9456d433fa7ba034c43992371f2a1b7c40886a128c10b96990833f15b90a6614c824d849a0b942988ac706464c8456e834b14864a4431186bf037e0d5455482db27a90b9612682e50a624a4497086230d421afc39e81bf06850d5637a8665033a1eac9c781e3068b58ec8cf43438cca305c1a58325148e0d0c1b382cd05b64ed45204343864a22fc4608f8b112a22946ab80cb0f56290416d817117d90b96126932114ba02dc298932116164a4431186a10d7e19941a482bd037e2b0c242819d0f56078c06585f4849b4c8412682e515ba2b6c19fc36d14850b961268299a6420a641a5951911823e544538c1714b50a6652e892b16f10936126932115ba290c14c80b3188d0a669709291139a462c14c8e7d095a174c38e8acd1d460f74754424d849a305c1724291937622fc7c58f7f284206640ce82910b5d0b961928a59059e29041708e6b265a205c18042cf859e22fcae482e5148e3e8452442cf9f163dfc9cc94210f1a0664524424d849a4c8452e932116ee0c9494886b306920b3c4c693d4859f0d24990941d27260b5c16e8b1f16161e243de8290849b169c9908bab049a2b7456c834b0f164bb492d8ac712be25844b3833b20ea23b4422884b1032206c56881b30e7a1d8c2ce85491f5a2aa43f085fd0fc6042c328819d0f560b34a3796b4849b2eac12682cf2d3e37fc4b342cf982e296215ec97705b62254a86424da642297405b8349278100f601e83b681df2ae42c28ab68103009c002824d159e2c8c57380ef01010936077824d158a291405b8c4715e90936077824d1662292cb048aca849b03bc15e824d15ba260c52142bd81de0af456e8bcd14850af607782bd016e07b416792910d42386c4498f8b0c4e2a42167d51116f10af6077801d14b903be0778b23159e2b9c52780d129ce22fc38c40ef81de0af45718ac51256291215ec0ef057a2b2c95f8a4a857b465c0774209ac7e48e43d38baa81df03bc5658ae3149602dc59785b903fe0d0408f8b0d12d602a41a980d10412560c596849724964de42728b2481df03bc5798ac503fe047c57080a906924ef44f28f8b15be22fc298811327250a462d3819e81df03bc0f982910c462b6a148c0ef068e08260f985a91f36188c52d8b3f016e034424b958283e71bcc89e40ef81de2b6c56c81ff023e2b2405489e52496108c56340ef868e07cc23e84ad01de2eac08f829114b5047e4728f4281df047c43b8f8b10ba3fcc45f8369041207fc0778a5a84132f9c21080d9289d07ce2d485b90baa1c6445f8f8b023e2eac8368e250aca3d0c59f8a5b16ea2c7424b80b701a20b5c424411fa77a511c52481ff14b502068908b4e804f00140ae8027010245145b58b470b4229543788b0303ea0d6c19880f316da0d5c5da8b692b564f7406988771fe62f5436f900d2a6a58ec51840f3abda047a040cb4701022dac576815d000a009c52a80f3179a2db2079ca550de22c0c57680d10b420cc4a2482cd084241a4242887310ee21d48478f9511223fcc42286df08ee4ab44bd8b5d0f0e142c0f980f316d107ce3a388130fca1a8493f416983424ab2079d623162e2bb41ae94e11eae2f7409e8abb29523002040c15d000a4514013c0f302ba02045a3802715aa2dac357835b14aa02dc0b48b691836308c58b8abb02e20824a9c889282d31d1c45e4027810205740028335293209641ad8ad5168e1c1c01396152b524ccc55d961b162e05c431185b525224b8474e8a550cca43cc35087ed016e37f46fd88971c02196c6fc402781020574002833529322b54194825906b62d1c52a80b70b6a4a4497086a10d7e1acc0df81f3162e0bfc1a7824902d22d4c3c0859d004e07ac45d88e3251507ce56a8b4714aa02dc0ae8081000a24c46238b6c81032b54576815d168e001415e80f306a607b419481f316d6020458b8249059e218a040c1f316d616840408b6d14aa189ca40906683e70ca40f681f3162e09245058b6d13d2295215ecaed15aa2d1c5b482bd16d603cc56a87471da62554167c89920ce295215ecb6902ba00140798aed06a607cc58b82d325b609245ae8a6f16da1e341aa895f10e622a44138d5704520a820f9c329066a07b40ff95a316da2aec0b892910d42295499b8206814b0c9c11282cf28324cb445f818f1f1622cc4618d57014a1e540f9837685070c94b46424d8b42202a079cb030de22952040d0c320da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95a2d0c1e1237a4ff22cecdc71d16145c75a45858ce650c22bac5432a5a40c223cc48f01aa11e22aec4a9102915462fc869d120914663c78a8888cf119c28c44b98a9a12e2296d5b70f91142e3c58a5889db1e2c3cb8a8689c715145ad44e18a9a2baa269caf315de425c5624495892a552453b44d18d821ca2262c6e918a512f646a877722dd12e63c59386893b3e544584497864a2b6a24ac7712a411216364948c89071b24a714369a17e0da214fc1c11a6d06461248191277a04c414f4435886a11fe23f965d011511fe1eb83e307ca330a23bccdd27b20f446674435ad26336a218c04f074510be6748f4b03823932211c0770275100e3218064817745ec05d438f8136192c12043778d8a176ca3385ad06261bcc417863d0e3d0dbe502902685830c54160416b91de117c0b58830814b0294032436786ce23cc35c86cb0ec21f0427b436d83fa3f5a1b4d0b52542118a1b3d3c511e616b43b986fb09ed0d56213802a869b227c85b43438b6226548e787a2867f1ae436587a285cb0c7c11982ca85ab1b2cac942cf8caa122438a42bd83da1c649a59530855f0d7c49c42aba2560b2a0dfc3410b6a4a5c0df409b8bb64dc4969858701350a8648b906884db176c5d090c70f72100a08bd18d022d08be18e89d2841314f45518055103507ce3e092c883df0b7495141cf90e24ef20cec7971635044e25d84e081db0d2c944925a81331e3458a4081906620c48fd864326a21f14290931a804f1bdc9b887a5280d0006000815b004d00b657095231489008e56c878b15a500165ba878b16c5000601380050102000419e9321005a2cc41ab8b230132292c9248b2f0b42108424280d327ba21cc43b88911fe612e45ea84770dbe0ea49c78b2101da008c0e74099a4922cbc9908b31165a292c2d08099055e54fa052c35f03320bc431a95dc813307d41af8bb51f522be2016c02d26422d3c92482bc805b044c0f78099033a168419380a5041252cca2b8bab290e16dc2b3873d084207cc45f8dcb059a0b540169073156507ce45a93a6814b0c9c2d0834b040207cc23e8421067e25a45249457290e583c39e86a10d4a4df40528a46833b07bc1a5924914b62c7406994650842121443b8ff317aa11dc36f83a9271e2cfc91c8bab0b6e159cb06819d24d22b020cec67f28c21adc0ce82aa8133044c0f781f506be02642d08f852b96068c4a6960f0d420cf44a490991f7902667d4835f03ea492452d80d328ca108424288771fe62f5423b833d0dbe0ea4824938f2a6a575cadc8b3f030602647de8b8906861c7498941efa6422974242842124922de42d0834901a65194439887711223fcc19e84b917aa11dc36f83a9271e2d0407683ab039f02cc5d58fbd0b6e159c46b8536839b073416a902e839b2abc16d8af682fb1dbc9de41138226073c0f781cd041236640be420986da29220f7c34b064e16840fa82012bb607bc52c89cf16361214069842128ae48dca43960f0dd61a8405285df160d07beaed832703ea534c6cc82cf15ee51942ef884310e5073e08985a1264229745bb946529a621cc7c58b0b1f2a22fca43960f1b961cf435082cd24a22632089d3212492296c242842116f20d2c52d811301a61b7c91b41cd8eba22fc6e58fa9121505f61b68a58822707d45bc8b7502262c741af95db2b962b0445f81b282270d243c682d71f064a04065896112ce0904455884b031e0e3c1504001804e0014040800116462b9c92491971699043e36187288003009c002808100022b8c08783831661043e5258ae301a20d4c9248b2f0b4216e40708421090a4f74847963f10e621dc36f88911fe620cc25c847706260c6c1b085a90b26043c2568b21075603b45d580b30f6e1ec451f410f8dbe2b8c08787250e4e267c73181cf0431043e5868ae315624b0c13640ef83de2cc2000c027000a02040009249045d0006000811324920d240778af515e62aac5229025064e2b849a6946481df0d240008113041203440be832701de11f4256842128ca423c28388771f161b7c7f988bf06ce07340878ac2839b409446d8bab00464cc458740ef82260004104817d064e03441a485a901c212142109465211e141cac18f8b10f61b7c05988bf06ce0b340778ac3010e07245a0867d1ae903be03e85b9204a396446d963d0ada0734077426d832235020bec0d1069249245bc8ac10b7240941aa817d28c9000600081130cfe49241c18af3148a16840f9847d095a0384572842128ca034c43b8d890ba63fcc6c383d108ed07cea718f810d421b7c1724001822619fc0008af5148a16e40f98421090a5194069936f10ee1e7c7f986b72b2e2f52000c34902260824068867f036a1f2c383833d01c235442428d4d095a17342e98d4f04da175c49395830002141a136c3dd07d20f446a48c5f1a963f0413690ee841329742dc9025241e2924104921514990826210847f0411044e9248113045f0e0c579836d1489044e9248113069208bc57a8af315e225645558a450b721684a69885f03662b7c57488c509ca4f5c42e8ae501664bf2117d197045d093616a8b1a845f0d2452d8b7916ea2b0406885b905c241a40bec8771f16227445f836706120d341178b1d0dbe0092089d249069205f41b48af315e2044c57085a1064e4f241b594d30e7a23041268ade86d30384a3688fa849b) (ReplayFast.packedGroup 6 0x14ec29b913b024e0ea420f9366891b53fc2e2890d1f164ef455743ff9cb632840e48e8286f312342e4890d121e3e2c7ca8a4101a6055c1a78b1916f6335c5c6419f8b7e0574500819f01522d4423c819d11963e2c7bf88110cbe1a920cfc32f04b202041ad944b13b628041ba819f12420de41ff88d51dc2038c24a919487ff53d42d981a7097a156c9fc82391fea01c488585e10bd654d47f6853d0daa0ffa25ed2c70b9224347c5880b0f2a3a8c8e98e9886f32804197825901020d6c0cf892113b6512ca7a85b306ea142482b8819097a1ae4954827d04de17a40d389cd063e0ebc1e0845908a6156cab48379258e392c5bf8f1b1e9217646f146a5aa462c7a32fcfc710460d4458c44bd897a3b840718233a32a165c5aa419f84b202041ad832f06ea28044ed8233245609040fe8ff5033e197c96385c9121a3e2c7bf88112a465b6c58f41a78b7e15f438a419fa89616cc82b8819033e4aa413e933f034e2734a7e845308b21a646fb8a7f082e2982119c32f04b202041ad944b13b628041ba88130cbe205411994a704ea4b1c8c385c90d322434ae58ac28cbf150c46a8ee1022e243435293490cbd205696391871f9a17240c4890d1fbe3e2c4054813a89616cc82b88190d964614954876304fa28ec4e684531d323f7c246481194ae49ec52e480b94825b6c56147edacb630c48a990ed217514162d5826b04f2018c8d58e3b0a0909fe25a827f1d311f8e56e8b4f1fde2de23e8cf351bc6143c78d41f9a3da07e23e4d0051c5d1f161e78f1c8f7b1a8c393412182423a323dcc58924e11e8e3fa828887eb07d41fa46999d521a64658479599625894754478d848208f431d8bf48eef39ac5118ea88ee70c7418b95668ee35934a12448d891a123c533476f959248a456e475d8a121f0c0ce875c8ed33a64aa98d588ebb16fc2bb8b511eb5067684e819d16ed1d5e25489b70be215745de47559bb6145c7884749891e547a39cc06b01291cc66f185171e351c660cd809100f51c5625a827f1e690e4675183911d691bee1749594827f0c7409f43739b0e3c7c2358f3485eb07ec874422f86e62b6a040d3730102005c11789ff05e9189e2f285e10f910bd617a832f266611e44a2862712191bae2a28b428d9b3e2c35dd3bd16311ade5a094b3161d1abe96385c68d4b29449a48b58845f4dcc500822e8d3b034c90746978b8a5a6c8c493a3169519b659a8b488cc317142e4859b0d2d08be00b8081045e189c48685090cda198450f859b0b8a123c8b746279f16189a336c50920ea19b234bcb71094a296a34ad07504f508be9b980810a12005c11786271f162434330866f0b365a6c9a48a588cdf123c52d466d81c204f42df857716a2379c6c380d320f108be09e85bf20ea15dc5a88de7045e41e2330d2410b8e166c5ba4627a77a511c52445f9865e4cca17ac2f5065e545418c83748beb2c949258b0c84db09b4a3e876b12fa17be58694b3166109b6596826d20ea2c922efc599097109b62cb924b09722c341368b308b5b2cac5658b2f0ea612945254551962252cc5a74479962652cc5ad4081810202a21b9c86b16e102069b980170102005c1b9800b2d5a11e42d685f90b3615442ef95092be5177e09195488b5b002cb568a330b3617d223cc01706e611e4330455186a6483c979447980165ab41b985df14650dce00596ad06a653842dd905b0dbe0684313837311aa2a642f74373a88e21dc7f98a330b0211e2040c37301021544a8485df0b5a19861c18a5c8b5b4b1c426455181c2031400585bf0aa2048caa4827f096a27ea2a8c66f0cc10dce3bb800b26fe02042a885810b2e0dcc374848d211d15462d684bd232a3b82040c00b0aa216cc2dd94e106ba19b42608d1127ae048c2238081201519b600585bb14365384336866f8b360d4c06c92f3273e123c46a466d818a19861a980d902ae3e2c486865f187221ac5dc465f926e2dd232dd1d500c9192e2f88f728c4f16ac3bc839d024624f2089c32f022517e61c18aa68beb0e0c5bc45df8b36165c1c18c3c8baf166c2cb8b588b5b0d4c2f744e1895254bc1ca876525f6175a24ac59b0b2e30e21b9c38318750d66252884c850f0c9c2cd854520bd0a06019883a802f2b7c9b98017050227fc57a828715d652cc5008ae0850f27fc57a8373050e2bca162c95f10e6243c4d492b2850f166c8ca8a4485030a040058ae715d62bbc17a93a3121a3e2c9de8ae106b2092c90c89ff15e90a069bf8af30b362bbc4ff8a8e82a741b4162402d94265a7a00bd373002e29c45228ae70b5a16642e2890d1f163ffc0698153201e562200bc0172d5a2bcc5228af10b7e00b456280c5276e5334b1384e117de15dc57480d305021d146c1402dad5a2bcc196909b15d2048c24a859b0b8a24344878f8b1f2a5a4439e82870059044e1799448802f16fc0898a7115e229145778ae70b5a123c9d1859911ce24344878af51f163e549de8ae10bbe2bcc26986a91866005a2efd075045f16d42ef4113845e2bc426980c512064edcb1384e10be6042c2e2890f11da2bcc0898ae88aa31544a2c45f38b36165c5e5422f95e241d42d885bf2a86291457488fd121a3dfc2ef926715ea1e341178ae08bbf269c2bb80e101a6361a117c2e7045e241224ac49509c1176e19d94668baf17c470545ad8a12138457842578e72)) (q (ReplayFast.packedGroup 6 0x2c0a9854302ca152c54a849505aa1adc0f98add163e073c45341f3833e19f42408bf082cb002c5a28b6516c6085459341538052001409190752912002c0f985c516ca27cc58f41238052002c091914d02a605942a68b4b16ea3fbc24d916e82cb00a45384153a0ea0012091c0050b7e048c0a9816502b9054e0918a270009048e014800b000a41d4a4485c5121a243c7c58f95091a09fc9de829516c900160cf80290016096404085bf28160014091931d02a6058cb22826d0a8a2d0c50a8ad084db002c5a28a1515a5058e2e2890d121e3e2c7ca848d277a002c5a28b6320c62b4a091c029001609ea002c029033e502c005825901020014772812316622d940b18b5b06920a1c1068b7902621dac58f412384b202040028ee50052002ca0585bf03e6150c469833929065914091835f04960bac7d0908d24321d7c486894d24f22ffc3b885c7177e505c401847d2cf23104599412380161254091821595a60a0c58a41f384b20204772802900161714486890f1efe3e54a418357041a4e640938787178e0b5424688c915290016014800b033e502c12c808116a200140f9826d0b8a243448c8f8b109608545b28add069242bc10693bd064a032c0938b1f26561bec4c64215833e00a412c808100162d4400281f304da502c1a58295042a364c9c392f324da083214ac00b092a16642e29387121a06747bf85bd16c107ce0148a010eba29c20b1c4e316c9048e2a284788053096404080291dca4dca07cc5c5121a3e2c1ab8d93270e355ca21851508e2464a014c5bf02ba03e4014819f04b2020409186f72bda416c818858d0eae1d942ba4123833e03e483a80290a86058c5ba8ad916ee166c196812320622d8425488b129663e544e58b1a824741d45ba859b0b5613041628f950245058e014854d0152067c014855704b202041ad80f920ea16ac2a184c102c659ec59f8acd065a07cc587824b1f420b9ca8941f38b3609640409525129a048e091944082c71304a1a85ab09c103e60cf802901f2175c5a88259010257b414a8ee081f321bc254825901020ceca7d86c503e61d8c35191cf29b617a2014c5bf02ba067c12c808100521bdc07c85ab065e57b4089905b134651240b1858d26e21b0424c863d1c2e43641ca8a288933058c37b872708a64f5a014c5bf02ba03e483a802902cb0964040824b05ce05942cd8b792b36544a0b2c2e70496096404085c5121a243cabe8f9516f22b74a1e9690805341d413f80290b364c1452d402984fe00a49828a5c82c71bdc19795ed0226416c4d194490b1e4dc439093df27e6385a07cc49904f500162eb85c502ca243c1ab8f951b264e1c10692f30c5e0014011832d13ce203c0b186a70c121cb445c8471232603e428a84bf22722d8224cc19f04b20204af685bf02ba12640b285d7005105965bb8b7915ba2e545ad40298b8a24347bf8f8b06ae510c6ab93992566049c3c38029260a11b4524816514b109b6593826d06ae2cc224cc19f081b16fc4564295a32a23520cfc19f097a103426182950932140c5a48b2b166a0a1c4a68b551f164cf435d4503897a10342618499291216b41a4874c893352245b88adb165e12645a6440da6e612f40cf840d0152140c2cd850514ae14dc5aa933d27662c6459d81310942424a29bc945121a3e2c2fc86ba8a0b067c25e840d0a0602a42fc859b0a0a4b1c3a990931591141609890792cfa2b22281c0a90a06243433096450a964ecc59f45039f164ef42fc8b1c881b12f40cf94e12a12103452b8b7116e64b1c414440d881a140a13fc35704fd10362cd92c70ea6171c56e890f1f2a335c206450396b20e345bc44c384b20204772819e897b520c0cf4495801615445a2440d95a20e362cb93a885ab17bc593419f833e0b54a448295081a243c48c8f95109612542d6866d13762b6c1c68ace892b0b540cf9489052a10344878f95121a3e2c9de848d04b223dc040448d96222b244538b1c852b002c5a28b5f15a60a545b1440d80161a5a1bcc349069e2c3216ac19f00161a5213fc34f163d07ce2f085e305a9069e7b986fc833f067c2df812327ae057412c808104fe069c1bc854303e640c21bcc5bf2896067c9eb815d14020964040812304fe069c09e80a913b641d424683790e2a07ce1ca95470a061634261877903e50de61ad832f06ea28044ed857b072a0de42068739239a3f7c9628504881b28044ed87950d3206249f9849486f352dc83291d30c2643e4418427f84b202042df815d13b6067c83a812304fe10341bc80a8881b150c2d584c12a92558404e868d0d32554213fc5bf02ba28040cf944b024609fc05487c3027a0964040835b065e0dd450089db20ea123424a840d1d45125650089db1fea1672206c40d04b2020412094f50f2a46ec8e992c716fd10368c38fcd03123f7c39c869884ff16fcaa4827e86f345bc8a691890a9a59f45ba41a78b5613042dd913b2b6a10943bc876510421f044bc419f84b202040cf83630b7e057419789db28960dd40d38b5111aa50b495685bb01a620c46ac800727f653d413a94c6834f16fc94c85bf04b202040cf815d06c60cbc1ba81a7092a16cc4ed8a010b760de44188ea30a4244ec2e185b323a610342218deb0d3112564ed832f06c6415c53792e10d9615dc3b1827d296e1f044e696ab08a61164620441f8b76) (q (ReplayFast.packedGroup 6 0x3604d8027018a00c4006801715de2bcc522832b0b36129480385c70b7a16b424686a1121e031c5748f9500fd003604d808101e6003203fc80f0e7a16fc070869d2bc201fc21f8d7c81e7009c06280310c62166c5828a57065603ca006c09b018a00c40138b7114b6511c2528f8b121a49045ba8f570dd20032079cb05091a2134a23928716aa11f42ba84a110e6150c24e8b3a8137026ca708005004e134c117819103da166c1968163183603cc1b88b04832318c456b416386e22d7a079c35308e21a5458c409b81e6009c10a80f3013602a2079c0050af5026e96385190b5a21342cd822e804f026ca708a0b0152009c5459623027a038434e8d3520f2183c0988f8b23222c72013c09b29c202a4199835d2b52282c12b80050b7e03cc9b886f725a64a3ca4c80270f0e1e7c3f987f10b1a161c0fe80650e421b0498f84e102c615144b782a315fd03ce04d8a0b000a15ec002869d01c2026ca7080a906660d74ad48a0b01e6073c09e94a9032234d46a285b301f634f42688131087605c455741cf9836026a079ca5b148a166c2468b87071e294452781f11499026e199800506ba03cca5681bf14de4b840ff834d26e21bdc281809b039e13e417f863d047e553c0f1434d81c21a746ac40f3800a0d3407980c5015215bc2bd434d869a160c19995ed01524b4c2c3949926e20014583819f15ee22bcad182b32c7653d455680fb298d160e199834d29320b34af680a925a6161c9b88787000a160c882962b163622bcad182b32c7653d407d94c7157d160e199834d2bda02a4969858729324dc40028609163a22bcad182b32c7653d407d94c715810d36002834d0af7005c5848a470b3628ca1a6c57b042b41b495686df042a0d345798ae10b36404a1a6c34d27de4b04a098ad8869b0d3456d421594b629645228a4314920cac9608353042915ee054856f81c21a742d685190ade35f42bd84a909c221322bdc5bf0af640c46c3456f891e146652d910514b10ae615c8a0c88f71b3448644378be212a4230430f800a291a0d7c5090b7e06ba133c00b1646592405b85992622237c4d9420188fa1cf400580a90b6a0ca42df88a50402042c4e69669099a2c02100c77504ce092458941f18cfa12a421b83950ade2784209806d131641bca5d957881f742fc90d814e81071464552407fabc24bc42b796d6801b034c25282011582275c579897129d2423ca23850719222d3418781f10b02160c439887700fe020cb1380b913d63fcc085885508f6003428780fa8d2b2b844358ac8869b511c068835306990da617790c3253e1ea43b6858f10020da42b795768cdb01a409d41a993da06a232fc599016e197a330c32925c21cf419a8249277a54ac43980b3114a27340858267059a526232fd28b28224fda19fd2e12522186c83683670d720cfc3c0857709ee094c82482e5000e15cc8538d7327d62732317c0d528291346070869d245e2b820c8c0310a961a740c88ac515ce2b8405b95288323511c439819116222b2495f8b1c83230d4c12481912c0a2aa2151c2a31625082633a84d0821b491c18c810d06261e9c4fa820915461d9c40c42d1862a5a3a0c8c2d1032117f63b085fc8c1f4ef48348ae083230d4c0c84609833e2dd207cc59b01f117e658d9105163917be5cf8ac08bd344145b745d996f244145bb45c5827a09fc0ce87c31bd204c458f84b91635170e19d957d059a11e22decae715de284457945ad95d62bcc8828af08b572bac5718af525da2bc22cecac315ba3f6c5bb41ef869207ba0a9c54502a516160058b5e817747ac05d457f86be458a0d4c33d035112feb5784be823f56f408f4575a3da00022aec00b16891546360855c88ff150c23f454b8e92000229bc86f2ab51416a0580008a070cd4a4c44e38bd626c2086c7a102191386a44800084af1784399408184b20202083c10704ad02fe11c80be82830d7c0a0405b8792016a261c59f28d50ae618e82b8897f15b4602403b8076183a169c2d3049257d4a91402d8a9a00b225ec913122224bc4228713135a1f8224cc127059a5652101c329069e092416995232a5621cc05988a5106e273410195de891b395c4a244818e9e591a23cc34b118d0b9e4af8873121e0b9c2e244718492541c9de440f84920b4c93543f59f163dfc4d7437f890e0dfa1c7c35301b2121c9cf433b9f163dfc173d0512885073e6108317039d0b56324911a858b123c53e42959bc23ccc2878f18850f1bb43728a74850717842c2426da4523ddca0c421584922892106cbf50d3d067e2a6819e83f3262c0a741f3871610e20e7c6f7071e5aaa0d7c54d1535067e1a78131120e15fc1064165891e034c9cf41538b2e251425d914682474f3c74740999b8e3a8c2888eb480532d8404c8b64800b16fc0ae8005066e096404081f506b653bc9fa8275043200a49d58e5e805307e42df815d000a096404094ef13b60fd2002c19f005209640408005024641d40b2854302a64b4c2c6934e82cb00a40cf8005024641d4a44825901021bdc2e28163121a243c48c824b13463e2c7ca884b02ca073c6e5942f1eea42bc166873d024e032c6109595250a576408e942b0ee606ba0e7c40f1645059683a8b2f13762b6a0a9c153001645342a68b4b142a2dd20a9c00b04da2d8a091c00502464cf4002812320ea09640408ee50052) (ReplayFast.packedGroup 6 0x34604080c50666003452e94b326662922062c00d01022974525834b01b6296c2cd80c51206294c521800b2d62295c06881f1149a121c15440d18b36003452e830f09022942062c08101b6296c525859b001a29741a5812f14865ac452b80c514a214241738f95114e293c06880f8825f292c06d8a5b001a2974187826d1492166c19180172bb6290416d85c3117e3a7a06dc00d14ba292c097890314a6290c00595bd01b504be0408a4b018a4b9452840db8296295a062c00d14ba0c3c1368a4906960c8c00b85970a8a11e478b8d93059a0b6c3c386df13ba2902040c0c5001a297452c830f14b64b042cd894d0102255a062c30f002e031409780db14b2067c4818a531486002cb5692c714ae3e2437293a924f6032c7d5858112be258c4b29555024e22947f988e108ea17241d495f32a9254bc08583ad0e7a4aac38c8a40833f29640cf878b258e295c0d5924081b7036c5298a510016165cb5693a914ad036e0d78a5114b2165c4a284bb0f16243406d88f108cd03160d4812f018a240c5298a4b14b2290c005814b14ae17ec52695f306fd06a60978a4b14a2296446a832305ba165c23c40c5818a04ba0cfd6ad06ae067a062c0c514950656447819483232c8c2ef8b2c81a307c490340c5a5da2962040c3f5299d005e00b8081148a03141ab8af30b360592062c0c501030384a36819080bb00345bc8b0b25822dda00bc05d01a24b940d4808106ae291400b80a9001617ec53b9304802f0d5c00b96ad15e2177c57340178a12005c00685aa835303442df81a92352073c456855c839f034402e81a90102511c43c896523524b94a5793732d5a2d2a0d4c35300ba03442df80810352294c456800a83534b942df88ad033f29642ef8a4e810303442df88ad0351017602e819f0102073c2f99194839f01740cf88e90103003457a800d06a6511c7c5890d01024d2461e40818b2e059202ec05d081a034202ec00b01a202a428281a906ae12e404081cf15ce2ba44cc8af1093628842a284bb0c464a448209385273e381448791930c521a84349879100ba033409588dd11da10b40f941cf8a0a46a43759286810314140d48357001602a40408a51149e291452389450a8a12eca5692911e62243c979919314861a84113889511da10b410541a9801a2d3c57a91a914b903460688aef033e038c06280d1833e23a40068b73033e511c43b8ff301a20d6425285812b41067e5228191870604be0068a5c818b003457a40b5801230ba04dc73d1ca210e2013c0d30f661084ac48513112100360069372802b55745cf400d801a026c0fa835d000a02d40138015013600340fa8a4716122c1406989c90d421aa49e38afc813700540068027018a266c04d40c5825e031494886a114de02a40138015000a0034162833306ba16fc5638b05160e15340cf80d30cbe2bdc19f8afc825f001400a8a46818b0054013809b800a2c245638a472cfa2c1200ac00d06ba005404d81f5016b06a4531409b802a4b84948861b14de02a4006899b06660964013835d0b7e4b1c04d84b30dae2f04703908d2d560ae415d911b2c761f443e384de8137003400a8027258e29bc054899b0666096404d80c50322073c0da9499059a4a4435092e10e7a07b4069819f0a9a49043d989a515924c144878913025e04ac194830b112a2294497826522e202d41678280839f0034013963104b206fc0e781ed95b2198458d41cf833e2b247ed8aae83234a4435c92e10c3629bc006899b0666009c1ae85bf06860d9c27b8b510f0215dc19f82531e6a032c1728453293a568c0b1c57322f103160068015004e4b1c94886a125c21cf453780a913360ccc5218a59033e4904524890f112a22945be929b1481026e0068027258e29bc054899b06660d742df8a5716de46240cf80d3067e2c6200ac0270b7e00542ba8272802b0ccc12c800d004e0d7404d89032c4e031c0fa80091fce08649638c2f0d424e047ab93a5002a17e44c08608813716cc1998259001a009c04d95ab258e03ec06281630b361d4c5218c1b02ca0d3c5644163801a0cccad585ef15b50316013800d258e538401882590b7e2dc452b8ad7157a12349a4817116aa0da423d409b804e031404d8163094a166c3a985c70b2a2b620b1d0971485026e01385b3013600c40628333001a2b6c52d8b75065212940b18191121a3e2c5be9523163906462e485c70a86155c2eb8b3f09825524a97810b0e7a034c169841f0f762c720b1cb7515b616ec2d9833304b2009c1ae80fb15823f6c32b868d297a1854a9785d716b2171c2a9874b097903165b88b6f0b364b044ab88e10d5d026e0138519018a026c30485f90db22b6c199825901e703ec2f7409bacfa026a062c5e916e1026e8828ad880ff575c0cc846e802b07d419896891fcd003603f809b002e00340139483002a2bf480f8b048137096401385bf00fe00548f680c4802b0034b0a8335004e16fc9ba80150b62415c2f687a517b60384963869d037e25ec6c78d7d2c2e34f48848a390c8a12d422991fd1a8a4ba46b883c1122a34d203fc027013603cc2ae859900fd03ce0068a1b0b7602a204dc0270b7e026c2ba80c58966038434e8d7c813714240068335004e16fc9ba85b120ae2f6c07092c70d3a35f422989cd09d2361c8c4854d229a21ac578407f80161614529835915d5)))) (q (q (ReplayFast.packedGroup 6 0x334a167ccc3079e3bb2162cf691ec21c3c7a242bb876e48f4322808c84f709ec92d42a991ea1472151c4c10992049214dc5a721b90a06756962f1d5109fe21e90fd036109ee47a851a84e70cb4a14426d804e04ba134c5e12a4d099e83a8b04834f406c0d3426580e2037212bd6ad000108ce0d78153025e0b7401381aa845f0c0473542278c2e1874394421f88be000210ac04f074d082e2048047074905e626c8179206a07b20e8c1d10e71045626c8114800b00145e84207800a0a6a101c00517b908060028c0683ff00145f141fd800a2b520f9c00515d907b60028558839f001460141bf800a2d4a0d7c005165106ae0028b02835300145ae419f800a2c5a0c8c00516d906160028b6682cb00145b54153800a2da20a8c005167105060028aba825f001452a412b800a2f4a08bd3e70762104a07cc1f52bd23ef2079cbf504850006002800081d700147d9800081b70d8c8ff40d18c324d0a067c3132359033636495c081931b149e990f920aa23ba062c0c50efa1f5476c87d71ec5031639e89090faa3d3c3ee8eda816f49744b3884b2725026e22791ea811710d423f809b01160f6c77e409b87ce5982041cc9d1cba03ac686408181d2351a02ec0051459016e1a589c0804f001437840238372016a00bc32b0492541c0a8400d89da020a005c0d3150900160068005001602dc584400b8046009c040801700ba026c062859b00164efc24785c7143a24644ea8ac88017009c04d80c500ba020400580a904da2c4424d82a8818b026c013805d001a2c74a0c88bf0e22020204dc09b016f166c01391950101026e0068b2f0cde0034040805d002e0ccc1ad8b1d004e001404d8adb0652549484f890d16ea171c2e495a90bae545c2a18185173d026e01383510046003400b8903277e1e5c270938480bb009c040809b00ba02dc2cd848f0bed02de013834b001a2b6ca8c88bf1f160204b6d802680bb0204247805d013600340138005002e2cbc56d8333016e00c400585b32b3603ca05bc00d0cde0034199933316ea239c013409b802e0d7c011800d004e07d49df84e10a962a0c2e3405d810220a4013402da9662c62011d2c70102009c006809b10522dc2006d0e100ba56f402e8341004e00140408017001a002c054802d228a140c9709291059a1a8435f86b300464b9417780c90eb6141423e85c7121a243c7bf92290ede080457b40238016003401184950b321712011c0170a0645140058005028207ac13d876111361a8c5fc824101963e0c011878b160d008e6ab8f8310e61e2c011889516960ca49d7402d80ba020400b802d0d8e4a449728acb0d42099a016c081004e2c8c24d8599001602a40168b2c80bb0d04002801700ba283c0df809b160a2cac56b80b7018a56ac5cf8abc818b2c6401380812a822dba05bd61716de005c5078ad7000a2c14013959b157a05c416f92c7000a2c1400b8081141e2b5c19481bf004e16fc4738e13015202dc25a952f2a925b6c39e810b04d221ca05bc0810466009a04dc08101c6009a02ec027000a020400b800b0aea02a402e8af9160a2bf42cc8a21121a244c7bf892f24522bdc47393892b3639549598b07037e2b1c3c986e12c2a0bbc356950b0135017602e80b7001602a42ba83410b6a009c0028017018a0d6cb0a92bb0a0a4b8460880172712009a062d4b3161902de05b805c8137009c28285c7121e23b446e890d1f16020400580a9068216d400b835724ea4e7c72a833b2886068c06780cd0f2204ac28a94fd23261ddc55b898f01362ad205bd61726e5017600580a90aea009c05b805d11ce2dba05bc00b015215d401394b311ce2c6a02ec081001602a42ba802700ba005c1ab88e703222d2c56c959b0b321ab405b8abf05ce22544bb405d801602a4013801706ae239c0c894ab1695009e2df815d0102009c062805d001a16cc0028b0b002e0d6c19980d115ba56a456180fb173d0176006800516f24fbc02e40d1801a001458580c516f20cac0138081002e07d49df93c716e61a842529006818b16fc0ae8005002e02040138a0f001a2b7458596ad16e6031458f80d10b2e2d6cb0a820316ed0346006827f02c90316040800d002e009c5078add2d5a2dcc00281bf06822c2c06280a901a2165c5ad93cd2c2a2ddc06995f715861674346952f0ac2552439e821f0216228a068c081001a005c0138a0f15ba5ab45b984a5000a2c2c19485b30b8e0594487830d112a57dc06840c58102003400b8027141e5ab45b984a5000a06fc585850901b6165c5ad961516ee15349208913122203144978845158649546bc87e681b702040068017004e283c56e96ad16e612940028b0b065206fc2d985c7121e22540b2830d018a034656181712b5a081a062c913125e24347c5801706b60034176819903c230643288ed11411009e0068005161602040058b4f0152166424d85c7121a3e2c9de8b1f004e17643f185dd2c462cc2013c00d0102002c0548b4f0b32126c2e3890d1f164ef458f890f1ffe16fc0ae8599001a585c0138b7681370e2c216809b02a502060408017001a2974062835b06660344529800b01b6296c2cd80f90ac64ea452b95a903e2306c5268117090e3fc207cc59b001a29741ab830f14a247a44a689571f163dfc47089b881b7020406280d114a6002c0068a5d2c2a5ab4528838d14ad) (ReplayFast.packedGroup 6 0x1e3c20642e794060b9c76085171da90b9e28782e68a2b207c372825e8053067401444f99f6e529a256c4ad09f1119e233808a8a271e2c4a74507810e122c283417182e207f2282c08702810c6e403880506361c9a281c5711b9113e62b291c889ef48f41634403894e41ba18dc72f0805033e18d9591019d13b602383a109d3168c64c42179a26085c68244e19ce63a0c1e28e9a87bf39c41e88e6c82030f7c08043e187c204021eec3dd0201021e0438100810b0214080448b89160402244c4890201137e2aa81008947128c08043db87b604021ecc3d902010f961f2810089bb153c08044d38a8e04021eac3d502010f4e1e9810087a30f4408043cf879e04021e6c3cd02010f2e1e5810087930f2408043c7878e04021e2c3c502010f0e1e1810087d30fa408043e787ce04021f1c3e3020113463298100898b196408044bf8caa0402247c48f1cc1005e1a78016816f0d2c05b413f863204fa141c4a905050e3e37684c485770af415d427b869609ea172c05f071d034632080d08417185c105429b853609b215bc35f05c902fe1b180be827f0adc09f42ef839a0bbc55844bd958a2b7c3718ae2897743bcb54808a8973185c21844b39756585401843eb9756059c01843d79a9e30b469542bda5ba0d32143c3d7020109c687884c1170908de5d592bb006105660ac92b283971e84a3b418d8c32508a0b7ce1f0a1e14346e240c59b76387c2888e8880f307d4198835b063d01be1438a5680430084097862500a240641f683eb214205b42ea40218002014432689f120320fac0378d0107da4c9c0e580792c1605bc2d9818d275a0c8419c8027004202b48aa814f02b609c435095ff046e400cb219355018a2cb456c82bd15e106360289019072a1894037818d09662a7cb134271867209c40a744b38c9a27c41f58d0100f20372037c05109660004223845900f2029c015864d0c4a031c49f90b51c7201bc95e81090872132c2ad9500896740641f5864d13e229fa0b6c64d00f205b2252c3950001020672e808119390a1e14386e914f1128606986f8893b4c2481342a585b61b9c152437186e2022a20ec64d0c820b3a1c5c38b0201022e045841d0201123e2478e5c893732ac0dc8e32891f1c34732448da0724784240c43f1a2111fe68481008837187484443ab87560402006c00d14a50b66a1f85f081db29b45328a6b14be03b4534424d99060b641268b2c85b30b8416c8b0c87170e2c9758cb3079e3ada19dc41b0676040223ac2270749105e2358ec8859f105c167810088a71fb40804389871204021a3d3bf00010c8619c87fc82a316cc96f931525ed04060a8815b164212345a0810108ea465c59f410182a211d47ce8361161e04042988346820305447ce81010a860c844158eb506c22c3c94892e10c36169c1b28b3d11b21e3c7358bab05fa55c471a87631cc628ec293848086430544970873d1f3a0d842dc836508fe20b459e878711b2251a080c15106ca3a840808b3d1f3a4b84948836111b239ac17e95711c6a114c000410182a20c843838100868f0d1c0008afb26ea506412489bf15990c861908ae5232e2cec00095bd167d11d65728321949a4c8c526848d02a2123c5d88475175e32541908fa6891f2934247815106c644c4b3f8b3e88eb3ebc23a88be891f2d04246ca4d26462b34246848f167d1236193848c892b1b249f644838956120a246ca4d091a2cec00093bf1b2a2b92247c001091a56f49ba8bad091a4c8c546448d81c62932243c48d1eca121c7b8448d891a1f343ec8f5a891b3d9c3e78f50890f1f4c7ac4481a9ae38da23fd2e1019204043f5808c82af0554acc815688f7162460e41398b6e28f2064c8090e0e10b4086800101921b1438f86650ce203249e994670eb60c5c32d40c990121c1c216847b019204e439440c988fe169c33e8139097e1754064800088ff11fc38b87f522ed11fe09c872908f71b14000413990121c1c216810d89560002080c5a91cb240942dc853125c24b94948875b096211042298593139a04044c984cd0272043223cd375000111de3f8853a88eb3e2ca328a7288e3136401d446f87462e2c1d04467812a02740368412837706ec0ba8205110224a4358443b897625344a984dd25ad10e60399172886b2c1c5ab874f16e910b60c2842182ca107eade8000875b0be41d64231863a08c21acc5b100010d0e02e812e867f396c2878db686770cec1a1833f06b23342206cc51188a30221facf6d1d5e1c2c74b43c18bca26221b6c23d06da090216fc1ab02820b7c0a9413ba632574c09d42ab86be0aaa1d6c33329310e3e3199142871b33e43848cfa858b0b1454b870b0e1a3d720ecc66903b10e2e75c8ebf079232da1bfc67f01390dc634389730d19097e5b9838315dd042e644873d02160a246408c7d09b2097a1a9c6cf06a50a7e14f8c611a8606e469d429f853e31740dd8c5a853f071c14f436986d239040dc8e0c86d3071c0e08dee86cf1a6c230435986860f346734353872e42f21a8ce131c8a587c649434386760cfc1f183cb19a50cfe1f383e50f890cee23b93d907d20f4c789430f87f643ba145c28b04960c02185c3012cee0c0a177c1cd0f0a2be2173ca171d8d0b76202868c859f0b3c8d38fb91dbd08568f3828b0c3a085216dc6e517b10b4e5c084c2859f469c16783db0786)) (q (ReplayFast.packedGroup 6 0x54a0b5d69f12ca21e4b6d812e81ab0354000937502c9035606a81a9032204bc06994b3256e067cb11815281ab0d0c00093bf03e6207c15d815304da07dc0d58747000252e409793bf03e6050406a84e30d6a0d7436480e10a0e031c6aa84a902d507de0cf881f0576054c0d4812f04da035420781aa816b02d456b81f716564c8c52b40b588f2097c05a81f7184d02d60fb8b2b030a000411682bb016a2dbc9ba8ad720da2c6416b82a11f462bba12fc1f716be097c11682bb016a2dbc2408b1924964b6c1338b54890306140fb80b506c23e7212fc81f03ee2cac000825f14ae5b6c9918f8b15ae22fc50794f916e107de0ad8184816b2dc45958349064e500c52b402d800216940fb84a7005a15ac2ea847b12e900b600081f7094e12bc11693750b4a589c19e815b016a17542c785b71ebe00b41b5c1f506be3ea44da402d8062138401640b583ee15942b585710a8612bc0fa800126ea589c19e815b06d60d7c7d480b486d708b401484e1090107de28a80cb095e08b41b595c303ee1b7c7c3436b8a2a0d1406584af03ea08b40009375018e4f1c35084e114ae2dc459583572db63e0cae8832710e63e2c3c385d31f2a22fc751880d06d6373c39e82cd10022dba28acd590a2a0ca2270c4e102f514560009375045a05ec0ad84e1aa9630d2257c22d0a2a1c0407083318d3a362a0fbc35b03ea0cc480683812a6a58ec7de821904ea07da194c0d314ad0aee116801700023ecc15d82bd06520faa240cb1916be28645aa43df87ce328200bc22d07be005c23bc1f323f204ba00bc01703f9080e09e82031b8d005e00088cd02ca0d8c15e81a9025e11dc02e91991386306c37b83ad0356067c069940703d6005a23bc12f264606ba1efc22d07be2a2c1a143df80024dd40b282bd035207cc1ef835d06c206bc0cf93bd1f1622fc74943df83e604bc070815d1eae588c0a094a90c5e067a19accd91e363c8c2e983e91e3d0ca61d58e8a85f715c49ca422d845a2b740e28b3100024dd45bc967f14b908b60e28b31264629720e6c4bf1e7507160ad8190836f32941e48e7082cf13841ef83c707ba3a0205bc313224d016e06483430002520c06493752b4e061c02d82cd02ce056c23b82fb204a06dc5828b0b016e2b1a0dbc00126ea03240db8b9f15ad06de19182cd173e3efc56e416780b6056ca41800126ea2aa40648abd059a2ac417d9025016e2b0a02dc05b0002569ca419375030e03247018e6b038a06dc0e18ea91c6e32c4320806b0d1215c42538dc90812163c8948ffa80b7059c5589483155a00049ba8aa90652032455e81cd204a2b0c891805b155507360e68e6a82cf00049ba8aa929062ab40648abd066a585c0b38375155e2b0c1ad822d155511de5588acb173e2be2228c46908d6357a221cdc70a1e3a2a219c4a9095d041608294be881b589c0004295852a1d54288850d1bad0e261c4840d0a22145c6b4440d9a5e34b2200d5b70fe2446c19d43899ade36142878d3285b7031c00041d9999a0f1466c41cf99e6057e1ee8ccc829b05340af8d75079635aa0afc3e307a2359a0a6cd731ad20f346bf412b99d633cc1e88cd882230b6c5eb402584c61bbc01240e58e4e1ca424a916922f60b3a06cc40d0a321e2c60540338a9e5aa4284854f0aae154c31f854d1c06409c8ed800f01b2592c0198c9f18da00fc0728c6709ae03dc08881ec81cb00cc31f9027001e592c64f8611007e406464691db18da32a48e8815f01ca04ac65781d9195a1fdc13e92910db904ae6468c5f0fe23f4c38d8cab048208a40958bc909560e245e240e5806618fc813800f2c96327c308803f203232348ed8c6d195200640af85e30c2a32b426a80e5039e0764657814d21ad076626a829d0c6e1cb44ef893b1fee24d481d8751072503966548c9f291e3154219820517662edc2f3946308ed00ce31f9027001e592c80c91db0a1247440808e751a92389c01981b901ca178c0ec8d0f02ea21fc01741d98c7e409c00c81cf21ae114400041cf888610a2072c7f11c4e35247e9871b048239dc1148af0806700cc73a8db91c4e39ec30581b9053a18dc0308889111640cc475817713be1e6c12c8e790e5618543fb878081b3153c31f902700a640648ed855723a2154c2a684c1196204040e78aa31fca03942008db91a92389c73d84fd053a1fdc06c40e59fca133c284821d03b207f47018033040a354c7188f6d1b8203940dc82ab81122a0403041d99a0e342c68b855b1a09073e2a785570c7e2e8c0e780010fe21304b678d1121ca1854397842503b23f4a0e7c48113ed03660e780d9055604aa2adc1ed00c2223c47f45538a9e18fc2a996a90aba447c2ad455d8aba0f941438c9e8abb328c0808e6e8ab7156c14685548ab7389423d85b708aa45ea2a9ccb1020200042268e7c8a9b15342a981dd0a9d15662ac8ca307a639fa2acc3cb07ca32822abccb107ca3a622aacd01025d154e04e854f99620f4c745454d8f9618fc2a6911322be32c40808e7c8a9b07742a68cb085cb057c31982e50d222224447873f234915360e981b502020f943e58e031cfa3a6471b910d08024744864871d1a3235640178851109e40cc381817505ca3aaa2a5c4910d0206122a3c27d1325151603691288a6316dc688452788f64772254c4a900011476030829d2229146e00783a48a33) (q (ReplayFast.packedGroup 6 0x31c1f2954904c2105419d90b5086603a469c854b04b90986aa4807d0242155406180c70b660ec44c5847701160e5c22390b52a3614ccaa28783095e384c0d580d31b2e09846bd44af81d234e46a88d551a5234ac0e386d288ef01f41f792cf086603a4694858109ae06fa219ce1302ca06ac0df825d01a61d3c34186dd1af50f961f2842181a6353212bc1c5068502be0ad82570685029e05780a720010f2630e864e875b122ca38439387d20f8c65142a5994e3a3c1f28e9a826f0a9409b438f894236320e7c1cf071e30941f08f50871f0fa40808f06839f073c675438587ca0f2c1438cbc86f71a340028fd28407145410143758ba60b3a1a5c6e51e4d0cbe124868d000a0d8c7e9838510590c6eb14831a84934164002868c8403056c0e2c1c5021a0d5c11641c583d604bc08684a90402021c0e282f5070607ca100c12f08fa50020f5c10d04021c1c216826d086604bc254847d038a06ac0cf80d32a460cac124887310f220dc4b281eb244e054cb0181fd2c0a07cc90883ad0a0904360868233a6420574af680d4821b043423b41ff9dba3af41e38ec8806700cca5a41d986963de494041b787563c72089c1d9036d005e00b81ff022605aa0ffc421046606bc0df837b02a5068603982ce802f207c00b41138e0e10b408981af02260af40df83490466217c0a9411383fe16ec15e835d25a60cbc089883106ea1e1c1668141034214dc0df815303e61d1426290692ac61f920d0c5bb20b606842a8800083ff20242dd82bd03fe416c96981a100021b741038551025e038429b857d01a6360a0ffd06d057a07fc0d781bf02a60de442f43858c7644bc34242e59a1a39740738d46851f380c12ec14102e305c40d54193825e12a402e416f82de03120c7c43f009e13acb25400d801a39a20b9c3170626078c13a81e6822316948aa40db8c761a3434492250072036a005c5171b6d00162bb8e99001604bc2e980050cf617848af8617011f39f474583c51d450016005812f0ba619ec00290190c2e01660ec851c800b001433a867b0cf217848a7403f99fa0404786400b8c2e19d433d800b007e12d402c9019010b07642924059993638fc0808058807f19d433d84b50016185c2f081d522be00fc02cc5d31c9d00fe71f83c51c85002e2f0867b02220a3433c86750016407425a86130c2a45dc0b084b10856001430c86170bfe06d402c8eb3010a12bc65d8cfb199a322c66c8691007e475c43e88850e0605cc81b818f2415021670180671d1639f4735825d078a00fc0bb8ea3110a580481b860d1b35016603e8085095e016478683c91e51016602c85ff03263af47048eef23ae21f4381808f22063c3c147868e832701640b083c91e4e3b2470886330d22475c43e88850e0620e481b8193031f0e4c3a0838e822319e433d8675001606d480e86130c2a186430b85ff1c06063c1208d591d5a39f475983851d6200fc172811081e315cc83d400b801619d4002867b09de12d42e986171d7a32ec0808ed6801713bc07886750cf612d42e9818f09b6184c30a9177000a185c33c855d2d52476c836800b09be0a4c6f344df8b12034cb20400b896a26142c282930b12590426f800a8b133034b3f8bfa8b0b37540808c768abb19d433d84ef0c2e15740ecc1d907a60404777455d896a14962e9851d985230941e48f1e89df03c433a867b096a174c30b85e122be034c6a78d49078a352a078c6750cf6063c60f80050aee186432880cb26d220cc36f81df00fa03c443089330e2602d226dc0050c3219d433d843d225e52640ef8345016d118e84c8fed08c5099e31b851c832b0a740ca41f783ee3bc465f83d31dd107de0fb810107923c420fbcccf078a336a002c1dd0aee186430b86150cf619e40da8e03000a39bc74a855d1d1a07dc4a58dbd04ce365c27785850c2e077433d80050aba15dc74681b50c32380c73786151d2a07dc4a58dbd04ce365c309814308bd099e26d8296800b00140ee86190cf600cc75140058cea19e433d82670a4a44bc3ef96a92232174c0028eb08a4b5aa429287df23a2074c12095e72039099e0ee86170cf6099a0dbc1b71d01161630b85e30bc215747468ca3079239fcb5490271722477a2c1c7471525036e04680db225d160664f80e91a9115de33a8577016915ee1ed8cf88aef19ec2444575886213ac1cec5e1073a00648134271832e09c2145c28b060515be77d8ce507c23cea2adc56f0ab60f6c1ec8cb88adf3ae465b83e11d95156e65983e71d75155e65d8ebd07b63b3a2a9cddd07b6374a0cac7990c6e06544a0454f8ff61e8a2a6cf4519f63d841e796a91e4d146691e916924263f1228ac51507860f3c666451599b20f6c777450787b20f8467044e3a2d248f441a44e1950200ba257ccf91e4a0f24784442988523bfc1f48f0288530f840808f4a81b303645fe439d8bc60e74214448187ce3cd223cc1db0511103e2ae8e711d1a0f6c652433589523f8217ac22d2b36050216bca0f0001099e73e8e8b079232c212fc12b066a0f4c1ea8f5084073bec0fbcce507923c6a0d4c4a70ad60e544f08413011601b4049898b005641bc05782f482d7056c06ac0d50405005600a81be81ab09b423b816b045a03541a192d3115e4dc42c3963b06661b6407d9643028253d4a634015835607f400081b5002905ae0d4816b1836) (ReplayFast.packedGroup 6 0x52067c2bb065d02fe0f181e704ea42d205dc0150b4a18ec8848f730dfd021600a85a50c76069a02ad2930029010e021805519c60f64678405587c20f6c79c404d8bc20e92021cf0519960f9c77c4009881a002419e81f50286086402681aa80130d1c01680150086066419e9469020e0024b5a92cb002a16e48f24009802a015419e946906c616e464a8043033606640fa8009254a420407c886880ab005419e94690b72010c0cc80bf2c4e4a944344043802a0cf40fa85a900aa02ec00093bf018e589c01685b906c651a49e180430012041c9b2845527d202141be8124805b00b400a4043802a00049df80cf0176010c02a833d0b7251a49e181070d9e1154042837081cb04842c940cf802a033c15e8001277e00b2067c05502b62eac00093bf057602d4a5980e3149102ee00a85d3081a005402a815b01760bf43ce804305ae033c2b2856b01ca050c04140e58dba04f453d90791b99033e00a805502b602ec17e879d00860cf40fa85a9019e031c9e385cb26ee11142ab40cf83ea060c2ab40bb80861034067801503ea02ec2b885670ada0cf42d480c7278e117410c8c2f0d7a164401e804d01fe0b3c14281aa819f00540fa840d017615b44c985670ae2010c16b833d040600544a883bd01ca12dc0a18fbc817700542b8856d067a02ec02780c72aad010e00a8043019e02742b596190819033e00a804300aa056c06785710b5d033e9f4804303ea467c04b8241047a01b4206801506c60c6400d93e900aa056c09289ef0ada157c27384f50f3a0bf43e1873b03fe0014351901c8087015419e81f5008613e416d80ce820b01b48b94043867a010c16d903c808707149f4815b008601540fa81d703b604148cf90ef037d04160ed81d7038a4fa40ad804317560154082833d03ea02448b9811b037f08f41b181bf100a077e83b9478823707d411d883d063e13ec08d81de838b00549f4833d048254cc0e296b483bf1e7417341c5802a54cc03380dd153e467c7f68403000106fe3ce81a88087005402a81050b5216dc2068043054614e431685d4820b005419e813d020a52fc2db80fd107a5ad48f28240835f0dd400a41a9975604f43e182e68323174c00a405580aa103205dc0150ada15c405d40c18832114a02ac01500aa40940fa835f067a41240a181910059021600a85a908823fa202ac01503ea0d7c19e904900aa0004aeb93e90f5a4efc0638fd10f823ef49ae901b0c8618ec1b581a904460d140cf85d3227e080a02ac01503ea0d7c19e9049035e004400780c1009a010c027822100021b3c06e8247230a015416784a7010906be000833d018e06ae0fa92591f79067e00a833b08fa097a0c9d347002906467ea86a30d863ef20adc15b002906163868eb082e31a34002868482cb3ac474c84691d1505760358aa082a70f3c653410f8cea043a0a8d35327fe1ca20a0c61d011504d62ac812f994a0f3c740410d99463a341f485592d523a3a07dce9919620f9c1e78ea92d523a2a074c46908d639946d88d4681ab33e47a083cf1e49005600a812e815b0f0c1e783cd1d7a32ec76e90eb220211e202ecc9d22a2351a013c4a920c1005e1f48e82802b000402e8015103e005c08682bb06ee054c0b2802703560cac06980ad03de06ba056c001015a07f4013805d002a1ad440f82bb01aa5b14836835d018e2674a1982fe815b0054000805d002e04341bb8165065a034c99181af01aa41b4af6826d255a067c0f981ab0dbe0d3c900401580ba05740c880e902ca000401381ab015a067cb6d838310e607cc7ca93bf05ea47a400a40ad815a55040a940ad804e06ac02e81c501d205940008711129a47a40df80ad03e2122c0698ce5068a35f2074c001115a0172061d05d057102be045861306e102b60ad80d502b601f40618001015a031c12b8d00815b056c05780ad026a05942b181bf01f6009c0d5874f0002030c03e833300ba08047cc815101d104d60ad826d018602b40ad81410ac204d42b0848b0841050606180ad02b602bc10386dd01d2064c2be40fb818602b40ad80af04da077c0f581f90ad2081c36e80e99aaa03a474a40c3815a056c06181df03d615a40a0815b015e150c1368185066600042d994cd01f605c4701418585be06140a08165035606fc0a9859f0cae160a0fcc15b04ad07ae0ad850483bf02b40ad85610a09030e05680c30ac2056c19983432b460384af683b08187056c01380cb015e030c15e8165035606fc0c8922d1aad030e0ad8027015a01f42be800103be16cc1999627029e030c84c8071068615443408a3483bf2a7c4c980dc826b071425a412180e63fb2056c12102b6000405694cd068502b600085b302b6009c09080ad00fa0ccc09a80fb051d04d62d9833305da077c09a814f1316030c03892d91705077e17681df009a42d496793fd1706118a0efc2ed22ae077a090c15b00fa0d0c1008a7e815b00040ad8027066616cc090963b124220f4070835b03d606140fc85bb1fc602b406e80730a720a8c12e41f982b607ac0c280e3045907ae09080e106b620f40ad802700fa0ccc38381eb2bda10b41d881f90cfa09820fcc5b30676022c0398395207e07e21d8c707085a0d6c01385052b5209860cf81ab045a581c0a9412182b602bc09081eb02b60d0a12ec14f016654ac0cf4121804e01f42aa81210286))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c2128fed02220a1418a8274822308746808a431496291c3718a40802706440fc82192c96012c0e7846104160794007910123c2153c30b87ef033610a41008111130e09d4b13859306260c5c1688fd9002645ac33f918f05de1a746a3443d899a115a218c201043207e4253442f88a63762214c20102d50796100857303f20864b2581e4876b10942138065076a00aa138c221045e09c21e1c4a1026e362a15fc22f03fe07aa0f2c21923c2064416481e50ae604f415f8f9f0ffd0e861e183a11d7e0f9c76143a187aa0f3c765427b94d2297c536827b14c90446088963b07410446b1d909901ba49dc08843a3888a45ea164c42917ca0b240a9437d87460df2214cbe507462f941be43e38862154c1f083e71ba10f2e285822c81f706441108207013a03ea0a9c42907960f8c0a944299e763c6c1ea8ce487c70f341e543c3996e32d41e68cb8874710f41e183d91d050e76843872686870e5c12b404d809a05dc06a418f82ee01340c78cd519be0f34676418f831e0f9c1e78f20831f3cdc1ea8f1482ef06440268cf91e4a0f4c7a940cf819e08b20a2c1c501eb063c25c404d807633e407a8101009903d62bd8f40809b06447a9403b80763a940268f088073080411781cb084a4bd401c8064809b185c31f804d26b60e8a026c1ab0c2e5aa4815822f001e0e941108375087e07aa01dc651009a331407a8ce907c6337c01d8cf7229631a40a281ab087e0e7480c8f6d192e05dc284822f091a164c6f9852f212a31d20a2c621137a0e8c008800f204227e40a2403b81ea33a41f18cdf00763db404fcba3073a192491e809f204e003c1a1439d835610fc54e403b81ea33a41f18cdf0ca21cb401d81ab087e406464b81770a1208bc24685931be614bc1148c7482ef08dc909851118e900ee07a8ce90fb2194481c8c851f86133c80c8df3007631a4810822f013d03d607a82211f8603d411091e1190a181c2958c750a523db428f8201045e1424328845718ae406401b8c971be60184444903302ee09641148cf721fe1272114c7cd04cd03d60c88cdf1bea318c8b4846d19e901360268428813f15d4827404d87ce0fa432880f51e5e01344ae842f12ba3934909923d204237d46f28f6d089e360403084e11a4501361f483e701ea3cbc117848d1c2a071c02681fd0982164c21f839d013d01367e190191c9a026c691822f0a1206ac21f859321ae14bc7b68de5053a0184445888d10da214c87d802f1b463604027804d051903d61f381910452142411085290a5647847b68ddf1c2654ec80c80570c0e071c723829d00c22224445903310da05dc87d813304b2367c07a89ee845306444ae8e47094e08642788f3f1bea2f943ef91691aee377c7b68f3d04520a743e68af10a322c6a253d029076e178428d442987ce194421481911de9125620389e287bf0be4402437d86fa3a3a1e5c3df1e45077e0ef87c2805300a43e183ca890756545f0848282fb2c9c0be8b0c823b04f408e82fc890756545c982c6826b0d7c1b6410d826a043223dd6a9025f15640978f34803b2b6400e8af088f30dd46fa42678e5a099a23bc8410fe204e2237cead08c73aa43848eb088bb18ec0b8401787a6005a229cdd50786378a21ece6f1ce60f34736443198e231bc1ec8c72878f33bc2838cc886fb39fc1e38e6e80c7018c7398e9b0202329a143c2872042130411781fd0b260e741d18431001e0df2143c847073e278c1d085e126b60cea10dc22f0435029e14380a687131a741c443c583560e1622e858f03d507de0fb838503ee0f1466083c319a10f2e7ad8f4907963caa1e2c1f7079e0f6c775405f80be221a106c0650d460832143c28707c610f2143c3c507960a1c77643c59de60f14789443d814e0f441ee8ee8886738c40dc8ca886fb07f41be801128e910b654380e318111066244848b14ad10360b8837b2b3d05161178144814f029c7788eeb079a3bf2053c0a71e220f1c79640a787860f6478e4015814e0052088c1110029036e06d801488073fe400a405980b200521f5c50300290f96b5f8014877b149c00a4025804a005217dc2fb00290ec6256801486fb13a400a437789da005212fc25f00290dd6298801482db05b400a436bad3a0052131c26300290d9e6e4801486bb125400a435387d600521a7c48300290d1e23d8014868711bc00a413982720052199d33900290cbe1a98014865b3e7400a432ba7da005213fc27f002903ae075801485330a6400a431f9f660052046c08d00290c667b58014823f047c00a42ff89ca005217ace3500290bb69c7801485bf543c00a42db9fd600520d8c1b10029088e111801485af36d400a42bd9f2e005215cd6bb00290a8e60a8014851f2f7c00a4275ad6a0052136d39500290986862801484bb428400a4257a17a0052123c43d002908f68008014845f16dc00a42218abe005210cc56d0029081e2b580148403159c00a41ff8aca00520fec5a3002907e62b8801483eb16e400a41f3895600520f7c4a7002907ae2ea801483af174400a41cf8b9e00520e2c5cd002906fe2d480148357169400a406380c639c41f08ca482bf073c00a406387d2057a022cfdf0f2a011492b824b00c5069e126822e8337172c00a418387e21da2090c0150c8e169451d836700c9046e3c581d8820f420c5ba40ffa236401412040f99c4a) (ReplayFast.packedGroup 6 0xec80c8e2f03e20b6c1478051238e57e415e8df526c2118c19442db836a0b4480c8c7a85ab40640da82d105aa189463d42d5a2b6003c00d9169045e0e941da8d10854b444c13b9116848b091415242d180da4582143d12901150a160ee830284ef004c13641f7882a07da129c1ff077909161c98481194908d62888228830b3a640c28ea88457110c751422586f61174046421f8c7e05c210ec5e52ab1086e13680008433009c00981f10976009c00981f1014e0dfc0fb4217804a1c12106c047012e01ac04e81e1207247840d581e5006208dc9ba90750b4107ce25881f183e6000200cc01920990796110821a83a3022c143833a82ff06440af8169ad52044a0a6cf8f040e447a09cc0930f6904b61f982be81d711b46ad40a588d211cc6ae402582d21a0407581ff0272029435081f505fe08cc01380010d821b24362802506a6038434e860f10e63e2c7ca88bf025a05343ed85f520fe041a0a6cad916362bc41158b74825b0de40968ad927262cb2096c379029a04b49c985f4825b04b456d416982720294013800103ea1b0401281a6827300040b581ff05bd02ae0ff9004814b07d40e88673004a1a0401380ab014a05ac12640a583ea07443398025015604f43408027014a04e41808db682730744339816b015712a415f816907e502960e886670952049c05581ff02721ec405240ab83a208340f281f1024e08cc0e881f50ce6009434092230cce12a400081ab05be116c7b9841107f2050c055806500f605fc45b420d846603820f8c1d10952087c0f2c40501d50746254872882ff1794265825504c656720a6c78f14922c349918ac8825b2b2c4a18ad081d70b7c000402781d6009c0f88000819308bca0f4027804e19f40648013095206fc15f81eb0b1e00041418f5f025a48cc178814d05b61e0c2f682531fc20d7c0be833b03a24fc20bec16d201201dc165414dac5218d2096c01305d60c6a073c15b149502861f981ea804f009c52e8027095206fc06482bf006252cc524402782fa05fc0a681e50c4e083417d858f0cfa004c25481e518820e641ca81ab019200c4112802705da0c6c3ab835d08b209dc39582171786039c11a823b080202840da84f881430bb433e8013095231040648031107a0b548a08401207e3e4c05080130f96380c0968d91006e08647408dbf048a38b210cc21908e2370a10cc50f022b03dc08a8e86842f19f400984a91882032401882f701ce53d420040e79a020fc43e8821701ce0f5a106c67d002612a40a6817f03ca31043138347041a26dca04934f074d08360a6817f03ca189c33e84a90192009cb1480090db5079633e801309520b6c0f281f928120834b4396290eb1083600980c9006212a4013845905da083421c816e841b34041f8816e840317c410641f9895226da0f2c67d002612a4515417f827a248433e801309520afc0bf83bf2bde104c113825c82ff12a415f80130cfa05fc045801329220f7c1f9417f802612a416d867d01f20dac310864f2d0e3884680414d8cfa004c254814d03ca07e40bf833a83f312a4009834701920fc402a8031027a05ba0f2c67d002612a4209817f82fe1914176417f8cfa0cd20a6c14d02fb0dac000414da1ee0bb2096c0130f96340c68a84711a2504461b482d0814b12a439487250ce605fa021c013008e41ec4508043077a05aa021c0011142004c023804306d60d1c15d809d233e19fc1a7814d0d3a1eac23a8729044e1c9cb14934f08b2044436f80a5059a05f49f1812d1f750446009867f0635010e20c8047002641ec1de80130fa22eaa009c19100261fe43f987fb03f208043e581e50e0e0864088895d050a010c187839d043a0f8c1d183e707c238f40e0834a87470e8c672421d843a04421cec6050c060f1c1f38ef6869718ac32e892300c10c3e00987fb04323c1c0f2820103f2064400987fb02220a141a580130ff6064479d428580da0e72088c0130ff608640fc811084330644009821903f21fec0f282850862054a168c74318fd0a1620d872883cb064400987fb03f2080410c81e5050a0b4493b830f0ade07e410081e5050a08641689277061e004c3fd842907b60bba214c42904020a1418780130ff633ca214c1f904020794142821905a249dc18780130ff60e8e1ec82ee85a307e4100800f20510a16142819103f2004c3fd8152850b07940c880130ff607e410c82d083cb064400987fb03f2080410c828503ca0e8c79d8ce507c2129c77d43a38696129c177434b87b60f6467942ef999a0f9c78342858322004c3fd8281002607e40c887fb02a6080410c819b06fa0a1424a80470bca025c52b919f003610f460742d1a1a60df2142c15321120df2009c191002507561d5834a802708040fc82852d521fbc0098203013a0b440ea867f085e0b1c05a907909463a62168c1f9040203c2142c01303f20a141678be503f208040098285059e25740f38013050a07e41f1842904022eac167895d05a204c427b8aae85a307e41008013050a0b3c4ae8e2e850b080418781f900260df210ec1f917c90796100830e822306441be4013800204440098191086207e410c8475008e054a088c01304320444844861d03220aec05a881f1f9a0b12088c013032210c40fc8152809718ec883401383f20864b25804b001e44048f0854f0416064421480130b22)) (q (ReplayFast.packedGroup 6 0x83c9e340f38c32004c0f891cb01bf07c420280f2809b02d40098011003e06d438381a30246037c742804d1d4a07bc30c90851d2211a47554123802600440da8e2f0d1a07fc0b5805c81bf06d430f80130022007c0d28187235649f409180df230506960da80fb0026007c0d2918523a605920d2d4ed042206d4008801f02463a0c14791af1d1e530c234846b1d4e4d84321823b0e0206c418541a3802219443ca4123859e07bc23f40e98e0e11f40fb82cf01d2380c042812302bb11a465041238372090a074c013036a46148428ca91c621864a6240c383de00440da805d06060c041af824b1f4a007c16780c308be4ffca6340c3836a0174181830106be00441258fa503de007c0fb81ff059e184c89682cb036a15cc8dd94c6810b126c701405d81d201740f78011003e030c0428123034a068c0c2815d016906160da8184810b07bc008801f036a021432381a3030a06d40428db101a2380c64781c3082e39720c2c2cf23621dda0aec1b501a2460c1888e030386559472e412386be38bc5d4857f047e186431e8bf4818700440f7812320d60574074801f018606f4121412382ba017400f81ef036a048c86781850efe030e72d80c31cb9061612583392c99048e0ae80e90022007c0f783ff016a123c0e4812308d23a9a0aec011003e064c0f781b528a6021489782d703fe2a848428121003610f416740e9802232c2042c1b51c5e47dc5d4405d836a093402e81ef003e396c72e8085018711a4732408583de397400f8e5b002206d4a2980c3080a021430c80e91751030e72e81b501d238ba02ec1b5049a07bc008801f1cb639742348e65225e49948428e2e8017396c0058e68802301740da8011013a030c152872702ba0d742a8920d1fbd06065d596ad0061030e152829b01e501760da80c3013a0044152801f00ba06042098395016a55b433684cd035602a40b7818505ae578a0c0c05d036a030c00882a5002603ecab684cd033602d40d581b5030a44bc380931b04c609fc0d3414780260b1202ec1b5013a06d414d82a5035610441c2805d082200440da829b054a02ec061814726a60d9c0fa802d0302056c0a1912d22fa0a2405a822d294a12f20c0c1b522ce007c0b780a8828f06d4208829b054a0ae202ec411002206d414d82a50176030c03e81ab0bc2185430986190cee0d0c8948069028608dc0c087bf048e051c14582890d3a1dfc02e4181836a20fc008801f071103ce01386670ce60602061c1b5018607fc04e40c3845e06d415281ab03d5025616390ad0582030a022c22d1f06034c5258a5914b6250c5284011808a004402381b5003e0a9404e8739012a53d42038397048201a435187c1026a2eac079816e826b06ac15f40f3826a51e2022c35b0022011c0da801f013a1ce404a94f5080e0e5c3ab824100d21f041b6853d02d500468dc801f036a0a94079841303fe05ac00f81b5054a004422f883f0ed100460da80f30022011403391a11fbd090e71484691c6501160da82a52372007c07984130022004c121830106be0112121c011048206d407986632b9a187c36487c1005900468dc801f036a0a94079841301f6004c0d5806b2252004413283030efe0b44175831704864a3451c86cb1cce0b9453d42eb836a06ac03594fc85a30c4ca7e4265a8961ce2008c1b50e72004413240f3854a0a6c07942a583de027214dc409013903ce1528085053609044e3864106be03ca14dc83f093e163c14d809c854b027430990f9053710441b340858d461f04042428783ea0c7ca5e426b857e2eac296816e847b380cb2b833f038632842878c6c83f732842868cae831309041af823f063a07ec7da8c2a822f0cec0f7819e803f0a9411e81b5022e0624135801f036a0b441f6836702da31ea11ec2a5022e06d40c4826b003e0a1c11e83fb18f508f611e858f06cd0a1e0f781ab057e4012135c63f07de08f412b842528fe460a0c4c117054a07bc0c483ef07f20f120c5c1ab00ca109421b418983160a9208bc1b50a8a0a9408b801f031207fc8028c7a831707bc01287270c8a1d5c7f04189803e0a941b3816d298d06060d580650c961a1a08bc2a507f2007c08b816d06cd045e1dd94c6809306ac03294ed0f5d007e0da801f054a0bec17581b5235657e4b13401f836a0a9417d82eb03de045c1d9801f2342022a00fc1b50bc20ebc1d9804918261934324864503de004c1fd801f24fa2e740f7872701bf0a6c134401f836a4d4c11e84270b2207bca2286d1003e0c0c180818129860ab4707802a803f06c41c0803101be4d846808a0706521284037878b003d012660981ef04ae116c9dc8049084e062c0c4802b04d62fcc08482ad0279045e0da82a503de0bb417d80650c3e095c08b83fb03fe40143ca4117822e0a1a176c1ab05d90bee0f781ab0c7e0fbc30c806505db10947b99353093d0bae0da82ed05f60bac15242fb854a0fec0ff87c885db01b48d042eb83de022c0108e2e85ab07c439342a5836a0b545fb82a520321e5216dc0e10d3a4d8216ac2a520323f7a072c22f00ee14bc072836e858b03ec2bc42a5836a5aa431f822f058a186415242c58d1609dc34442a587764064a63403b836a00ecb54822f05490af691e87df045e07aa01dc1b505a200ec22682db23c203ec122403b85aa00ec39182c5016900ee0da82d1070e) (q (ReplayFast.packedGroup 6 0x6d400885e50d1500e602b82aa805f00bc01c83db1cf900e61e780711d1500be00083db05de054c0018dc7005e37d48b48d8908da1532017c153045e03e4294851f08ae47847b384551a4e387480c803f031d000e0018017825e103c12296a9045e03e40f581ab108d000e6e3800300c6005c6758f5107aa3c7c01c8f5b03e610fc226844f203205dc6928e4f03820184444888d2066214c0ba802f1c32361c23c828e807333ac1ea809f1e3d005e00180390076005c095403b813e018a01cc00300c6371c0288511015208bc29e853b21e2131c1478a2f013605dc01c89bd1f3e00ec007901922b6017c6798c9b071a18043e9834a80bf0fa470e8d27007f394c3058205023100e6028851100c6121c01c803e80a333fc1f48f66807f00fc1f48cfd191631acb508178807f3d9470e8d271b4e08140bc4039a09e00ec80c803907d2394c1338f64807333cc67e82351935000e75180030752044c0f88dc707a6143c054822f081a14f41f289a10fe21fa40da8cfd01ea31ac24686d30215000e0f88dc7000600e401f8113009e01446ce8e11010605ac5d580c506f6017c0cb40839b8e103429e89a100bf1fa40da8114807f000c007902c8073000c007902d1e3d000e7518083000604040b4822f0a12044c8e88c6503e2087c31f8dc7007218543fb87e90d1214ec87881b509920ee467f8cbb0f96017c31b8259123a04946354039820205a411781f10226087c0e585090f9618fc6e3803f09aa07b447c8703096240640d580390022326c86b806119fd020eb25861704ba4594226808307ca110c11b4083a2ca592c21f83752d51000e0f884b103e2044c10f87cb23a235946e38ccd00ae18fc0d590192d5238fc284822f0072435c0e58f0f00220654030829d111622344368853026600bc0018357075a0222038d02b2d52003c07c964a80cf019c0d0406f80ee42aa02ec37d0322059a018c1fd006208dc2fe804d97560a8c018404980020eac0c040219d9e02b4764401f801a009400885ed036a1ddc1818301049e31ec15882b31fc21c9c19c82b6801b06d4008821d0bda179400f804d00ba00848d591af001a47ec0d68075009201bc758400d867607fc008824f066e17b40da8083030a3ea4a348071049a1f0c040800c81070e6c180405d859e02ac1b8404d836a004410e8698809307d440e401f802206d410e8794802306d400f8011009a030c06f803303de07dc19d861702220124a298687219e0174adb8301010646ac0c480e10d3a4d7a041c3012baa01d6070944c80930044026801f006607bc19d81f70c2e19ac03a804903ee06d48d594c680eb00cc0f780c3035601d415f8baa80eb06d400f804d0186037c019801103de0cec0fb86170222045c1cc810d202e01d48d9965703f6380c0e1808321320202086c1b5003e013406180df006600440f7833b03ee185c08b947f021a06ac090915d0e0207dc0da823d04d63ea48d74121836a46ac11e411783de44b423b884102de2eaa024c0c7009104460198011009a007c0f780df036a295c08886e5022e514c75841178186037c0888a4b14ae06d402d954b14b50446116810d809a00cc0fa836680ab1b9415d40338022013400f819f00aa06d402680df0022007c0d5868d032e043413884b3022219040b78113027a15cc227843f267a358c01941118d12185c0bf410d81be06d40088055009a007c08686890c2e044a086c1130c820a3c019c033175101560da80df009a004400f81f70676185c0cb86890222592c4c3804f2c4e09a402a810c82230044026801f0676037c0da8271021b0044026801f0219037e0268011003e037c074405584460154079d65f0f7103a60f8812e81bf07c40d582bf009a007c01382df018606d406f824d060206a206fc04d004e004400f81f10676199c0fb86170316064c06f85db2a7a09b40f881430672310c5d340df8022007c02681f103ee0e640da949f0186009c3bf830305be0cec33387bf0c2e062c22382010be206ac11b82e728362ea2061c16b018603460f781348187030c0268011003e06d40b5822f04da065c29e8127016a035c06740c38022013400f8116809b004400f804d035e064406180d10175030e06181b501be589c8d540c3802606d405d80c300ba0e5c60980df8022013434c40c381760e5c0268011003e030c06f811106a211ac14f87bd01c1037e026872701760e5c0268a3b0e51030e05d8397036a46ac06180df018e048206fc04d2889030e0269445009a004435182da81770134008801f02a502161268301074101360da80fb0026004402680bb03e2037c061964b222258ec320863b26be2dfc2368084818706d405d80df03e2004400f8202817706d4009868d03de0b74079805d0602013400881870176461c05a80c3056610748c183f4818707bc008801f16fe069435080e8817706d4009868d03de0b74079805d060201340088361050e184c0d18b7f018602ec05a81a59c0610cc385808483470acc1304187836a004c34680f300ba0c043c38261036a004c34681ff01e62eac02e81ef009a004400f818716fe21043984187816a06d4009868d03fe03cc5d5812389220f2a079c1b500261a34068c1ff02d50136009812301a203cc0264123836a03ec008801f03e2037c8f0820281e71a8400981b501e60b74346825727fe) (ReplayFast.packedGroup 6 0x28401e89b7050600e41158be90ed100e607f83ef007243e201ec019013a00f4074403b804e00ea031c805057a0cea030c1f11a0101561fd809c809706fc19040338022004c42389bd100d006634e80610066009c00c822d01de012c14882e12b0100fe768816e8067000401f803300a900fe01f836b003207c42f285ed0d163f8202ac019009708b41c18aaa807f018404e801903e22eac0a3803b007e0cec1db85ed006608b434e92b7157d00fe0a3809d03e211ea01dc09d00a9006603083f301c207c40fa802503d6004c0a3906d007e0af48ef808d22b6006403083f303e2009407081f503d6004c0a3906d007e0af404686f3049a0c0408f80fb013a018c2ad803b0102012a031c02501c201840f883f303ea07ac009814720da00fc15e808d22b6003c07d8474807f09341808025013a07c4042803f07161bcc888406182d60004068809d045e09b40f880e10d3a00a46328d7d0a560f3c6b8404d83e2428c38b8140809729a45358a5f05a62992023c1f102a209d40c68beb2845004600980110096013419d80a7008e025c0348020809b004c008804b009a017e0b389970051013623e804b0022004c12f404b8096484c014404b809a017c02588a100da449424f800080bf08bc02680130b1607aa02ccb2f0d562b2a026c011009a00a418381f1096206ac117852f0b26110423780b4809b004400981f1009a12c2025c01100260154025804d845e06ac0f5802902be14bc48f404b89620742008c7f71e02012c02c849300be12c406d801100c209c402696a9157a075415d406180b2012c249805f0962004478087f701b6004c01491db0226592c0278abd05762adc3728da91eaa13647b7405f80263c0400b40599e02015600981f1002d012e16682f905ee19fc0258a570576291c525832300aa3eea025c04b1e02004c00b82f11e0200a40008059089e2484a3d404b85e2012a02cc0131e0208bc0d581eb00af00a48ed80588057024c048802a80a707bc00640518e023f3c1af878c809704f4014403f807e3afc0528ecc807f11440758ec480731c5c01c83590356456201cc1eb03ea012a01bc031077a08ac0544031805200c401ac0d1000100c6054802907ee0fc41fe8c41013100a6001802100363aa473e83dd03223a8a001c003077600840c8801b011d008600d802106fa000c010806d21de457c8ad87b7045a1c9c05a841920a5008600183bb00060d143b4401b806a000c450809d003607747458ea9079a3a6200dc003008e025c035809d007200d400d80f90416078200dc01b0006228401c80352372371c7018021002643ac2bc8289099e00a46d082971e8d00a620c804909163674764825b148d008600d8003008e467c450809d006a371c1a38377035607ac0fa8043015200a401f95950d39006e8a58003008e025c035801b233e228404e8039006a00c401b80f9077a0494009815b0c7200848118419084100de00188a1006a02a401b8013227d00c60018047233e22848a5809700d6027401c80352372014c880820b0cd20ef41b980310092014479440538006025c03581e1013900e601a8003008e478481c80f9172e00e404e88a1233e13cc05481db006e0b7c02487272c52120c0ef80c4807300d48f080f900062e3c81c80471b8e0274450919f03b600e4024872706560d74b148f1b1d92390c24593fd05262924aec84828073000c04e81db041a22845c780351b8e00dc875841921c63b3a01bc4190fa100d60008003008e025c0358053013a06d48cf88a103224cd40f8842b089e00e401a83e5051e0e9405a8ea300ae00dc6c4405787a2134468f8e431c223c940ba81bb10fa3c9c3819357225d00de6938f5d1c3a028c01b8175040a220442b80b8806b064400188a1266a075c01a40519b8e134c26e850f067e390c1718e10807f30b46c3403983ae000c4508191266a082c1f28035845608da001c003032200be0018dc7005e19440a98035007e33941ec8ccd0ca2054c00980390af24784284852919fe40648138c7b193643fc1148cfc807f371c1f083e71df61f7c7a4803f26b23d1a01fc3e707c23bec01c91e11c26071c00985790a1240641148e4a807303e41db4035805e19440a980031b8e18a4322864d0c92023401c83e107ce3bec7a28e4b1e9200d40b081c11e8e018411686030e5a1f34444834b0dc240ea01cc65102a6192432686450bda339467d8c9b19fe0f643868ccd006a33f430187cd069602ec81c8c7a806b17842f6801309e24c243bd8579073e0d64201844523bd00be0178cf319ca000c0098dc7000200d40b8803b00723364038901920565aa43ef828d1936014c2848cff18ca0a74030846d111633ec43687170266117c07b814318d500e60178cf30006004c000803502e233941d480490a2a08bc07c82d90c2e444401f964b23c2597c06a9291019a322c62c82051ffa2b6456d8ad10e8a33f201acce50c7618fc0ae8cfa805f000c6e3802f1e7600d48808da1000201c478d80391e9200fc2f6864101764354725403f80e2004c4808049045e03e416c80f30a8100e600080711e36185c00993630c7a0dec024822f01f20b6429084572c9647847a092911a42033470982051ffa2b6456d8ad10e8a3d1a01ac0030026371c77d8203006a18fc80c87df051a392c7a48d7d000200ec06980388077)))) (q (q (ReplayFast.packedGroup 6 0x9c0088333007a00a401988050a6a059a001c22f02d608bc5d5803b000600340028019002e034c525801b14b24a0c4b2887906ae52cc0ab8a4880371a7400bc00d002e355c7c588bf000a07c401d8001165a310c0944017801a08bc95b8baa800b003401d8005004207d4117803b000a1f0c00680031756005c3c580d320463b9a00bc005001a00ec1178bab296610b2002c00d00760014005c0b501c62962002c0170d3a002c002800d06ae000c01d80b5273230d44b2896710f2212c0aa81b3024e006c0cc80d31481005e0058016803708bc0fa809480170034001803b045e2eac0fa87870f16002c0b682c7024e108c12882c306be04dc25081588017006c0058127001a3eac006822f17561e2c01d81f501a614fa00dc005033635c4002822f175614346c3400b801a08bc5d5878b0f0e0014001803b03ea002c0178701026e128400d85171ad900be8e292d50efd006e0fa8701026e1284698400b8f0e000c1178bab03360b9a002c003007608bc5d580e117d2006c01f9005000a00bc8e292d50efe002a002c0e1007e08e411780cb001a000c01d8bab03ea001401b403f8036000c1178be9058e032c006803b175607d401bc19d1f0500be065800d0076008611781f51f063e1c37280d880371e1c06580179f0600360fa822c800b006411792e318922fa41184003800600ec11780050af2071411780470041001600b8003007608bc5d581f50336071400d803f000a0c0c180800d0672092c0178f8f006e010410a80532ba203b2017c0af005e104c8bf816e800b07d400d803b007e07140cd8017000608bc02793cb02da4d7403082e90dba00145f482ad054e0ad4120805500b500160b6822f0062022c002930f008629fc2e04061807608bc5d581f5027a1f0c04c404f800608bc7c7804f05d204f46e380372ba241e2027c03b00063e3c020858705fa01840a7804f214e049401b883d28f6102a030c1f5045e2eac18a8313067a09a48b587bf02fa0e4202dc4870785010692282f50db900fe00b92e10c360d0400d81c5033600ec1178bab03ea018402d83710082058c017803f08cd018697081c50336005c001803b045e2eac2c78e9d1f1e3d7c4e6827d0a8e443c8539309201205ba02dd2e1003607140cd8017000600ec1178bab03ea4f2c02d83bb1da24c1c03b809880b7186c117858f0b1a022c9f38041012217ac98482e904fa09bc09e82f5021254cc4c580b10dad006e0e2819b002e000c00c868100364b84ade86bf01922e6432287268037005c001801b00321a040e2819b045e07d42c396290e4e016c19d808b02da45cc21c8645044e4ca47c7800f0e0a03241ae80b71bd64ff202dc1c500321a04393819b045e041402d401b80321a040e2819b000600ec117858d027a2fa415a82e90dba55d424384350e4e432c19d93cb07921d5c1c74017803607149488017038a08bc09e8be9001a000c01d82e900c229fc14282810169018601d8500801b08bc5f48127000600ec5d581f502c629fc13d800d0001006e00081ef007608bc5d581f503364a4400b8dc7045a02d40bd8c35064e331c0ec81231e69005ead780188007163c2c68003033607149b5800080070714001819b045e43bc78080f100b5000e0cd81c50006022c00b8001072a00a2001c1c5002e08bc5d58003261e05bc1178003261e07dc00b806100321a0400d40618076185c0314003807608bc0fa85870b1a01841e08ed109fa000c031c4a51fa5000e00b80190d02000a030c017007608bc5d58061023a0c0417e81d300ce018c334868107560edc06240638076443403140678076161c2c684fd2ae213fa031c07b0002262c9eb4061802e08bc5d580610002018c14a81930831018e01d89fd043d018611780190cd21a0415783b7071101463408018808707d40288240802f0004117813d055a0a9c15a804300aa066c00b4055845e18fc0be40178326071400b4043845e00040cd8055072a484c0214055845e161c2c684ff00de0302021c1c5067500f633f801880770714009822f0b0e00ec00c80270cfe0864008804300c500ee117803d007620f4901805480b700dc19d403b807a08bc01d8055802608ac5d5403b807a07d405a822d024e510c7c588bf00760154341805b186a3ebc0bd4055845e004c023c0f1002d00ee117813d03ea08b4009803b0676058c33682f10206433201ec1f5005a000401e822f107a58ec0399099223623bc134929d139900f601d816d03ea08b405a8357186a090436f935d104a4a444b392e702f500ee05a81f5045a1c0437283308073004c2bc401982b60062017c1bf00da53f2011c1f1057e26dc804401f837e0f0439a4019800207c400f8023003e07c409680190076007c11781bf03e200bc136802901ca148c101845522221bd4392402f83e200e4164802e807307c41224023825a027200fcbab00324efcade81f1004600e40a3801f1f6e01543b4401f808e00ec0f8801f0079011e00c93bf03e22e7419c8046807b03ec1958019007656f411981f101da574453f80bd029a019c06e4039865600640f887270dea2eac01d8233007a4f9c5dd91ab08b200e419d801f22360184076403983e23edc0c1402383e200649df8039028e10141fc90d1196239f43b48e8b02ca58ec11c8be91b8e46ec71b80231c0500e65d5801903e2) (q (ReplayFast.packedGroup 5 0x4f4731801f0f110076001800f002a0034017800705fe0144002801903e206fc20f8009057e1b7409e857317d206649fe80b7027e078c859827500d204ec3ab8b9a801f000c00a8007001a0bfc00c80fd003a003c0cc8b36803b001c006801903e20074174813d037e0afa00ec00d000e050c028801903e206fc15f91752d06010c0f4401582b607c400681bf057e2eac00080270039003e0068051003204e409240078002000c006805100420b5401f81cf006200640f88027006e060400783a90066008c01581f9000e00f438c83550e69001e0068051004a006411d80071356005420380be8057000c00682ff004600c4012805105aa57ec266802f0076003c1d4818103e200f422a8015801a014400c81f1059e00540154023801e0034018818100a20b540f880230c861bd4af2803d9b8e145c7a4846b1b1d008e00180310302003c1d4800d005e1b1400c803700a2008401f81cf05fe00940028065007a132c12a859300821e1c3e191d9272e0b34022400f803200340288e8b006200fc1fd802f004e073c0238023200a003c0f181e727fa0ba4018800d00a20b5421c803f07f607c46e38a7f20f1011e006805105aa1914010821680870034028801903ce05cc13c82f323010106001800d0eae00bc362805105fe001400c81f10892109c22282cf012200acae9804b0db900ee0068025000a57ec91f401d801a0094002822d0d3a4adc00e4031800607c400681ff068e14ec018873704a60ebc1d880d100a20094017803d267601e40504031808200340f88253075e03440ff83b100a20064032802f05aa00ec018804c808300340288020807f000c10d403d83e23f8201dc1f1021d00de0f88208806707bc0a4402f85320062013c213003100860f896288037004c4024017835610ea002c00304ee0012006c003002e056c00082772b7a0034116801b14a229645258a5b06ae217c1939139059a408c4a6939b2afa291200dc017000256f40ad800d045a48841ab96db10e621e44b292b30dbe00847ca801a8043000400c81f117de4efc242919b119e01d200dc003000209dc00d8b2d165e2b2ca818b248037000c00082772a322b6c56c937b15a1003600180012b7a09dc00b815b003207c4119869d01c20034836801b090a00842458d7c8043000c000827702b6292c8118a430542291200dc1f10dba1e7417e8d611aba122c53d401783e203e4006c0012b7a056c0548049002e122c5258a5b064e0034116823306321a740708d70801b000c000827714b2137400c94b30a264adc006891b149229140658498802f01240f8802924263c6a006c2a92505001600181f10026) (ReplayFast.packedGroup 4 0x540098365000600fc00c80130022006c02b844f089a0514948962705ea2e947bd82ba803703c40f2820b011d00668ed80118022004c00c85350035001eb3f80068007000c0504005800a089201fc00307d500f6001836680774c8c0034037ad16001a019c00523f500c69fb8006805f51cc003402d81c6001a015d211000d00a68548006804f034c00340258922001a011c0050169007e002801f016900865978059159609cc592401f82b6007c61a82ba803f056c596401d803e0062005c007000a01f40298086800f001c00040099f520022003c003000e0d9c003800b0042007c00e402180060014005881f019d007e00a83bf00ee456c046401d800e006602f819e802b000c1b380288017001452b80e7045a002cab58f8912ce1a744258a0f1f5e296a005c0e7000a295c0a58a42800f039c003800b069a00641b1801514b60d242618a5080330d8c1964015800a002c003801314ae08840068a528017004c52c4007845a002c002800714ad002e002801301ce07fc529800b005a290a005c325002a00140058aa4802b046c116400f800a000c25f824909ba138c0db400d800a000c10384bf0492138c1d5841900ba112c78940078052049c06b40058006005400c801d13b6003c00681f900a200840178007004a00140f8812d05ea))) (q (ReplayFast.packedGroup 3 0x6a006c019000600140548011003e0d840118001001a004a00fc0050152056c003c13d1b8e04c40008b0d0076001c5649375163900160118011006a001200ac003003200745978745004a009c0708ae31af600a4019877a80170064000802502b6009c1a480071f22005401580370612031c197800b059a041ca748ac100fe2bca002c00500010076592800716b1006e018802f10b60c3418292ae802b119424b8f908027006401e8012800b000c00c8015000a12240e640198f96000a00ac19103de004e002801c8007000c008832d26d2009c6ac4011845a00b401140038006007c0038b74800700040098023003e) (q (ReplayFast.packedGroup 1 0x2a41b080010072003a000c361065a0004011815b001607bc0098009018e0cbc00a40138006008c00e8b2f0e8a167c2a4800100422b2c02c80170166) (ReplayFast.packedGroup 0 0x22001400680a902b6001c00c80030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34275 : (runProg 6 (evenMask 217) (s34275,get4 s34275 0) p34275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h39 h64 h72 h76 h78 h79 h80 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s34275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3101 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z4388,Z1095,Z1095⟩,⟨Z1856,Z5698,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z148,Z3491,Z148,Z148⟩,⟨Z1353,(R Z4836 u72 72),Z1353,Z1353⟩,⟨(R u39 Z2032 39),Z6799,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2673,(R (R Z7653 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z441 65),Z3733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1464 u76 76),(R (R Z4985 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2185,(R (R Z6889 u24 24) u88 88),Z2185,Z2185⟩,⟨(R Z2837 u103 103),(R (R Z7753 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z926,(R Z4035 u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5329,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2299 45),Z7153,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3232 u47 47) u61 61) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z4596,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5779,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2556 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3543,Z194,Z194⟩,⟨Z1382,(R Z4898 u72 72),Z1382,Z1382⟩,⟨Z2048,(R (R Z6820 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2734,(R (R Z7671 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),Z3774,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,(R (R Z5002 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2218,(R (R Z7015 u64 64) u128 128),Z2218,Z2218⟩,⟨(R (R Z2888 u88 88) u128 128),Z7782,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z972,(R (R Z4071 u12 12) u76 76),Z972,Z972⟩,⟨Z1760,Z5410,Z1760,Z1760⟩,⟨(R u45 Z2337 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z4735 u12 12) u72 72) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1953,Z5854,Z1953,Z1953⟩,⟨(R u113 Z2605 113),Z7599,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3615,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1407,(R (R Z4950 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2110 109),Z6841,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2772,Z7698,Z2772,Z2772⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3857,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5020 u12 12) u76 76),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2241,Z7099,Z2241,Z2241⟩,⟨Z2952,(R (R Z7811 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z999,(R (R Z4099 u12 12) u76 76),Z999,Z999⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7338 u24 24) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R Z4789 u72 72),Z1327,Z1327⟩,⟨Z1974,Z6742,Z1974,Z1974⟩,⟨Z2653,(R (R Z7637 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3677,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1431,(R (R Z4967 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2159,Z6860,Z2159,Z2159⟩,⟨Z2789,(R (R Z7729 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3883,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2270,Z7125,Z2270,Z2270⟩,⟨Z2978,(R (R Z7839 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4119 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,Z5598,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z7375,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3158,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1118 u24 24),Z4420,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5702,Z1860,Z1860⟩,⟨(R u49 Z2527 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3500,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1357,(R Z4848 u72 72),Z1357,Z1357⟩,⟨(R u39 Z2036 39),Z6803,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2677,(R (R Z7658 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R Z455 u77 77),Z3741,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1470 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,(R (R Z6958 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2841,(R (R Z7762 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z932,(R Z4044 u72 72),Z932,Z932⟩,⟨Z1723,Z5347,Z1723,Z1723⟩,⟨(R u109 Z2314 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3000⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,(R (R Z7569 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3574,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,(R (R Z4937 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2068,(R (R Z6824 u24 24) u88 88),Z2068,Z2068⟩,⟨Z2748,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u15 Z524 15),Z3813,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1505 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2223,(R (R Z7041 u24 24) u88 88),Z2223,Z2223⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z982,(R (R Z4075 u12 12) u76 76),Z982,Z982⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7289 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,Z5859,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z7608,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3619,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,(R (R Z4954 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u109 Z2122 109),Z6845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2776,(R (R Z7704 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3866,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5025 u12 12) u76 76),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2245,(R (R Z7108 u24 24) u88 88),Z2245,Z2245⟩,⟨Z2961,(R (R Z7817 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨Z1009,(R (R Z4106 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1822,Z5569,Z1822,Z1822⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7344,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1333,(R Z4796 u72 72),Z1333,Z1333⟩,⟨(R u39 Z1983 39),Z6759,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2661,(R (R Z7641 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z360,Z3688,Z360,Z360⟩,⟨Z1441,(R (R Z4972 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2170,Z6864,Z2170,Z2170⟩,⟨(R u39 Z2797 39),Z7733,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5048 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2276,Z7138,Z2276,Z2276⟩,⟨Z2984,(R (R Z7845 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z1041 u88 88),Z4264,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3182 u61 61) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z4515,Z1128,Z1128⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3525,Z177,Z177⟩,⟨Z1362,(R Z4872 u72 72),Z1362,Z1362⟩,⟨(R u39 Z2040 39),Z6809,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u49 Z2682 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3760,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4993 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2199,(R (R Z6974 u24 24) u88 88),Z2199,Z2199⟩,⟨(R (R Z2864 u24 24) u64 64),Z7769,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z941,(R (R Z4058 u12 12) u76 76),Z941,Z941⟩,⟨Z1736,Z5373,Z1736,Z1736⟩,⟨(R u109 Z2322 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3011⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3260 u125 125) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,Z4672,Z1186,Z1186⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R u49 Z2587 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3582,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1394,(R (R Z4941 u12 12) u76 76),Z1394,Z1394⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2757,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1528 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2232,Z7064,Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z7799,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z986,(R (R Z4080 u12 12) u76 76),Z986,Z986⟩,⟨Z1800,Z5472,Z1800,Z1800⟩,⟨(R u109 Z2363 109),Z7318,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1965,Z5870,Z1965,Z1965⟩,⟨Z2628,Z7618,Z2628,Z2628⟩⟩,⟨⟨(R u15 Z308 15),Z3637,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1415,(R (R Z4959 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2144,Z6849,Z2144,Z2144⟩,⟨Z2780,Z7712,Z2780,Z2780⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3875,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2253,(R (R Z7112 u24 24) u88 88),Z2253,Z2253⟩,⟨Z2967,(R (R Z7822 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨Z1023,(R (R Z4110 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1826,Z5577,Z1826,Z1826⟩,⟨(R u80 Z2476 80),Z7354,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z4800 u72 72),Z1341,Z1341⟩,⟨(R u39 Z1993 39),Z6771,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2665,(R (R Z7645 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3716,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1448,(R (R Z4976 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2176,Z6872,Z2176,Z2176⟩,⟨Z2817,Z7741,Z2817,Z2817⟩⟩,⟨⟨Z894,(R Z3988 u72 72),Z894,Z894⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5052 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2285,(R (R Z7144 u64 64) u128 128),Z2285,Z2285⟩,⟨Z2988,(R (R Z7852 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u29 Z1056 29),Z4308,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,Z5641,Z1848,Z1848⟩,⟨(R u113 Z2514 113),Z7495,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3207 u125 125) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z4576,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z5742,Z1868,Z1868⟩,⟨(R u113 Z2552 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3531,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1376,(R Z4887 u72 72),Z1376,Z1376⟩,⟨Z2044,Z6814,Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3764,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1489 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2210 u47 47),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2869,Z7774,Z2869,Z2869⟩⟩,⟨⟨Z967,(R (R Z4065 u12 12) u76 76),Z967,Z967⟩,⟨Z1751,Z5383,Z1751,Z1751⟩,⟨(R u45 Z2331 45),(R (R Z7231 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3022⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨Z1947,Z5848,Z1947,Z1947⟩,⟨(R u49 Z2591 49),Z7582,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3595,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1401,(R (R Z4946 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,⟨Z2768,Z7689,Z2768,Z2768⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3848,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5016 u12 12) u76 76),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2237,(R (R Z7083 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z7806,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z992,(R (R Z4087 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1813 u103 103),Z5492,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2411 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1307,Z1307⟩,⟨Z1969,(R (R Z6730 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2648,(R (R Z7633 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3649,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1422,(R (R Z4963 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2152,(R (R Z6855 u64 64) u128 128),Z2152,Z2152⟩,⟨Z2784,Z7720,Z2784,Z2784⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z3879,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1580 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2265 u12 12),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2972,(R (R Z7831 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z1030,(R (R Z4114 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1830,Z5585,Z1830,Z1830⟩,⟨(R u49 Z2492 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,(R Z4825 u72 72),Z1347,Z1347⟩,⟨(R (R u39 Z2001 39) u47 47),Z6793,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2669,(R (R Z7649 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z421 1),Z3725,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1457,(R (R Z4980 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2180,(R (R Z6877 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2828,Z7746,Z2828,Z2828⟩⟩,⟨⟨Z908,(R Z4004 u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2292 u76 76),Z7148,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2992⟩,⟨⟨(R u93 Z1077 93),Z4360,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5658,Z1852,Z1852⟩,⟨(R u113 Z2518 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3102,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,Z4396,Z1101,Z1101⟩,⟨Z1857,Z5699,Z1857,Z1857⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z153,Z3493,Z153,Z153⟩,⟨Z1354,(R Z4840 u72 72),Z1354,Z1354⟩,⟨(R u39 Z2033 39),Z6800,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2674,(R (R Z7654 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1465 u76 76),(R (R Z4986 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2186,(R (R Z6905 u24 24) u88 88),Z2186,Z2186⟩,⟨(R Z2838 u103 103),Z7754,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z927,(R Z4036 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5336,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2306 45),Z7155,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3234 u47 47) u61 61) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z4608,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1880 45),Z5800,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2557 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z4901 u72 72),Z1383,Z1383⟩,⟨Z2049,(R (R Z6821 u24 24) u88 88),Z2049,Z2049⟩,⟨Z2736,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z504 78),Z3793,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1501 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2219,Z7017,Z2219,Z2219⟩,⟨(R Z2889 u88 88),(R (R Z7786 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z979,(R (R Z4072 u12 12) u76 76),Z979,Z979⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u109 Z2356 109),Z7273,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z4736 u12 12) u72 72) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R u113 Z2612 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3616,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1408,(R (R Z4951 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u109 Z2115 109),Z6842,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z7699,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3860,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1553,(R (R Z5022 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2242,Z7101,Z2242,Z2242⟩,⟨Z2953,Z7813,Z2953,Z2953⟩⟩,⟨⟨Z1003,(R (R Z4100 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7340 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3048⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3403,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1328,(R Z4790 u72 72),Z1328,Z1328⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨Z2654,(R (R Z7638 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3679,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1437 u12 12),(R (R Z4968 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2162,Z6861,Z2162,Z2162⟩,⟨Z2792,Z7730,Z2792,Z2792⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3884,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2271,(R (R Z7127 u64 64) u128 128),Z2271,Z2271⟩,⟨Z2979,Z7840,Z2979,Z2979⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z4120 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3179 u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1119 u24 24),Z4434,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,Z5704,Z1861,Z1861⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3503,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1358,(R Z4859 u72 72),Z1358,Z1358⟩,⟨(R u39 Z2037 39),(R (R Z6805 u64 64) u128 128),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2678,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2191,(R (R Z6959 u24 24) u88 88),Z2191,Z2191⟩,⟨Z2843,(R (R Z7765 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z933,(R Z4047 u72 72),Z933,Z933⟩,⟨Z1729,Z5353,Z1729,Z1729⟩,⟨(R u109 Z2315 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3255,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),Z4620,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R u49 Z2577 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1391,(R (R Z4938 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2070,(R (R Z6825 u24 24) u88 88),Z2070,Z2070⟩,⟨Z2749,(R (R Z7678 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u15 Z525 15),Z3823,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1507 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2224,(R (R Z7056 u24 24) u88 88),Z2224,Z2224⟩,⟨Z2893,(R (R Z7796 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z983,(R (R Z4076 u12 12) u76 76),Z983,Z983⟩,⟨(R u39 Z1770 39),Z5458,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2360 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,Z5864,Z1961,Z1961⟩,⟨(R u113 Z2616 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1412,(R (R Z4955 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u109 Z2128 109),Z6846,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2777,Z7706,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3868,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2247,(R (R Z7109 u24 24) u88 88),Z2247,Z2247⟩,⟨Z2962,Z7818,Z2962,Z2962⟩⟩,⟨⟨Z1017,(R (R Z4107 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1823,Z5570,Z1823,Z1823⟩,⟨(R u80 Z2468 80),Z7346,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1335,(R Z4797 u72 72),Z1335,Z1335⟩,⟨(R u39 Z1984 39),(R (R Z6763 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2662,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z366,Z3704,Z366,Z366⟩,⟨Z1443,(R (R Z4973 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2171,(R (R Z6868 u64 64) u128 128),Z2171,Z2171⟩,⟨(R u39 Z2801 39),Z7734,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5049 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2279,Z7139,Z2279,Z2279⟩,⟨Z2985,(R (R Z7847 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z1042,Z4268,Z1042,Z1042⟩,⟨Z1845,Z5616,Z1845,Z1845⟩,⟨(R u113 Z2511 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3183 u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z4552,Z1131,Z1131⟩,⟨Z1865,Z5715,Z1865,Z1865⟩,⟨(R u113 Z2549 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3527,Z183,Z183⟩,⟨Z1368,(R Z4873 u72 72),Z1368,Z1368⟩,⟨Z2041,Z6810,Z2041,Z2041⟩,⟨(R u49 Z2693 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3761,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1484 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2204,(R (R Z6975 u24 24) u88 88),Z2204,Z2204⟩,⟨(R (R Z2865 u24 24) u64 64),Z7770,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z959,(R (R Z4060 u12 12) u76 76),Z959,Z959⟩,⟨Z1737,Z5375,Z1737,Z1737⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7215 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3016⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3261 u125 125) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,Z4712,Z1187,Z1187⟩,⟨Z1943,Z5838,Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨Z1395,(R (R Z4942 u12 12) u76 76),Z1395,Z1395⟩,⟨(R (R Z2080 u72 72) u103 103),Z6829,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2762,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z536 u12 12),Z3832,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5012 u12 12) u76 76),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2233,Z7066,Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z7801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z988,(R (R Z4082 u12 12) u76 76),Z988,Z988⟩,⟨Z1801,Z5474,Z1801,Z1801⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7319 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3038⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨(R u93 Z1293 93),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z5871,Z1966,Z1966⟩,⟨Z2634,(R (R Z7622 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3639,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1417,(R (R Z4960 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2145,Z6850,Z2145,Z2145⟩,⟨Z2781,Z7715,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z3876,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5037 u12 12) u76 76),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2254,(R (R Z7113 u24 24) u88 88),Z2254,Z2254⟩,⟨Z2968,(R (R Z7826 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z1024,(R (R Z4111 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1827,Z5578,Z1827,Z1827⟩,⟨(R u80 Z2479 80),Z7356,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R Z4803 u72 72),Z1343,Z1343⟩,⟨(R u39 Z1996 39),Z6773,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2666,(R (R Z7646 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3719,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1450,(R (R Z4977 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2177,(R (R Z6873 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2818,Z7742,Z2818,Z2818⟩⟩,⟨⟨Z895,(R Z3992 u72 72),Z895,Z895⟩,⟨(R u80 Z1638 80),(R (R Z5053 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2289,Z7145,Z2289,Z2289⟩,Z2989⟩,⟨⟨Z1065,Z4312,Z1065,Z1065⟩,⟨Z1849,Z5644,Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z7496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3208 u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z4580,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,Z5744,Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z7552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3538,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1377,(R Z4891 u72 72),Z1377,Z1377⟩,⟨Z2045,(R (R Z6817 u64 64) u128 128),Z2045,Z2045⟩,⟨(R u113 Z2719 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3765,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1490 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2212 u47 47),Z6984,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2872,(R (R Z7775 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z968,(R (R Z4066 u12 12) u76 76),Z968,Z968⟩,⟨Z1752,Z5384,Z1752,Z1752⟩,⟨(R u45 Z2332 45),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z4728,Z1194,Z1194⟩,⟨Z1948,Z5849,Z1948,Z1948⟩,⟨(R u113 Z2602 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3596,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1402,(R (R Z4947 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u45 Z2084 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z7691,Z2769,Z2769⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3852,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2238,Z7089,Z2238,Z2238⟩,⟨(R Z2942 u125 125),(R (R Z7807 u64 64) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z993,(R (R Z4088 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1814 u103 103),Z5497,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2420 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1321,Z1321⟩,⟨Z1971,Z6734,Z1971,Z1971⟩,⟨Z2649,(R (R Z7634 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3671,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1424,(R (R Z4964 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2156,Z6856,Z2156,Z2156⟩,⟨Z2785,Z7721,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3880,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2266 u12 12),Z7119,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2973,(R (R Z7832 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z1031,(R (R Z4115 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1831,Z5588,Z1831,Z1831⟩,⟨(R u49 Z2494 49),Z7370,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3067⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,⟨Z1348,(R Z4831 u72 72),Z1348,Z1348⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6794 u24 24) u88 88),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2670,(R (R Z7650 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R Z429 u13 13),Z3726,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1460 u76 76),(R (R Z4981 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2182,(R (R Z6880 u64 64) u128 128),Z2182,Z2182⟩,⟨Z2831,(R (R Z7747 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z920,(R Z4012 u72 72),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2293 u76 76),Z7149,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2993⟩,⟨⟨(R u93 Z1082 93),Z4368,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5660,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3103 u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z4412,Z1114,Z1114⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z7516,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z154,Z3495,Z154,Z154⟩,⟨Z1355,(R Z4842 u72 72),Z1355,Z1355⟩,⟨(R u39 Z2034 39),Z6801,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2675,(R (R Z7655 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,(R (R Z6920 u24 24) u88 88),Z2187,Z2187⟩,⟨(R Z2839 u103 103),Z7757,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z930,(R Z4040 u72 72),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5339,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z7156,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3235 u47 47) u61 61) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z4610,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5802,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3564,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R Z4902 u72 72),Z1388,Z1388⟩,⟨Z2050,(R (R Z6822 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2742,(R (R Z7673 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z509 u76 76),Z3794,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2220,(R (R Z7021 u64 64) u128 128),Z2220,Z2220⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7790 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z980,(R (R Z4073 u12 12) u76 76),Z980,Z980⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u109 Z2357 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3030⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z5857,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z7606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3617,Z292,Z292⟩,⟨Z1409,(R (R Z4952 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 Z2116 109),Z6843,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2774,Z7701,Z2774,Z2774⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3861,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2243,(R (R Z7106 u64 64) u128 128),Z2243,Z2243⟩,⟨Z2958,(R (R Z7814 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z1004,(R (R Z4103 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1820,Z5556,Z1820,Z1820⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7341 u24 24) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,(R Z4792 u72 72),Z1329,Z1329⟩,⟨Z1976,(R (R Z6747 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2659,(R (R Z7639 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z354,Z3680,Z354,Z354⟩,⟨(R Z1439 u12 12),(R (R Z4969 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2164,(R (R Z6862 u64 64) u128 128),Z2164,Z2164⟩,⟨(R u39 Z2795 39),(R (R Z7731 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5046 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2273,(R (R Z7136 u64 64) u128 128),Z2273,Z2273⟩,⟨Z2982,(R (R Z7841 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z1039,Z4256,Z1039,Z1039⟩,⟨Z1836,Z5608,Z1836,Z1836⟩,⟨(R u113 Z2508 113),Z7378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3180 u61 61) u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),Z4506,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1862,Z5705,Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z7533,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3505,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1359,(R Z4864 u72 72),Z1359,Z1359⟩,⟨(R u39 Z2038 39),(R (R Z6806 u24 24) u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2679,(R (R Z7660 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,⟨(R u29 Z1474 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2197,(R (R Z6971 u24 24) u88 88),Z2197,Z2197⟩,⟨Z2846,(R (R Z7767 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z934,(R Z4048 u72 72),Z934,Z934⟩,⟨Z1730,Z5361,Z1730,Z1730⟩,⟨(R u109 Z2318 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3006⟩⟩,⟨⟨⟨Z35,(R (R Z3258 u125 125) u128 128),Z35,Z35⟩,⟨(R Z1170 u24 24),Z4656,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1931,Z5807,Z1931,Z1931⟩,⟨(R u49 Z2579 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,(R (R Z4939 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2073,(R (R Z6826 u24 24) u88 88),Z2073,Z2073⟩,⟨Z2750,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z529 15),Z3826,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1509 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2229,Z7059,Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z7797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z984,(R (R Z4078 u12 12) u76 76),Z984,Z984⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u109 Z2361 109),Z7311,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,Z5865,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z7613,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3632,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1413,(R (R Z4956 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2133,(R (R Z6847 u64 64) u128 128),Z2133,Z2133⟩,⟨Z2778,Z7708,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z715 78),Z3873,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1564 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2248,(R (R Z7110 u24 24) u88 88),Z2248,Z2248⟩,⟨Z2964,Z7820,Z2964,Z2964⟩⟩,⟨⟨Z1018,(R (R Z4108 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u80 Z2470 80),Z7350,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1336,(R Z4798 u72 72),Z1336,Z1336⟩,⟨(R u39 Z1987 39),(R (R Z6767 u24 24) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2663,(R (R Z7643 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R Z375 u16 16),Z3708,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1444,(R (R Z4974 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2172,Z6869,Z2172,Z2172⟩,⟨(R u39 Z2807 39),Z7735,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5050 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2280,Z7141,Z2280,Z2280⟩,⟨Z2986,(R (R Z7848 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u29 Z1044 29),Z4280,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z7490,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z4556,Z1139,Z1139⟩,⟨Z1866,Z5716,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z7547,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3528,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1369,(R Z4874 u72 72),Z1369,Z1369⟩,⟨Z2042,Z6812,Z2042,Z2042⟩,⟨(R u113 Z2708 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3762,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2205,(R (R Z6979 u24 24) u88 88),Z2205,Z2205⟩,⟨(R (R Z2866 u24 24) u64 64),Z7771,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z960,(R (R Z4062 u12 12) u76 76),Z960,Z960⟩,⟨Z1749,Z5380,Z1749,Z1749⟩,⟨Z2329,(R (R Z7229 u24 24) u88 88),Z2329,Z2329⟩,Z3017⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3263 u125 125),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,Z4716,Z1190,Z1190⟩,⟨Z1945,Z5844,Z1945,Z1945⟩,⟨(R u49 Z2589 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z250,Z3591,Z250,Z250⟩,⟨Z1396,(R (R Z4943 u12 12) u76 76),Z1396,Z1396⟩,⟨(R (R Z2081 u72 72) u103 103),Z6830,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2763,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z554,Z3843,Z554,Z554⟩,⟨(R u93 Z1530 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2235,(R (R Z7067 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z989,(R (R Z4083 u12 12) u76 76),Z989,Z989⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7320 u24 24) u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1967,(R (R Z6719 u24 24) u88 88),Z1967,Z1967⟩,⟨Z2645,(R (R Z7626 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u39 Z310 39),Z3642,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1418,(R (R Z4961 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2150,Z6851,Z2150,Z2150⟩,⟨Z2782,Z7716,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z3877,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1568 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2256,(R (R Z7115 u24 24) u88 88),Z2256,Z2256⟩,⟨Z2969,(R (R Z7829 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z1025,(R (R Z4112 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R Z2482 u128 128),(R (R Z7361 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R Z4822 u72 72),Z1344,Z1344⟩,⟨(R (R u39 Z1998 39) u47 47),Z6774,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2667,(R (R Z7647 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z406,Z3722,Z406,Z406⟩,⟨Z1452,(R (R Z4978 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2178,Z6874,Z2178,Z2178⟩,⟨Z2820,Z7743,Z2820,Z2820⟩⟩,⟨⟨Z906,(R Z3995 u72 72),Z906,Z906⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5054 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2290 u76 76),Z7146,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2990⟩,⟨⟨(R u93 Z1070 93),Z4332,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z5645,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3209 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z4584,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,Z5757,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3540,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1380,(R Z4894 u72 72),Z1380,Z1380⟩,⟨Z2046,(R (R Z6818 u24 24) u88 88),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z3767,Z495,Z495⟩,⟨(R u93 Z1493 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2214 u47 47),(R (R Z6991 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2878,Z7776,Z2878,Z2878⟩⟩,⟨⟨Z969,(R (R Z4068 u12 12) u76 76),Z969,Z969⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u45 Z2334 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),Z4730,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1950,Z5852,Z1950,Z1950⟩,⟨(R u113 Z2603 113),Z7589,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3613,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1404,(R (R Z4948 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u45 Z2090 45),Z6839,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2770,(R (R Z7696 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3854,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5018 u12 12) u76 76),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2239,(R (R Z7094 u64 64) u128 128),Z2239,Z2239⟩,⟨Z2946,Z7808,Z2946,Z2946⟩⟩,⟨⟨Z997,(R (R Z4095 u12 12) u76 76),Z997,Z997⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7335 u24 24) u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1322,Z1322⟩,⟨Z1972,Z6735,Z1972,Z1972⟩,⟨Z2650,(R (R Z7635 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3672,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1426,(R (R Z4965 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2157,Z6857,Z2157,Z2157⟩,⟨Z2786,(R (R Z7722 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z3881,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2268 u12 12),Z7120,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2975,(R (R Z7836 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z1035,(R (R Z4116 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u49 Z2496 49),Z7371,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3068⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨Z1349,(R Z4834 u72 72),Z1349,Z1349⟩,⟨Z2030,Z6795,Z2030,Z2030⟩,⟨Z2671,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z434 65),Z3729,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),(R (R Z4982 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2183,(R (R Z6882 u64 64) u128 128),Z2183,Z2183⟩,⟨(R Z2834 u103 103),Z7748,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z921,(R Z4015 u72 72),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5317,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2294 u76 76),(R (R Z7151 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2994⟩,⟨⟨(R u93 Z1083 93),Z4379,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R u113 Z2521 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3104 u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1117 u24 24),Z4416,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z1356,(R Z4846 u72 72),Z1356,Z1356⟩,⟨(R u39 Z2035 39),Z6802,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2676,(R (R Z7657 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z452 65),Z3739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1469 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2188,(R (R Z6947 u24 24) u88 88),Z2188,Z2188⟩,⟨Z2840,(R (R Z7758 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z931,(R Z4043 u72 72),Z931,Z931⟩,⟨Z1712,Z5342,Z1712,Z1712⟩,⟨(R u109 Z2313 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3237 u47 47) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,Z4612,Z1164,Z1164⟩,⟨(R u109 Z1906 109),Z5804,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,(R (R Z7568 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,(R Z4903 u72 72),Z1389,Z1389⟩,⟨Z2067,(R (R Z6823 u24 24) u88 88),Z2067,Z2067⟩,⟨Z2743,(R (R Z7674 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u29 Z1504 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2222,(R (R Z7026 u64 64) u128 128),Z2222,Z2222⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7793 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z981,(R (R Z4074 u12 12) u76 76),Z981,Z981⟩,⟨Z1763,Z5449,Z1763,Z1763⟩,⟨(R u109 Z2358 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1200,Z1200⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z7607,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3618,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,(R (R Z4953 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z6844,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2775,Z7703,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3864,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2244,(R (R Z7107 u24 24) u88 88),Z2244,Z2244⟩,⟨Z2959,(R (R Z7816 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z1005,(R (R Z4104 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1821,Z5557,Z1821,Z1821⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z4795 u72 72),Z1330,Z1330⟩,⟨(R u39 Z1978 39),(R (R Z6752 u24 24) u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2660,(R (R Z7640 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z357,Z3684,Z357,Z357⟩,⟨Z1440,(R (R Z4970 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2166,Z6863,Z2166,Z2166⟩,⟨Z2796,(R (R Z7732 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5047 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2274,Z7137,Z2274,Z2274⟩,⟨Z2983,(R (R Z7842 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z1040 u88 88),Z4260,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z5610,Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3181 u61 61) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z4513,Z1127,Z1127⟩,⟨Z1863,Z5708,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z7537,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3506,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1360,(R Z4869 u72 72),Z1360,Z1360⟩,⟨(R u39 Z2039 39),Z6807,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2680,(R (R Z7661 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3759,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1477 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2198,(R (R Z6972 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2852,(R (R Z7768 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z936,(R (R Z4057 u12 12) u76 76),Z936,Z936⟩,⟨Z1735,Z5363,Z1735,Z1735⟩,⟨(R u109 Z2319 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3259 u125 125) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z4668,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z5809,Z1936,Z1936⟩,⟨(R u49 Z2586 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3581,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R (R Z4940 u12 12) u76 76),Z1393,Z1393⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6827 u24 24) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2754,(R (R Z7683 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u15 Z530 15),Z3829,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1527 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2230,Z7061,Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z7798,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z985,(R (R Z4079 u12 12) u76 76),Z985,Z985⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7313,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z5866,Z1963,Z1963⟩,⟨Z2626,(R (R Z7617 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u15 Z305 15),Z3633,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1414,(R (R Z4957 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,⟨Z2779,(R (R Z7711 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3874,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5028 u12 12) u76 76),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2250,(R (R Z7111 u24 24) u88 88),Z2250,Z2250⟩,⟨Z2965,Z7821,Z2965,Z2965⟩⟩,⟨⟨Z1019,(R (R Z4109 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1825,Z5575,Z1825,Z1825⟩,⟨(R u80 Z2474 80),Z7351,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,(R Z4799 u72 72),Z1337,Z1337⟩,⟨(R u39 Z1989 39),Z6769,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2664,(R (R Z7644 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3710,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1446,(R (R Z4975 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2175,Z6871,Z2175,Z2175⟩,⟨Z2815,(R (R Z7740 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z883,(R (R (R Z3976 u12 12) u72 72) u76 76),Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5051 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2282,Z7143,Z2282,Z2282⟩,⟨Z2987,(R (R Z7850 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u29 Z1050 29),Z4300,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5638,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z7492,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z4564,Z1140,Z1140⟩,⟨Z1867,Z5719,Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z7550,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3530,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1370,(R Z4886 u72 72),Z1370,Z1370⟩,⟨Z2043,Z6813,Z2043,Z2043⟩,⟨(R u113 Z2713 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3763,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2209,(R (R Z6980 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2867,Z7772,Z2867,Z2867⟩⟩,⟨⟨Z962,(R (R Z4064 u12 12) u76 76),Z962,Z962⟩,⟨Z1750,Z5381,Z1750,Z1750⟩,⟨(R u45 Z2330 45),(R (R Z7230 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,Z4722,Z1191,Z1191⟩,⟨Z1946,Z5845,Z1946,Z1946⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3594,Z263,Z263⟩,⟨Z1400,(R (R Z4945 u12 12) u76 76),Z1400,Z1400⟩,⟨(R Z2082 u72 72),Z6831,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2764,Z7688,Z2764,Z2764⟩⟩,⟨⟨Z558,Z3847,Z558,Z558⟩,⟨(R u93 Z1531 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2236,Z7082,Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z7803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z991,(R (R Z4084 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1812 u103 103),Z5491,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2409 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1304,Z1304⟩,⟨Z1968,Z6726,Z1968,Z1968⟩,⟨Z2646,(R (R Z7631 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3644,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1420,(R (R Z4962 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2151,Z6852,Z2151,Z2151⟩,⟨Z2783,(R (R Z7717 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z3878,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5039 u12 12) u76 76),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2259,(R (R Z7116 u24 24) u88 88),Z2259,Z2259⟩,⟨Z2970,Z7830,Z2970,Z2970⟩⟩,⟨⟨Z1029,(R (R Z4113 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1829,Z5581,Z1829,Z1829⟩,⟨(R u49 Z2490 49),Z7362,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3062⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z4823 u72 72),Z1345,Z1345⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6778 u64 64) u128 128),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2668,(R (R Z7648 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1454,(R (R Z4979 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2179,Z6875,Z2179,Z2179⟩,⟨Z2822,Z7745,Z2822,Z2822⟩⟩,⟨⟨Z907,(R Z3996 u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5055 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2291 u76 76),Z7147,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2991⟩,⟨⟨(R u93 Z1076 93),Z4344,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z5653,Z1851,Z1851⟩,⟨(R u113 Z2517 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z4588,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z5770,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3542,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1381,(R Z4895 u72 72),Z1381,Z1381⟩,⟨Z2047,(R (R Z6819 u24 24) u88 88),Z2047,Z2047⟩,⟨(R Z2731 u125 125),(R (R Z7670 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u78 Z502 78),Z3773,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5001 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2217,(R (R Z7008 u64 64) u128 128),Z2217,Z2217⟩,⟨(R Z2887 u128 128),(R (R Z7781 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z971,(R (R Z4070 u12 12) u76 76),Z971,Z971⟩,⟨Z1759,Z5409,Z1759,Z1759⟩,⟨(R u45 Z2335 45),Z7267,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),Z4732,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z5853,Z1951,Z1951⟩,⟨(R u113 Z2604 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3614,Z283,Z283⟩,⟨Z1406,(R (R Z4949 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2107,Z6840,Z2107,Z2107⟩,⟨Z2771,Z7697,Z2771,Z2771⟩⟩,⟨⟨(R Z562 u76 76),Z3855,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2240,(R (R Z7095 u24 24) u88 88),Z2240,Z2240⟩,⟨Z2950,Z7809,Z2950,Z2950⟩⟩,⟨⟨Z998,(R (R Z4096 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1817 u103 103),Z5499,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2435,(R (R Z7336 u24 24) u88 88),Z2435,Z2435⟩,Z3046⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,(R Z4788 u72 72),Z1323,Z1323⟩,⟨Z1973,(R (R Z6736 u24 24) u88 88),Z1973,Z1973⟩,⟨Z2652,(R (R Z7636 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1428,(R (R Z4966 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2158,Z6858,Z2158,Z2158⟩,⟨Z2787,(R (R Z7726 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3882,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2269,Z7124,Z2269,Z2269⟩,⟨Z2976,Z7838,Z2976,Z2976⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4118 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,Z5596,Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z7372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3072⟩⟩,⟨⟨⟨Z147,Z3489,Z147,Z147⟩,⟨Z1350,(R Z4835 u72 72),Z1350,Z1350⟩,⟨(R u39 Z2031 39),Z6797,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2672,(R (R Z7652 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z440 65),Z3732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1463 u76 76),(R (R Z4984 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2184,(R (R Z6883 u64 64) u128 128),Z2184,Z2184⟩,⟨(R Z2836 u103 103),Z7749,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z922,(R Z4016 u72 72),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2298 45),Z7152,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2995⟩,⟨⟨Z1091,Z4384,Z1091,Z1091⟩,⟨Z1855,Z5697,Z1855,Z1855⟩,⟨Z2522,(R (R Z7507 u24 24) u88 88),Z2522,Z2522⟩,(R Z3100 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34275 ok34275)
